(** * The function's life is one that the draft permits

    A DRAFT's proof.  [inflateEnd] is here [gives_back], a function of
    what the function keeps: the window and the state if the window is
    made, and the state alone if it is not.  The window is first, as in
    zlib.

    - [the_function_lives] and [the_raw_function_lives]: whatever is
      done to a stream, ended that way, is a life that the draft
      permits.
    - [one_window_at_most]: in whatever is done to a stream, the window
      is granted once at most.
    - [with_no_dictionary_it_lives]: of a life in which no dictionary
      is given, the draft says what [lives] of [InflateStream.v] says.
    - Runs that the draft refuses, at the end. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32.
Require InflateStream.
Require Import DWhole DObligations DRawObligations DMeets DRawMeets DLife.
Require DObligationsRuns.
Import ListNotations.

Definition gives_back (s : dwhole) : list InflateStream.piece :=
  if dmade s then [InflateStream.The_window; InflateStream.The_state]
  else [InflateStream.The_state].

Definition life_of (t : list did) (s : dwhole) : dlife :=
  {| dstate_granted := true; dinit_ret := InflateStream.Z_OK; ddone := t;
     dended := Some (InflateStream.Z_OK, gives_back s) |}.

Definition no_life : dlife :=
  {| dstate_granted := false; dinit_ret := InflateStream.Z_MEM_ERROR;
     ddone := []; dended := None |}.

Definition one_if (b : bool) : nat := if b then 1 else 0.

(** The window is made when it is granted, and only then; and once made
    it is not asked for again. *)
Lemma with_window_made s granted then_ r asked s1 :
  with_window s granted then_ = (r, asked, s1) ->
  one_if (dmade s1) = one_if (dmade s) + one_if (asked && granted).
Proof.
  unfold with_window. intro E.
  destruct (dmade s) eqn:M.
  - injection E as <- <- <-. reflexivity.
  - destruct granted; injection E as <- <- <-; reflexivity.
Qed.

Lemma does_made s d s1 :
  does s d s1 -> one_if (dmade s1) = one_if (dmade s) + one_if (got_window d).
Proof.
  intro D. destruct D as [s c a s' E | s dict granted r asked s' E].
  - unfold dwhole_call in E. cbn [got_window].
    destruct (ddead s).
    + injection E as <- <-. cbn. lia.
    + destruct (dstep (enter (dunder s)) (InflateStream.given c) (InflateStream.room c))
        as [[[stop u'] taken]|]; [|discriminate].
      destruct (dmade s) eqn:M.
      * cbn in E. injection E as <- <-. cbn. reflexivity.
      * destruct (dwants_window u' stop (InflateStream.how c)
                    (skipn (length (dall (enter (dunder s)))) (dall u'))) eqn:W;
          destruct (InflateStream.granted c) eqn:G; cbn in E;
          injection E as <- <-; cbn; rewrite ?G; reflexivity.
  - unfold set_dictionary in E. cbn [got_window].
    destruct (dunder s) as [[p c] have | c].
    + destruct p; try (injection E as <- <- <-; cbn; lia).
      destruct (ddead s); [injection E as <- <- <-; cbn; lia|].
      destruct (update 1 dict =? id)%Z.
      * injection E as E. exact (with_window_made _ _ _ _ _ _ E).
      * injection E as <- <- <-. cbn. lia.
    + destruct (can_seed c);
        [injection E as E; exact (with_window_made _ _ _ _ _ _ E)|].
      destruct (ddead s || snd c);
        [injection E as E; exact (with_window_made _ _ _ _ _ _ E)|discriminate].
Qed.

Lemma windows_cons d t :
  windows_granted (d :: t) = one_if (got_window d) + windows_granted t.
Proof. unfold windows_granted. cbn. destruct (got_window d); reflexivity. Qed.

Lemma runs_made s t s' :
  druns s t s' -> one_if (dmade s') = one_if (dmade s) + windows_granted t.
Proof.
  induction 1 as [s | s d s1 t s' D R IH].
  - cbn. lia.
  - rewrite IH, (does_made _ _ _ D), windows_cons. lia.
Qed.

Lemma start_not_made k : dmade (dstart k) = false.
Proof. reflexivity. Qed.

(** ** The window is granted once at most *)
Theorem one_window_at_most k t s :
  druns (dstart k) t s -> windows_granted t <= 1.
Proof.
  intro R. pose proof (runs_made _ _ _ R) as E. rewrite start_not_made in E.
  cbn in E. destruct (dmade s); cbn in E; lia.
Qed.

Lemma gives_back_counts k t s :
  druns (dstart k) t s ->
  length (filter InflateStream.is_state (gives_back s)) = 1 /\
  length (filter InflateStream.is_window (gives_back s)) = windows_granted t.
Proof.
  intro R. pose proof (runs_made _ _ _ R) as E. rewrite start_not_made in E.
  unfold gives_back. destruct (dmade s); cbn in *; split; lia.
Qed.

(** ** The theorems *)
Theorem the_function_lives t s :
  druns (dstart InflateStream.Zlib_wrapped) t s -> dlives (life_of t s).
Proof.
  intro R. unfold dlives, lives_with, life_of. cbn.
  split; [reflexivity|]. split; [exact (the_function_meets_the_draft _ _ R)|].
  split; [exact (one_window_at_most _ _ _ R)|].
  exists (gives_back s). split; [reflexivity|]. exact (gives_back_counts _ _ _ R).
Qed.

Theorem the_raw_function_lives t s :
  druns (dstart InflateStream.Raw) t s -> rlives (life_of t s).
Proof.
  intro R. unfold rlives, lives_with, life_of. cbn.
  split; [reflexivity|]. split; [exact (the_function_meets_the_raw_draft _ _ R)|].
  split; [exact (one_window_at_most _ _ _ R)|].
  exists (gives_back s). split; [reflexivity|]. exact (gives_back_counts _ _ _ R).
Qed.

Theorem no_life_lives : dlives no_life /\ rlives no_life.
Proof. unfold dlives, rlives, lives_with, no_life. cbn. repeat apply conj; reflexivity. Qed.

(** ** With no dictionary given, it is [lives]

    A life in which [inflateSetDictionary] is never called: the draft
    says of it what [lives] of [InflateStream.v] says of its calls. *)
Definition only_inflate (t : list did) : Prop :=
  forall d, In d t -> match d with Inflated _ _ => True | Gave _ _ _ _ => False end.

Definition plain_life (l : dlife) : InflateStream.life :=
  {| InflateStream.state_granted := dstate_granted l;
     InflateStream.init_ret := dinit_ret l;
     InflateStream.calls := calls_of (ddone l);
     InflateStream.ended := dended l |}.

Lemma windows_of_calls t :
  only_inflate t -> windows_granted t = InflateStream.granted_in (calls_of t).
Proof.
  unfold windows_granted, InflateStream.granted_in.
  induction t as [|d t IH]; intro O; [reflexivity|].
  assert (Ot : only_inflate t) by (intros d' I'; apply O; right; exact I').
  specialize (O d (or_introl eq_refl)). destruct d as [c a|]; [|contradiction].
  cbn. destruct (InflateStream.asked a && InflateStream.granted c); cbn;
    rewrite (IH Ot); reflexivity.
Qed.

Lemma none_taken_only t : forall p,
  only_inflate t -> none_taken p -> none_taken (fold_left next t p).
Proof.
  induction t as [|d t IH]; intros p O N; [exact N|].
  cbn. apply IH; [intros d' I'; apply O; right; exact I'|].
  specialize (O d (or_introl eq_refl)). destruct d as [c a|]; [|contradiction].
  destruct p as [|id [h|]| | |]; try contradiction; cbn.
  - destruct (InflateStream.ret a =? InflateStream.Z_NEED_DICT)%Z; exact I.
  - exact I.
Qed.

Lemma plain_only t : forall p,
  only_inflate t -> plain p -> plain (fold_left rnext t p).
Proof.
  induction t as [|d t IH]; intros p O N; [exact N|].
  cbn. apply IH; [intros d' I'; apply O; right; exact I'|].
  specialize (O d (or_introl eq_refl)). destruct d as [c a|]; [|contradiction].
  destruct p; try contradiction; exact I.
Qed.

Theorem with_no_dictionary_it_lives l :
  only_inflate (ddone l) ->
  (dlives l -> InflateStream.lives InflateStream.Zlib_wrapped (plain_life l)) /\
  (rlives l -> InflateStream.lives InflateStream.Raw (plain_life l)).
Proof.
  intro O. unfold dlives, rlives, lives_with, InflateStream.lives, plain_life.
  cbn [InflateStream.state_granted InflateStream.init_ret InflateStream.calls
       InflateStream.ended].
  rewrite <- (windows_of_calls _ O).
  destruct (dstate_granted l).
  - split; intros [E [M [_ [freed [F [S W]]]]]];
      (split; [exact E|]); (split; [|exists freed; auto]).
    + apply (proj2 M (ddone l) []); [symmetry; apply app_nil_r|].
      exact (none_taken_only _ Open O I).
    + apply (proj2 M (ddone l) []); [symmetry; apply app_nil_r|].
      exact (plain_only _ RStart O I).
  - split; intros [E [D N]]; rewrite D; auto.
Qed.

(** ** Runs that the draft refuses

    The window is granted to [inflateSetDictionary], given at the
    start of a raw stream.  Three ways [inflateEnd] could then be
    wrong, each refused; and the right one, which the function makes. *)
Definition gave_first : list did :=
  [Gave [97; 98; 99]%Z true InflateStream.Z_OK true].

Definition ended_with (freed : list InflateStream.piece) : dlife :=
  {| dstate_granted := true; dinit_ret := InflateStream.Z_OK;
     ddone := gave_first;
     dended := Some (InflateStream.Z_OK, freed) |}.

Example the_window_given_back :
  rlives (ended_with [InflateStream.The_window; InflateStream.The_state]).
Proof.
  assert (R : exists s, druns (dstart InflateStream.Raw) gave_first s).
  { eexists. eapply druns_cons; [|apply druns_nil]. apply does_give.
    vm_compute. reflexivity. }
  destruct R as [s R].
  unfold rlives, lives_with, ended_with.
  cbn [dstate_granted dinit_ret ddone dended].
  split; [reflexivity|]. split; [exact (the_function_meets_the_raw_draft _ _ R)|].
  split; [exact (one_window_at_most _ _ _ R)|].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma ended_refused freed :
  length (filter InflateStream.is_window freed) <> 1 \/
  length (filter InflateStream.is_state freed) <> 1 ->
  ~ rlives (ended_with freed).
Proof.
  intros N [_ [_ [_ [freed' [E [S W]]]]]]. cbn in E. injection E as <-.
  cbn in W. destruct N as [N|N]; [exact (N W)|exact (N S)].
Qed.

(** The window is kept: a leak.  [lives] of [InflateStream.v], read of
    these calls, would have it so. *)
Example the_window_is_kept : ~ rlives (ended_with [InflateStream.The_state]).
Proof. apply ended_refused. left. cbn. discriminate. Qed.

(** The window is given back twice. *)
Example the_window_twice :
  ~ rlives (ended_with [InflateStream.The_window; InflateStream.The_window;
                        InflateStream.The_state]).
Proof. apply ended_refused. left. cbn. discriminate. Qed.

(** The state is kept. *)
Example the_state_is_kept : ~ rlives (ended_with [InflateStream.The_window]).
Proof. apply ended_refused. right. cbn. discriminate. Qed.

(** [inflateEnd] is not called: nothing is given back. *)
Example not_ended :
  ~ rlives {| dstate_granted := true; dinit_ret := InflateStream.Z_OK;
              ddone := gave_first; dended := None |}.
Proof. intros [_ [_ [_ [freed [E _]]]]]. discriminate. Qed.

(** A second dictionary claims a second window, and [inflateEnd]
    gives back two.  Until 2026-12-28 the draft let a life like this
    by, since it counted the windows granted and did not bound them.
    The collaborator's review of that day proved it, of a run with a
    call of [inflate] between the two dictionaries. *)
Definition gave_twice : list did :=
  gave_first ++ [Gave [65]%Z true InflateStream.Z_OK true].

Definition two_windows (done : list did) : dlife :=
  {| dstate_granted := true; dinit_ret := InflateStream.Z_OK;
     ddone := done;
     dended := Some (InflateStream.Z_OK,
                     [InflateStream.The_window; InflateStream.The_window;
                      InflateStream.The_state]) |}.

Example a_second_window : ~ rlives (two_windows gave_twice).
Proof. intros [_ [_ [L _]]]. cbn in L. lia. Qed.

(** The rules for what is done do not refuse a second window by
    themselves.  Memory is refused at the start; then two dictionaries
    each ask for the window and are granted it.  After memory was
    refused the text does not say whether a dictionary asks.  This run
    meets [rmeets], and the life is refused by the bound alone. *)
Definition asks_three_times : list did :=
  [Gave [65]%Z false InflateStream.Z_MEM_ERROR true;
   Gave [65]%Z true InflateStream.Z_OK true;
   Gave [65]%Z true InflateStream.Z_OK true].

Example the_rules_let_it_by : rmeets asks_three_times.
Proof.
  split.
  - intros h d rest E _. unfold asks_three_times in E.
    destruct h as [|x [|y [|z h]]]; cbn [app] in E.
    + injection E as <- _. cbn. split; reflexivity.
    + injection E as <- <- _. cbn. split; reflexivity.
    + injection E as <- <- <- _. cbn. reflexivity.
    + destruct h; discriminate E.
  - intros h rest E P.
    destruct h as [|x h].
    + intros h0 e rest0 E0. destruct h0; discriminate E0.
    + exfalso. inversion E; subst. unfold rstands in P.
      cbn [fold_left rnext] in P. exact (plain_fold _ _ P).
Qed.

Example and_the_bound_refuses_it : ~ rlives (two_windows asks_three_times).
Proof. intros [_ [_ [L _]]]. cbn in L. lia. Qed.

(** The same of a zlib stream: the header asks for a dictionary, and
    the dictionary is taken, with the window granted. *)
Definition zlib_ended_with (freed : list InflateStream.piece) : dlife :=
  {| dstate_granted := true; dinit_ret := InflateStream.Z_OK;
     ddone := DObligationsRuns.taken_;
     dended := Some (InflateStream.Z_OK, freed) |}.

Example a_zlib_window_given_back :
  dlives (zlib_ended_with [InflateStream.The_window; InflateStream.The_state]).
Proof.
  assert (R : exists s, druns (dstart InflateStream.Zlib_wrapped)
                          DObligationsRuns.taken_ s).
  { eexists. eapply druns_cons; [apply does_inflate; vm_compute; reflexivity|].
    eapply druns_cons; [apply does_give; vm_compute; reflexivity|apply druns_nil]. }
  destruct R as [s R].
  unfold dlives, lives_with, zlib_ended_with.
  cbn [dstate_granted dinit_ret ddone dended].
  split; [reflexivity|]. split; [exact (the_function_meets_the_draft _ _ R)|].
  split; [exact (one_window_at_most _ _ _ R)|].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

Example a_zlib_window_is_kept :
  ~ dlives (zlib_ended_with [InflateStream.The_state]).
Proof.
  intros [_ [_ [_ [freed [E [_ W]]]]]]. cbn in E. injection E as <-.
  cbn in W. discriminate.
Qed.
