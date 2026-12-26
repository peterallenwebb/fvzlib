(** * Taking up a short read

    An exploration for step 4 of the design of Milestone 4.  Nothing
    here is trusted text, and nothing here is about zlib's C.

    The Milestone 2 decoder is built from readers that answer [Ok],
    [Short] or [Bad].  [DeflateDecodeContinued.v] proves that [Ok] and
    [Bad] stay when more bits come, and says nothing of [Short].  A
    decoder that is called piece by piece has to go on from a [Short].

    This file is about any decoder that reads one item at a time.  It
    keeps a place, and the bits it was given and has not used.  When an
    item answers [Short] it stops, keeps all the bits it has, and reads
    the same item again when more bits come.

    What is asked of the reader of an item:

    - [item_kept]: its [Ok] and its [Bad] stay when whole bytes are
      added, as [kept] has it;
    - [item_good]: a property of places that the reader needs is kept;
    - [item_shorter]: at such a place an [Ok] uses at least one bit.

    What follows:

    - [run_one], [run_exists]: from a place and some bits there is
      exactly one way to stop;
    - [taken_up]: stopping for want of bits and going on with more is
      the same as having had all the bits at once;
    - [fed_whole], [whole_fed], [same_end]: however the bits are cut
      into pieces of whole bytes, the end is the same. *)

From Stdlib Require Import List Lia PeanoNat Bool Wf_nat.
From fvzlib.format Require Import DeflateDecode DeflateDecodeContinued.
Import ListNotations.

(** Bits that are a whole number of bytes. *)
Definition whole (more : list bool) : Prop := length more mod 8 = 0.

Lemma whole_app (a b : list bool) : whole a -> whole b -> whole (a ++ b).
Proof.
  unfold whole. intros A B. rewrite length_app, Nat.Div0.add_mod, A, B.
  reflexivity.
Qed.

Lemma whole_concat (pieces : list (list bool)) :
  Forall whole pieces -> whole (concat pieces).
Proof.
  induction 1 as [|p ps P _ IH]; [reflexivity|].
  cbn [concat]. now apply whole_app.
Qed.

(** How a run stops: at the end, for want of bits, or at something that
    is not as the format requires. *)
Inductive stop : Type := Done | Wants | Refused.

Section Items.
  Context {S : Type}.
  Variable good : S -> Prop.
  Variable ended : S -> bool.
  Variable item : S -> list bool -> result (S * list bool).

  Hypothesis item_good : forall s bits s' rest,
    good s -> item s bits = Ok (s', rest) -> good s'.
  Hypothesis item_kept : forall s bits more,
    good s -> whole more -> kept more (item s bits) (item s (bits ++ more)).
  Hypothesis item_shorter : forall s bits s' rest,
    good s -> item s bits = Ok (s', rest) -> length rest < length bits.

  (** Items read one after another, none or more. *)
  Inductive reads : S -> list bool -> S -> list bool -> Prop :=
  | reads_none s bits : reads s bits s bits
  | reads_one s bits s1 bits1 s2 bits2 :
      ended s = false -> item s bits = Ok (s1, bits1) ->
      reads s1 bits1 s2 bits2 -> reads s bits s2 bits2.

  Definition stopped (s : S) (bits : list bool) (how : stop) : Prop :=
    match how with
    | Done => ended s = true
    | Wants => ended s = false /\ item s bits = Short
    | Refused => ended s = false /\ item s bits = Bad
    end.

  (** One call's reading: items until no more can be read. *)
  Definition run (s : S) (bits : list bool) (how : stop) (s' : S)
      (rest : list bool) : Prop :=
    reads s bits s' rest /\ stopped s' rest how.

  Lemma reads_trans s bits s1 bits1 s2 bits2 :
    reads s bits s1 bits1 -> reads s1 bits1 s2 bits2 ->
    reads s bits s2 bits2.
  Proof.
    induction 1 as [|s bits sa ba s1 bits1 E I R IH]; intro H; [exact H|].
    eapply reads_one; [exact E | exact I | now apply IH].
  Qed.

  Lemma reads_good s bits s' rest : good s -> reads s bits s' rest -> good s'.
  Proof.
    intros G H. induction H as [|s bits sa ba s1 bits1 E I R IH]; [exact G|].
    apply IH. now apply (item_good s bits sa ba).
  Qed.

  (** What was read is read again when more bits follow. *)
  Lemma reads_kept s bits s' rest more :
    good s -> whole more -> reads s bits s' rest ->
    reads s (bits ++ more) s' (rest ++ more).
  Proof.
    intros G W H. induction H as [|s bits sa ba s1 bits1 E I R IH];
      [constructor|].
    pose proof (item_kept s bits more G W) as K. rewrite I in K.
    cbn [kept] in K.
    eapply reads_one; [exact E | exact K |].
    apply IH. now apply (item_good s bits sa ba).
  Qed.

  Lemma stopped_kept s bits how more :
    good s -> whole more -> how <> Wants ->
    stopped s bits how -> stopped s (bits ++ more) how.
  Proof.
    intros G W N H. destruct how; cbn [stopped] in *;
      [exact H | congruence |].
    destruct H as [E I]. split; [exact E|].
    pose proof (item_kept s bits more G W) as K. rewrite I in K. exact K.
  Qed.

  (** Nothing is read from where a run stopped. *)
  Lemma stopped_reads s bits how s' rest :
    stopped s bits how -> reads s bits s' rest -> s' = s /\ rest = bits.
  Proof.
    intros H R. inversion R as [|? ? sa ba ? ? E I R']; subst; [auto|].
    destruct how; cbn [stopped] in H;
      [congruence | destruct H; congruence | destruct H; congruence].
  Qed.

  Lemma stopped_one s bits h1 h2 :
    stopped s bits h1 -> stopped s bits h2 -> h1 = h2.
  Proof.
    intros A B. destruct h1, h2; cbn [stopped] in *; try reflexivity;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; congruence.
  Qed.

  (** Two readings from one place are one reading and its beginning. *)
  Lemma reads_either s bits s1 bits1 s2 bits2 :
    reads s bits s1 bits1 -> reads s bits s2 bits2 ->
    reads s1 bits1 s2 bits2 \/ reads s2 bits2 s1 bits1.
  Proof.
    intro H1. revert s2 bits2.
    induction H1 as [|s bits sa ba s1 bits1 E I R IH]; intros s2 bits2 H2.
    - left. exact H2.
    - inversion H2 as [|? ? sb bb ? ? E' I' R']; subst.
      + right. eapply reads_one; [exact E | exact I | exact R].
      + rewrite I in I'. inversion I'; subst. now apply IH.
  Qed.

  (** ** One way to stop *)

  Theorem run_one s bits h1 s1 r1 h2 s2 r2 :
    run s bits h1 s1 r1 -> run s bits h2 s2 r2 ->
    h1 = h2 /\ s1 = s2 /\ r1 = r2.
  Proof.
    intros [R1 S1] [R2 S2].
    destruct (reads_either _ _ _ _ _ _ R1 R2) as [R | R].
    - destruct (stopped_reads _ _ _ _ _ S1 R) as [-> ->].
      split; [now apply (stopped_one s1 r1) | auto].
    - destruct (stopped_reads _ _ _ _ _ S2 R) as [-> ->].
      split; [now apply (stopped_one s2 r2) | auto].
  Qed.

  Theorem run_exists s bits :
    good s -> exists how s' rest, run s bits how s' rest.
  Proof.
    remember (length bits) as n eqn:N. revert s bits N.
    induction n as [n IH] using lt_wf_ind. intros s bits -> G.
    destruct (ended s) eqn:E.
    { exists Done, s, bits. split; [constructor | exact E]. }
    destruct (item s bits) as [[s1 bits1]| |] eqn:I.
    - destruct (IH (length bits1) (item_shorter _ _ _ _ G I) s1 bits1 eq_refl
                  (item_good _ _ _ _ G I))
        as [how [s' [rest [R St]]]].
      exists how, s', rest. split; [|exact St].
      eapply reads_one; [exact E | exact I | exact R].
    - exists Wants, s, bits. split; [constructor | now split].
    - exists Refused, s, bits. split; [constructor | now split].
  Qed.

  (** ** The end and a refusal are final *)

  Theorem run_kept s bits how s' rest more :
    good s -> whole more -> how <> Wants ->
    run s bits how s' rest -> run s (bits ++ more) how s' (rest ++ more).
  Proof.
    intros G W N [R St]. split; [now apply reads_kept|].
    apply stopped_kept; auto. now apply (reads_good s bits s' rest).
  Qed.

  (** ** Taking up a short read

      A run stopped for want of bits, at [s1] with the bits [rest1] not
      used.  More bits come.  Going on from [s1] with [rest1] and the new
      bits ends exactly as a run from the start would have ended, had it
      been given all the bits at once. *)
  Theorem taken_up s bits s1 rest1 more how s2 rest2 :
    good s -> whole more ->
    run s bits Wants s1 rest1 ->
    (run s1 (rest1 ++ more) how s2 rest2 <->
     run s (bits ++ more) how s2 rest2).
  Proof.
    intros G W [R St].
    pose proof (reads_kept _ _ _ _ more G W R) as R'.
    split; intros [R2 S2]; (split; [|exact S2]).
    - now apply (reads_trans _ _ s1 (rest1 ++ more)).
    - destruct (reads_either _ _ _ _ _ _ R' R2) as [H | H]; [exact H|].
      destruct (stopped_reads _ _ _ _ _ S2 H) as [-> ->]. constructor.
  Qed.

  (** ** Calls

      [fed s left pieces how s' rest]: the decoder is at [s] and holds the
      bits [left].  It is called once for each piece, in order, for as
      long as it stops for want of bits.  [how], [s'] and [rest] are how
      and where the last call stopped, and the bits not used, with the
      pieces that were never given after them. *)
  Inductive fed :
    S -> list bool -> list (list bool) -> stop -> S -> list bool -> Prop :=
  | fed_last s left p how s' rest :
      run s (left ++ p) how s' rest -> fed s left [p] how s' rest
  | fed_wants s left p ps s1 rest1 how s' rest :
      ps <> [] -> run s (left ++ p) Wants s1 rest1 ->
      fed s1 rest1 ps how s' rest -> fed s left (p :: ps) how s' rest
  | fed_stops s left p ps how s' rest :
      ps <> [] -> how <> Wants -> run s (left ++ p) how s' rest ->
      fed s left (p :: ps) how s' (rest ++ concat ps).

  (** The calls end as one call with all the bits would. *)
  Theorem fed_whole s left pieces how s' rest :
    good s -> Forall whole pieces ->
    fed s left pieces how s' rest ->
    run s (left ++ concat pieces) how s' rest.
  Proof.
    intros G W H. induction H as
      [s left p how s' rest R
      |s left p ps s1 rest1 how s' rest N R F IH
      |s left p ps how s' rest N Nw R].
    - cbn [concat]. now rewrite app_nil_r.
    - inversion W as [|? ? Wp Wps]; subst. cbn [concat]. rewrite app_assoc.
      apply (taken_up s (left ++ p) s1 rest1); auto using whole_concat.
      apply IH; [|exact Wps]. destruct R as [R _].
      now apply (reads_good s (left ++ p) s1 rest1).
    - inversion W as [|? ? Wp Wps]; subst. cbn [concat]. rewrite app_assoc.
      apply run_kept; auto using whole_concat.
  Qed.

  (** And one call with all the bits ends as the calls do. *)
  Theorem whole_fed pieces : forall s left how s' rest,
    good s -> Forall whole pieces -> pieces <> [] ->
    run s (left ++ concat pieces) how s' rest ->
    fed s left pieces how s' rest.
  Proof.
    induction pieces as [|p ps IH]; intros s left how s' rest G W N R;
      [congruence|].
    inversion W as [|? ? Wp Wps]; subst.
    destruct ps as [|q ps'].
    { apply fed_last. cbn [concat] in R. now rewrite app_nil_r in R. }
    assert (Nq : q :: ps' <> []) by discriminate.
    cbn [concat] in R. rewrite app_assoc in R.
    destruct (run_exists s (left ++ p) G) as [h1 [s1 [r1 R1]]].
    destruct h1.
    - assert (Nw : Done <> Wants) by discriminate.
      pose proof (run_kept _ _ _ _ _ (concat (q :: ps')) G
                    (whole_concat _ Wps) Nw R1) as R1'.
      destruct (run_one _ _ _ _ _ _ _ _ R R1') as [-> [-> ->]].
      now apply fed_stops.
    - apply (fed_wants s left p (q :: ps') s1 r1); [exact Nq | exact R1 |].
      apply IH; [|exact Wps | exact Nq |].
      + destruct R1 as [R1 _]. now apply (reads_good s (left ++ p) s1 r1).
      + apply (taken_up s (left ++ p) s1 r1); auto using whole_concat.
    - assert (Nw : Refused <> Wants) by discriminate.
      pose proof (run_kept _ _ _ _ _ (concat (q :: ps')) G
                    (whole_concat _ Wps) Nw R1) as R1'.
      destruct (run_one _ _ _ _ _ _ _ _ R R1') as [-> [-> ->]].
      now apply fed_stops.
  Qed.

  (** ** The same end however the bits are cut *)
  Theorem same_end s left pieces pieces' how s' rest how' s'' rest' :
    good s -> Forall whole pieces -> Forall whole pieces' ->
    concat pieces = concat pieces' ->
    fed s left pieces how s' rest -> fed s left pieces' how' s'' rest' ->
    how = how' /\ s' = s'' /\ rest = rest'.
  Proof.
    intros G W W' E F F'.
    apply fed_whole in F; [|exact G | exact W].
    apply fed_whole in F'; [|exact G | exact W'].
    rewrite E in F. exact (run_one _ _ _ _ _ _ _ _ F F').
  Qed.

  (** Every way of cutting has an end. *)
  Theorem fed_exists s left pieces :
    good s -> Forall whole pieces -> pieces <> [] ->
    exists how s' rest, fed s left pieces how s' rest.
  Proof.
    intros G W N.
    destruct (run_exists s (left ++ concat pieces) G)
      as [how [s' [rest R]]].
    exists how, s', rest. now apply whole_fed.
  Qed.

  (** ** As a function

      [go fuel s bits] reads items until one is short or refused, or the
      end is reached.  As many rounds as there are bits is always enough,
      since every item uses a bit. *)
  Fixpoint go (fuel : nat) (s : S) (bits : list bool)
    : option (stop * S * list bool) :=
    if ended s then Some (Done, s, bits)
    else match item s bits with
         | Short => Some (Wants, s, bits)
         | Bad => Some (Refused, s, bits)
         | Ok (s1, bits1) =>
             match fuel with
             | 0 => None
             | Datatypes.S f => go f s1 bits1
             end
         end.

  Lemma go_run fuel : forall s bits how s' rest,
    go fuel s bits = Some (how, s', rest) -> run s bits how s' rest.
  Proof.
    induction fuel as [|f IH]; intros s bits how s' rest H; cbn [go] in H;
      (destruct (ended s) eqn:E;
       [inversion H; subst; split; [constructor | exact E]|]);
      (destruct (item s bits) as [[s1 bits1]| |] eqn:I;
       [| inversion H; subst; split; [constructor | now split]
        | inversion H; subst; split; [constructor | now split]]).
    - discriminate.
    - apply IH in H. destruct H as [R St]. split; [|exact St].
      eapply reads_one; [exact E | exact I | exact R].
  Qed.

  Lemma go_some fuel : forall s bits,
    good s -> length bits <= fuel -> go fuel s bits <> None.
  Proof.
    induction fuel as [|f IH]; intros s bits G L; cbn [go];
      (destruct (ended s); [discriminate|]);
      (destruct (item s bits) as [[s1 bits1]| |] eqn:I;
       [| discriminate | discriminate]);
      pose proof (item_shorter _ _ _ _ G I) as Sh.
    - lia.
    - apply IH; [now apply (item_good s bits s1 bits1) | lia].
  Qed.

  (** One call: the bits held, with the new ones after them. *)
  Definition call (s : S) (left piece : list bool)
    : option (stop * S * list bool) :=
    go (length (left ++ piece)) s (left ++ piece).

  Theorem call_run s left piece :
    good s ->
    exists how s' rest,
      call s left piece = Some (how, s', rest) /\
      run s (left ++ piece) how s' rest.
  Proof.
    intro G. unfold call.
    destruct (go (length (left ++ piece)) s (left ++ piece))
      as [[[how s'] rest]|] eqn:E.
    - exists how, s', rest. split; [reflexivity|].
      exact (go_run _ _ _ _ _ _ E).
    - exfalso. exact (go_some _ _ _ G (Nat.le_refl _) E).
  Qed.
End Items.
