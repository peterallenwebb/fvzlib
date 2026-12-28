(** * Data kept back in the middle of a stream: a run that the draft still lets by

    A result about the draft [DObligations.v], kept so that what it does
    not say is not lost.  zlib does not make this run.

    Found on 2026-12-28 by a reader that the assistant started, with no
    part in the drafts: it is not the collaborator's review.  The proofs
    are the reader's, built again by the assistant and changed only for
    the rule added to the draft since.

    The stream is zlib's, made with the dictionary [abcdef]: the data
    [defabc], then a sync flush, then [fed] and the end.  After the
    dictionary a call is given the eleven bytes up to the flush, a block
    that is not the last and the empty stored block, with room for 64
    bytes and [Z_SYNC_FLUSH].

    - **zlib, and the function,** use the eleven bytes and write
      [defabc]: [zlib_writes_it].
    - **The run here** uses the eleven bytes, writes nothing, and
      returns [Z_OK].  Then every call given nothing, with any room and
      any flush value, returns [Z_BUF_ERROR] and writes nothing.  **The
      draft is met:** [flushed_data_is_withheld].

    Why the draft lets it by.  Output that waits, 13, is of a stream all
    of whose Deflate data has been used.  Where a call stops, 17, is met
    by a call that uses all it was given.  What a call leaves unread,
    24, is of a call that leaves input unread, and this one leaves none.

    [may_withhold] says it of any such call: where the draft lets a call
    use all it was given and go on, and the Deflate data is not yet all
    in what has been used, it lets the same call write nothing.

    The text without a dictionary lets the same by: [KeptBackPlain.v].
    For a raw stream: [DKeptBackRaw.v].  Nothing admitted. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 DeflateZlib ZlibStream.
Require InflateStream.
Require Import DWhole DStream DHistory DObligations DRawObligations DMeets
  DRawMeets DOfZlib.
Import ListNotations.
Import InflateStream.

Ltac zne :=
  unfold Z_OK, Z_BUF_ERROR, Z_STREAM_END, Z_DATA_ERROR, Z_NEED_DICT,
    Z_MEM_ERROR in *; lia.

(** ** Running the spike's function *)
Inductive op : Type :=
| OInf (c : call)
| OGive (dict : list Z) (granted : bool).

Fixpoint frun (s : dwhole) (ops : list op) : option (list did) :=
  match ops with
  | [] => Some []
  | OInf c :: r =>
      match dwhole_call s c with
      | Some (a, s') => option_map (cons (Inflated c a)) (frun s' r)
      | None => None
      end
  | OGive d g :: r =>
      match set_dictionary s d g with
      | Some (rt, ask, s') => option_map (cons (Gave d g rt ask)) (frun s' r)
      | None => None
      end
  end.

Lemma frun_druns ops : forall s t, frun s ops = Some t -> exists s', druns s t s'.
Proof.
  induction ops as [|o ops IH]; intros s t H; cbn in H.
  - injection H as <-. exists s. constructor.
  - destruct o as [c|d g].
    + destruct (dwhole_call s c) as [[a s1]|] eqn:E; [|discriminate].
      destruct (frun s1 ops) as [t1|] eqn:F; [|discriminate].
      cbn in H. injection H as <-.
      destruct (IH _ _ F) as [s' R]. exists s'.
      eapply druns_cons; [|exact R]. constructor. exact E.
    + destruct (set_dictionary s d g) as [[[rt ask] s1]|] eqn:E; [|discriminate].
      destruct (frun s1 ops) as [t1|] eqn:F; [|discriminate].
      cbn in H. injection H as <-.
      destruct (IH _ _ F) as [s' R]. exists s'.
      eapply druns_cons; [|exact R]. constructor. exact E.
Qed.

Definition frun_z ops := frun (dstart Zlib_wrapped) ops.

Lemma frun_dmeets ops t : frun_z ops = Some t -> dmeets t.
Proof.
  intro H. destruct (frun_druns _ _ _ H) as [s R].
  exact (the_function_meets_the_draft _ _ R).
Qed.

Definition cl (given : list Z) (rm : nat) (f : flush) : call :=
  {| given := given; room := rm; how := f; granted := true |}.

(** ** Lists, and one more thing done *)
Lemma snoc_split {A : Type} (h : list A) d0 rest t d :
  h ++ d0 :: rest = t ++ [d] ->
  (h = t /\ d0 = d /\ rest = []) \/
  (exists r', rest = r' ++ [d] /\ t = h ++ d0 :: r').
Proof.
  intro E. induction rest as [|x r _] using rev_ind.
  - apply app_inj_tail in E. left. destruct E as [E1 E2]. now subst.
  - right. exists r.
    change (h ++ d0 :: r ++ [x]) with (h ++ (d0 :: r) ++ [x]) in E.
    rewrite app_assoc in E. apply app_inj_tail in E.
    destruct E as [E1 E2]. now subst.
Qed.

Lemma prefix_split {A : Type} (h rest t : list A) d :
  h ++ rest = t ++ [d] ->
  (h = t ++ [d] /\ rest = []) \/ (exists r', t = h ++ r').
Proof.
  intro E. induction rest as [|x r _] using rev_ind.
  - left. rewrite app_nil_r in E. now split.
  - right. exists r. rewrite app_assoc in E. apply app_inj_tail in E.
    destruct E as [E1 E2]. now subst.
Qed.

Lemma dmeets_snoc t d :
  dmeets t ->
  ((forall d', In d' (t ++ [d]) -> given_bytes d') -> rule (stands t) d) ->
  (none_taken (stands (t ++ [d])) -> meets Zlib_wrapped (calls_of (t ++ [d]))) ->
  dmeets (t ++ [d]).
Proof.
  intros [M1 M2] R N. split.
  - intros h d0 rest E B.
    destruct (snoc_split _ _ _ _ _ (eq_sym E)) as [[E1 [E2 E3]]|[r' [E1 E2]]]; subst.
    + exact (R B).
    + exact (M1 h d0 r' eq_refl B).
  - intros h rest E Nt.
    destruct (prefix_split _ _ _ _ (eq_sym E)) as [[E1 _]|[r' E1]]; subst.
    + exact (N Nt).
    + exact (M2 h r' eq_refl Nt).
Qed.

Lemma d_at_the_last t d :
  dmeets (t ++ [d]) -> (forall d', In d' (t ++ [d]) -> given_bytes d') ->
  rule (stands t) d.
Proof. intros [H _] B. exact (H t d [] eq_refl B). Qed.

Lemma stands_app t l : stands (t ++ l) = fold_left next l (stands t).
Proof. unfold stands. apply fold_left_app. Qed.

(** ** What the draft lets a call after the dictionary do

    The same call, with the same bytes used, and nothing written. *)
Definition withheld (W0 : list Z) (a : answer) (r : Z) : answer :=
  {| ret := r; used := used a; written := []; asked := false;
     total_in := total_in a; total_out := length W0; adler := adler32 W0 |}.

(** Where the draft lets a call use all it was given and go on, and
    the Deflate data is not yet all in what has been used, it lets the
    same call write nothing at all: whatever the room, and with
    [Z_SYNC_FLUSH] too. *)
Lemma may_withhold h U0 W0 c a r :
  in_the_data h U0 W0 c a ->
  ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
  used a = length (given c) ->
  (forall data after, ~ data_after h U0 data after) ->
  (forall data after, ~ data_after h (U0 ++ given c) data after) ->
  match how c with
  | Finish => r = Z_BUF_ERROR
  | _ => r = Z_OK /\ 0 < used a
  end ->
  in_the_data h U0 W0 c (withheld W0 a r).
Proof.
  unfold in_the_data, withheld, taken. cbv zeta.
  cbn [ret used written asked fst snd].
  intros (Ha & Hr & Hu & Hw & Hb & D6 & He & Hx & Hn & Hf & Da & Db & Hs
          & Hall & H21 & H22 & H13 & H24) Er St N0 N1 F.
  assert (T : firstn (used a) (given c) = given c)
    by (rewrite St; apply firstn_all).
  rewrite T in *.
  assert (R : r = Z_OK \/ r = Z_BUF_ERROR) by (destruct (how c); tauto).
  assert (NE : ret a <> Z_STREAM_END) by (destruct Er as [E|E]; rewrite E; zne).
  assert (ND : ret a <> Z_DATA_ERROR) by (destruct Er as [E|E]; rewrite E; zne).
  split; [reflexivity|].
  split; [tauto|].
  split; [exact Hu|].
  split; [cbn; lia|].
  split; [constructor|].
  split.
  { intros more data B. destruct (D6 more data B) as [rest X].
    exists (written a ++ rest). rewrite app_nil_r, X, <- app_assoc. reflexivity. }
  split. { intro X. exfalso. destruct R as [R|R]; rewrite R in X; zne. }
  split. { intro X. exfalso. destruct R as [R|R]; rewrite R in X; zne. }
  split; [exact Hn|].
  split.
  { destruct (how c).
    - destruct F as [F1 F2]. split; [intros _; left; exact F2|].
      intro X. exfalso. rewrite F1 in X. zne.
    - destruct F as [F1 F2]. split; [intros _; left; exact F2|].
      intro X. exfalso. rewrite F1 in X. zne.
    - rewrite F. zne. }
  split.
  { intros more data after B. destruct (Da more data after B) as [rest X].
    exists (written a ++ rest). rewrite app_nil_r, X, <- app_assoc. reflexivity. }
  split. { intros data after B. exfalso. exact (N1 data after B). }
  split. { intros _. left. exact St. }
  split.
  { intros rest extra data Eg Bd Ld.
    destruct (Hall rest extra data Eg Bd Ld) as [X _]. exfalso. exact (NE X). }
  split.
  { intros n data after B L4 Mb Ld.
    destruct (H21 n data after B L4 Mb Ld) as [X _]. exfalso. exact (ND X). }
  split. { intros data after B. exfalso. exact (N1 data after B). }
  split.
  { destruct (how c);
      [intros data after B; exfalso; exact (N0 data after B) ..| exact I]. }
  intros _ L. exfalso. lia.
Qed.

Lemma withheld_counts U0 W0 c a r :
  the_counters U0 W0 c a -> the_counters U0 W0 c (withheld W0 a r).
Proof.
  unfold the_counters, withheld, taken.
  cbn [ret used written asked total_in total_out adler fst snd].
  intros (A & _ & _). rewrite !app_nil_r. repeat split. exact A.
Qed.

(** After that, a call given nothing may do nothing and return
    [Z_BUF_ERROR], whatever the room and the flush value. *)
Definition stall_ans (U W : list Z) : answer :=
  {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
     total_in := 6 + length U; total_out := length W; adler := adler32 W |}.

Definition stall (U W : list Z) (rm : nat) (f : flush) : did :=
  Inflated (cl [] rm f) (stall_ans U W).

Lemma may_stall h U W rm f :
  (forall more data, body_after h (U ++ more) data -> exists rest, data = W ++ rest) ->
  (forall n data, n <= length U -> body_after h (firstn n U) data -> n = length U) ->
  (forall more data after, data_after h (U ++ more) data after ->
     exists rest, data = W ++ rest) ->
  (forall data after, ~ data_after h U data after) ->
  in_the_data h U W (cl [] rm f) (stall_ans U W) /\
  the_counters U W (cl [] rm f) (stall_ans U W).
Proof.
  intros D6 Hn Da N.
  unfold in_the_data, the_counters, taken, cl, stall_ans. cbv zeta.
  cbn [ret used written asked total_in total_out adler fst snd given room how
       firstn].
  rewrite !app_nil_r.
  split.
  - split; [reflexivity|].
    split; [right; left; reflexivity|].
    split; [cbn; lia|].
    split; [cbn; lia|].
    split; [constructor|].
    split; [exact D6|].
    split; [intro X; exfalso; zne|].
    split; [intro X; exfalso; zne|].
    split; [exact Hn|].
    split.
    { destruct f; [split; [intro X; exfalso; zne | intros _; now split] ..| zne]. }
    split; [exact Da|].
    split; [intros data after B; exfalso; exact (N data after B)|].
    split; [intros _; left; reflexivity|].
    split.
    { intros rest extra data Eg Bd Ld. exfalso.
      symmetry in Eg. apply app_eq_nil in Eg. destruct Eg as [Eg _]. subst rest.
      rewrite app_nil_r in Bd.
      destruct Bd as [compressed [trailer [E [A [Bt _]]]]].
      apply (N data trailer). exists compressed.
      split; [exact E | split; [exact A | exact Bt]]. }
    split.
    { intros n data after B. exfalso.
      rewrite firstn_nil, app_nil_r in B. exact (N data after B). }
    split. { intros data after B. exfalso. exact (N data after B). }
    split.
    { destruct f; [intros data after B; exfalso; exact (N data after B) ..| exact I]. }
    intros _ L. exfalso. cbn in L. lia.
  - repeat split.
Qed.

Lemma goes_stalled h U W rm f :
  goes h U W (cl [] rm f) (stall_ans U W) = Going h U W.
Proof. unfold goes, taken, stall_ans, cl. cbn. now rewrite !app_nil_r. Qed.

Lemma stalls_for_ever t h U W rm f n :
  dmeets t -> stands t = Going h U W ->
  in_the_data h U W (cl [] rm f) (stall_ans U W) /\
  the_counters U W (cl [] rm f) (stall_ans U W) ->
  dmeets (t ++ repeat (stall U W rm f) n) /\
  stands (t ++ repeat (stall U W rm f) n) = Going h U W.
Proof.
  intros M St R. induction n as [|n [IHm IHs]].
  - cbn [repeat]. rewrite app_nil_r. split; assumption.
  - assert (E : t ++ repeat (stall U W rm f) (S n)
                = (t ++ repeat (stall U W rm f) n) ++ [stall U W rm f]).
    { cbn [repeat]. rewrite repeat_cons. now rewrite app_assoc. }
    rewrite E.
    assert (S' : stands ((t ++ repeat (stall U W rm f) n) ++ [stall U W rm f])
                 = Going h U W).
    { rewrite stands_app, IHs. cbn [fold_left]. unfold stall. cbn [next].
      apply goes_stalled. }
    split; [|exact S'].
    apply dmeets_snoc; [exact IHm | intros _; rewrite IHs; exact R |].
    intro N. rewrite S' in N. contradiction N.
Qed.

(** ** The stream

    Made by zlib's [deflate] with the dictionary [abcdef]: the data
    [defabc], then a sync flush; then [fed], and the end.  After the six
    bytes of the header come [part1], eleven bytes: a block that is not
    the last, which copies [def] and [abc] from the dictionary, and the
    empty stored block of the sync flush.  Then [tail5], the last block,
    and [check4], the Adler-32 of [defabcfed]. *)
Definition abcdef : list Z := [97; 98; 99; 100; 101; 102]%Z.
Definition ident : Z := 136184406%Z.
Definition header : list Z := [120; 187; 8; 30; 2; 86]%Z.
Definition part1 : list Z := [2; 162; 196; 164; 100; 0; 0; 0; 0; 255; 255]%Z.
Definition tail5 : list Z := [75; 75; 77; 1; 0]%Z.
Definition check4 : list Z := [17; 155; 3; 133]%Z.
Definition defabc : list Z := [100; 101; 102; 97; 98; 99]%Z.

Definition asks : did :=
  Inflated (cl header 64 No_flush)
    {| ret := Z_NEED_DICT; used := 6; written := []; asked := false;
       total_in := 6; total_out := 0; adler := ident |}.
Definition gave : did := Gave abcdef true Z_OK true.
Definition pre : list did := [asks; gave].
Definition pre_ops : list op := [OInf (cl header 64 No_flush); OGive abcdef true].

Definition dummy : answer :=
  {| ret := 0; used := 0; written := []; asked := false;
     total_in := 0; total_out := 0; adler := 0 |}.

Definition fans (ops : list op) : answer :=
  match frun_z ops with
  | Some t => match last t gave with
              | Inflated _ a => a
              | Gave _ _ _ _ => dummy
              end
  | None => dummy
  end.

Lemma pre_is_the_function's : frun_z pre_ops = Some pre.
Proof. vm_compute. reflexivity. Qed.

Lemma pre_meets : dmeets pre.
Proof. exact (frun_dmeets _ _ pre_is_the_function's). Qed.

Lemma pre_stands : stands pre = Asked ident (Some abcdef).
Proof. vm_compute. reflexivity. Qed.

Lemma dict_bytes : all_bytes abcdef.
Proof. unfold abcdef. repeat constructor; lia. Qed.

Ltac some_bytes := cbn; repeat constructor; lia.

Lemma pre_bytes d' : In d' pre -> given_bytes d'.
Proof.
  intro H. cbn in H.
  repeat (destruct H as [<-|H]; [cbn; repeat constructor; lia|]).
  contradiction.
Qed.

Lemma of_the_function c a :
  frun_z (pre_ops ++ [OInf c]) = Some (pre ++ [Inflated c a]) ->
  all_bytes (given c) ->
  in_the_data abcdef [] [] c a /\ the_counters [] [] c a.
Proof.
  intros H B. pose proof (frun_dmeets _ _ H) as M.
  apply d_at_the_last in M.
  - rewrite pre_stands in M. exact M.
  - intros d' I'. apply in_app_or in I'. destruct I' as [I'|[<-|[]]].
    + exact (pre_bytes d' I').
    + exact B.
Qed.

(** The whole stream is a stream, by the function. *)
Definition c_end : call := cl (part1 ++ tail5 ++ check4) 64 No_flush.
Definition a_end : answer := Eval vm_compute in fans (pre_ops ++ [OInf c_end]).

Lemma end_rule : in_the_data abcdef [] [] c_end a_end /\ the_counters [] [] c_end a_end.
Proof. apply of_the_function; [vm_compute; reflexivity | some_bytes]. Qed.

Lemma whole_body :
  body_after abcdef (part1 ++ tail5 ++ check4) (written a_end).
Proof.
  destruct end_rule as [(_ & _ & _ & _ & _ & _ & He & _) _].
  exact (He eq_refl).
Qed.

Lemma deflate_full :
  deflate_after zlib_1_4 abcdef (part1 ++ tail5) (written a_end).
Proof.
  destruct whole_body as [compressed [trailer [E [A [_ [Lt _]]]]]].
  assert (Lc : length compressed = 16).
  { pose proof (f_equal (@length Z) E) as L.
    change (length (part1 ++ tail5 ++ check4)) with 20 in L.
    rewrite length_app, Lt in L. lia. }
  assert (X : compressed = firstn 16 (part1 ++ tail5 ++ check4)).
  { rewrite E, firstn_app, Lc, Nat.sub_diag, firstn_O, app_nil_r.
    symmetry. apply firstn_all2. lia. }
  rewrite X in A. exact A.
Qed.

(** No beginning of [part1] holds all the Deflate data. *)
Lemma not_all_in P Q :
  P ++ Q = part1 -> forall data after, ~ data_after abcdef P data after.
Proof.
  intros EP data after [compressed [E [A _]]].
  assert (E' : compressed ++ (after ++ Q ++ tail5) = (part1 ++ tail5) ++ []).
  { rewrite app_nil_r, <- EP, E, <- !app_assoc. reflexivity. }
  destruct (two_after abcdef _ _ _ _ _ _ dict_bytes A deflate_full E') as [Ec _].
  pose proof (f_equal (@length Z) EP) as L1.
  pose proof (f_equal (@length Z) E) as L2.
  pose proof (f_equal (@length Z) Ec) as L3.
  rewrite length_app in L1, L2.
  change (length part1) with 11 in L1.
  change (length (part1 ++ tail5)) with 16 in L3. lia.
Qed.

(** ** The call after the dictionary: what zlib does, and the wrong answer

    The call is given [part1], with room for 64 bytes and
    [Z_SYNC_FLUSH].  The function, which is zlib's on test, uses the
    eleven bytes and writes [defabc]. *)
Definition c1 : call := cl part1 64 Sync_flush.
Definition a1 : answer := Eval vm_compute in fans (pre_ops ++ [OInf c1]).

Example zlib_writes_it : (ret a1, used a1, written a1) = (Z_OK, 11, defabc).
Proof. reflexivity. Qed.

Lemma rule_1 : in_the_data abcdef [] [] c1 a1 /\ the_counters [] [] c1 a1.
Proof. apply of_the_function; [vm_compute; reflexivity | some_bytes]. Qed.

(** The wrong decoder uses the same eleven bytes, writes nothing, and
    returns [Z_OK]. *)
Definition holds : did := Inflated c1 (withheld [] a1 Z_OK).

Example what_it_answers :
  holds = Inflated c1
            {| ret := Z_OK; used := 11; written := []; asked := false;
               total_in := 17; total_out := 0; adler := 1 |}.
Proof. vm_compute. reflexivity. Qed.

Lemma holds_rule : rule (stands pre) holds.
Proof.
  rewrite pre_stands. unfold holds. cbn [rule].
  destruct rule_1 as [R C]. split.
  - apply may_withhold.
    + exact R.
    + left. reflexivity.
    + reflexivity.
    + exact (not_all_in [] part1 eq_refl).
    + exact (not_all_in part1 [] (app_nil_r _)).
    + split; [reflexivity | apply Nat.ltb_lt; reflexivity].
  - apply withheld_counts. exact C.
Qed.

Lemma holds_stands : stands (pre ++ [holds]) = Going abcdef part1 [].
Proof. vm_compute. reflexivity. Qed.

Lemma holds_meets : dmeets (pre ++ [holds]).
Proof.
  apply dmeets_snoc; [exact pre_meets | intros _; apply holds_rule |].
  intro N. rewrite holds_stands in N. contradiction N.
Qed.

(** FINDING.  And then every call given nothing more, with any room and
    any flush value, returns [Z_BUF_ERROR] and writes nothing.  The six
    bytes that the sync flush made whole are never given to the caller,
    unless more of the stream comes. *)
Theorem flushed_data_is_withheld (rm n : nat) (f : flush) :
  dmeets (pre ++ [holds] ++ repeat (stall part1 [] rm f) n).
Proof.
  rewrite app_assoc.
  apply (stalls_for_ever _ abcdef part1 [] rm f n);
    [exact holds_meets | exact holds_stands |].
  destruct rule_1 as [(_ & _ & _ & _ & _ & _ & _ & _ & Hn & _) _].
  apply may_stall.
  - intros more data _. exists data. reflexivity.
  - exact Hn.
  - intros more data after _. exists data. reflexivity.
  - exact (not_all_in part1 [] (app_nil_r _)).
Qed.

