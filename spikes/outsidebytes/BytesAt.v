(** * Bytes that are known, in VST's lowest layer

    [bytes_at sh v n a]: at each of the [n] places from [a] on, the
    memory holds the byte that [v] says, owned with the share [sh], and
    nothing else is owned.  It is VST's own predicate for a range of
    bytes, [VALspec_range], with the bytes said.

    - [bytes_at_split]: a range is its two halves.
    - [bytes_at_one]: one such byte is what VST's predicate for a stored
      value says of a byte. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.res_predicates.
Require Import VST.veric.shares.

Definition bytes_at (sh : share) (v : address -> memval) (n : Z) (a : address)
    : pred rmap :=
  allp (jam (adr_range_dec a n) (fun l' => yesat NoneP (VAL (v l')) sh l') noat).

Lemma bytes_at_split sh v (n m r : Z) (b : block) (ofs : Z) :
  r = n + m -> n >= 0 -> m >= 0 ->
  bytes_at sh v r (b, ofs)
  = (bytes_at sh v n (b, ofs) * bytes_at sh v m (b, ofs + n))%pred.
Proof.
  intros.
  assert (exists resp,
            is_resource_pred (fun l' => yesat NoneP (VAL (v l')) sh l') resp)
    by (eexists; apply is_resource_pred_YES_VAL').
  apply allp_jam_split2; auto.
  + split; intros [? ?]; unfold adr_range.
    - assert (ofs <= z < ofs + r
              <-> ofs <= z < ofs + n \/ ofs + n <= z < ofs + n + m) by lia.
      tauto.
    - lia.
  + intros.
    simpl in H4.
    destruct (m0 @ l); try solve [inversion H5; simpl; auto].
    destruct H4 as [? ?].
    inversion H4; subst.
    inversion H5; subst.
    auto.
Qed.

Lemma bytes_at_one sh v b ofs :
  ofs + 1 <= Ptrofs.modulus ->
  bytes_at sh v 1 (b, ofs)
  |-- address_mapsto Mint8unsigned (decode_val Mint8unsigned (v (b, ofs) :: nil))
        sh (b, ofs).
Proof.
  intros H w W.
  exists (v (b, ofs) :: nil).
  split.
  { repeat split; simpl; try lia. apply Z.divide_1_l. }
  intro loc. specialize (W loc). hnf in W |- *.
  change (size_chunk Mint8unsigned) with 1.
  destruct (adr_range_dec (b, ofs) 1 loc) as [In | Out]; [| exact W].
  destruct loc as (b', o'). destruct In as [<- Hr].
  assert (o' = ofs) by lia. subst o'.
  simpl. rewrite Z.sub_diag. exact W.
Qed.

(** No bytes at all: nothing is owned. *)
Lemma bytes_at_none sh v a : bytes_at sh v 0 a = emp.
Proof.
  unfold bytes_at. rewrite emp_no. f_equal.
  extensionality l. unfold jam.
  apply pred_ext; intros w W; hnf in W |- *;
    destruct (adr_range_dec a 0 l) as [In | Out]; auto;
    destruct a, l; destruct In; lia.
Qed.

(** Only the bytes in the range matter. *)
Lemma bytes_at_ext sh v v' n a :
  (forall l, adr_range a n l -> v l = v' l) ->
  bytes_at sh v n a = bytes_at sh v' n a.
Proof.
  intro E. unfold bytes_at. f_equal. extensionality l. unfold jam.
  apply pred_ext; intros w W; hnf in W |- *;
    destruct (adr_range_dec a n l) as [In | Out]; auto.
  - rewrite <- (E l In). exact W.
  - rewrite (E l In). exact W.
Qed.

(** And back: what VST's predicate for a stored byte says is one known
    byte. *)
Lemma bytes_at_one_back sh b ofs v :
  address_mapsto Mint8unsigned v sh (b, ofs)
  |-- EX mv : memval,
      !! (decode_val Mint8unsigned (mv :: nil) = v)
      && bytes_at sh (fun _ => mv) 1 (b, ofs).
Proof.
  intros w W. destruct W as (bl & (Hlen & Hdec & _) & Hall).
  destruct bl as [| mv [| ? ?]]; try discriminate Hlen.
  exists mv. split; [exact Hdec |].
  intro loc. specialize (Hall loc). hnf in Hall |- *.
  change (size_chunk Mint8unsigned) with 1 in Hall.
  destruct (adr_range_dec (b, ofs) 1 loc) as [In | Out]; [| exact Hall].
  destruct loc as (b', o'). destruct In as [<- Hr].
  assert (o' = ofs) by lia. subst o'.
  simpl in Hall. rewrite Z.sub_diag in Hall. exact Hall.
Qed.
