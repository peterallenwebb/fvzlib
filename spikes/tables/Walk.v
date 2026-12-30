(** Along the sorted symbols, the walk of the model of inflate_table
    comes to each symbol with the specification's code of that symbol. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder.
Import ListNotations.
Open Scope Z_scope.

(** ** The number a code makes

    [R l v]: the code of [l] bits with the value [v], as the number its
    bits make in the order of the stream, the first bit lowest.  This
    is what zlib calls [huff]. *)
Definition R (l v : nat) : Z := number_of l (code_bits l v).

Lemma number_bits_S l v :
  number_bits (S l) v = Nat.odd v :: number_bits l (Nat.div2 v).
Proof.
  unfold number_bits. rewrite <- cons_seq, <- seq_shift, map_cons, map_map.
  reflexivity.
Qed.

Lemma add_one_number_bits l : forall v,
  add_one (number_bits l v) = number_bits l (S v).
Proof.
  induction l as [|l IH]; intro v; [reflexivity|].
  rewrite !number_bits_S.
  pose proof (Nat.div2_odd v) as D. pose proof (Nat.div2_odd (S v)) as D'.
  assert (O : Nat.odd (S v) = negb (Nat.odd v))
    by (rewrite Nat.odd_succ, <- Nat.negb_odd; reflexivity).
  rewrite O in *. destruct (Nat.odd v); cbn [negb Nat.b2n add_one] in *.
  - rewrite IH. f_equal. f_equal. lia.
  - f_equal. f_equal. lia.
Qed.

Lemma R_succ l v : back_increment l (R l v) = R l (S v).
Proof.
  unfold R. pose proof (back_increment_next (code_bits l v)) as H.
  rewrite code_bits_length in H. rewrite H. f_equal.
  unfold next_code_bits, code_bits. rewrite rev_involutive.
  now rewrite add_one_number_bits.
Qed.

Lemma R_double l v : R (S l) (2 * v) = R l v.
Proof.
  unfold R, code_bits. rewrite number_bits_S.
  assert (O : Nat.odd (2 * v) = false).
  { rewrite <- Nat.negb_even, Nat.even_mul. reflexivity. }
  assert (D : Nat.div2 (2 * v) = v).
  { pose proof (Nat.div2_odd (2 * v)) as D. rewrite O in D. cbn [Nat.b2n] in D. lia. }
  rewrite O, D. cbn [rev].
  pose proof (number_of_snoc (rev (number_bits l v)) false) as H.
  rewrite length_rev, number_bits_length in H. rewrite H. lia.
Qed.

Lemma R_bound l v : 0 <= R l v < 2 ^ Z.of_nat l.
Proof. apply number_of_bound. Qed.

(** ** The walk as a list of writes *)

Fixpoint trace (lens : list nat) (xs : list nat) (h : Z) : list (nat * Z) :=
  match xs with
  | [] => []
  | s :: r => (s, h) :: trace lens r (back_increment (lenof lens s) h)
  end.

Fixpoint huff_end (lens : list nat) (xs : list nat) (h : Z) : Z :=
  match xs with
  | [] => h
  | s :: r => huff_end lens r (back_increment (lenof lens s) h)
  end.

Definition write (ty : codetype) (lens : list nat) (root : nat)
    (t : table) (p : nat * Z) : table :=
  fill (2 ^ (root - lenof lens (fst p))) (snd p)
    (2 ^ Z.of_nat (lenof lens (fst p)))
    (entry_for ty (fst p) (Z.of_nat (lenof lens (fst p)))) t.

Lemma single_trace ty lens root xs : forall h t,
  single ty lens root xs h t
  = (fold_left (write ty lens root) (trace lens xs h) t, huff_end lens xs h).
Proof.
  induction xs as [|s r IH]; intros h t; [reflexivity|].
  cbn [single trace huff_end fold_left]. rewrite IH. reflexivity.
Qed.

Lemma trace_app lens xs ys : forall h,
  trace lens (xs ++ ys) h = trace lens xs h ++ trace lens ys (huff_end lens xs h).
Proof.
  induction xs as [|s r IH]; intro h; [reflexivity|].
  cbn [app trace huff_end]. now rewrite IH.
Qed.

Lemma huff_end_app lens xs ys : forall h,
  huff_end lens (xs ++ ys) h = huff_end lens ys (huff_end lens xs h).
Proof.
  induction xs as [|s r IH]; intro h; [reflexivity|].
  cbn [app huff_end]. now rewrite IH.
Qed.

(** ** One length *)

Lemma firstn_S_count (lens : list nat) l : forall i,
  (i < length lens)%nat ->
  count_occ Nat.eq_dec (firstn (S i) lens) l
  = (count_occ Nat.eq_dec (firstn i lens) l
     + if Nat.eq_dec (nth i lens 0%nat) l then 1 else 0)%nat.
Proof.
  induction lens as [|x lens IH]; intros i H; [cbn in H; lia|].
  destruct i as [|i].
  - cbn [firstn count_occ nth]. destruct (Nat.eq_dec x l); reflexivity.
  - cbn [length] in H. change (firstn (S (S i)) (x :: lens))
      with (x :: firstn (S i) lens).
    change (firstn (S i) (x :: lens)) with (x :: firstn i lens).
    cbn [count_occ nth]. rewrite IH by lia.
    destruct (Nat.eq_dec x l); lia.
Qed.

Lemma chunk_part lens l m : forall i,
  (i + m <= length lens)%nat ->
  let p := fun s => (nth s lens 0 =? l)%nat in
  let h := R l (next_code lens l + count_occ Nat.eq_dec (firstn i lens) l) in
  trace lens (filter p (seq i m)) h
  = map (fun s => (s, R l (code_value lens s))) (filter p (seq i m))
  /\ huff_end lens (filter p (seq i m)) h
     = R l (next_code lens l + count_occ Nat.eq_dec (firstn (i + m) lens) l).
Proof.
  induction m as [|m IH]; intros i H p h.
  - rewrite Nat.add_0_r. split; reflexivity.
  - cbn [seq filter]. subst p h. cbv beta.
    pose proof (firstn_S_count lens l i ltac:(lia)) as C.
    specialize (IH (S i) ltac:(lia)). cbv zeta in IH.
    replace (i + S m)%nat with (S i + m)%nat by lia.
    destruct (Nat.eqb_spec (nth i lens 0%nat) l) as [E|N].
    + destruct (Nat.eq_dec (nth i lens 0%nat) l) as [_|X]; [|contradiction].
      cbn [trace huff_end map].
      assert (L : lenof lens i = l) by exact E.
      rewrite L, R_succ, <- Nat.add_succ_r.
      replace (S (count_occ Nat.eq_dec (firstn i lens) l))
        with (count_occ Nat.eq_dec (firstn (S i) lens) l) by lia.
      destruct IH as [IH1 IH2]. rewrite IH1, IH2. split; [|reflexivity].
      f_equal. unfold code_value. cbv zeta. rewrite E. reflexivity.
    + destruct (Nat.eq_dec (nth i lens 0%nat) l) as [X|_]; [contradiction|].
      replace (count_occ Nat.eq_dec (firstn i lens) l)
        with (count_occ Nat.eq_dec (firstn (S i) lens) l) by lia.
      exact IH.
Qed.

Lemma chunk_trace lens l :
  trace lens (chunk lens l) (R l (next_code lens l))
  = map (fun s => (s, R (lenof lens s) (code_value lens s))) (chunk lens l)
  /\ huff_end lens (chunk lens l) (R l (next_code lens l))
     = R l (next_code lens l + count_occ Nat.eq_dec lens l).
Proof.
  pose proof (chunk_part lens l (length lens) 0 ltac:(lia)) as H.
  cbv zeta in H. cbn [firstn count_occ Nat.add] in H.
  rewrite Nat.add_0_r, firstn_all in H. destruct H as [H1 H2].
  split; [|exact H2]. unfold chunk. rewrite H1.
  apply map_ext_in. intros s Hs.
  assert (In s (chunk lens l)) by exact Hs.
  apply in_chunk in H. destruct H as [_ ->]. reflexivity.
Qed.

(** ** All the lengths *)

Lemma chunks_trace lens m : forall l,
  (1 <= l)%nat ->
  trace lens (flat_map (chunk lens) (seq l m)) (R l (next_code lens l))
  = map (fun s => (s, R (lenof lens s) (code_value lens s)))
      (flat_map (chunk lens) (seq l m))
  /\ huff_end lens (flat_map (chunk lens) (seq l m)) (R l (next_code lens l))
     = R (l + m) (next_code lens (l + m)).
Proof.
  induction m as [|m IH]; intros l L.
  - rewrite Nat.add_0_r. split; reflexivity.
  - cbn [seq flat_map]. rewrite trace_app, huff_end_app, map_app.
    destruct (chunk_trace lens l) as [T E]. rewrite T, E.
    assert (N : R l (next_code lens l + count_occ Nat.eq_dec lens l)
                = R (S l) (next_code lens (S l))).
    { cbn [next_code]. rewrite R_double.
      now rewrite bl_count_positive by lia. }
    rewrite N. destruct (IH (S l) ltac:(lia)) as [T' E']. rewrite T', E'.
    replace (l + S m)%nat with (S l + m)%nat by lia. split; reflexivity.
Qed.

(** **What the walk writes, and where it ends.** *)
Theorem sorted_trace lens :
  trace lens (sorted lens) 0
  = map (fun s => (s, R (lenof lens s) (code_value lens s))) (sorted lens)
  /\ huff_end lens (sorted lens) 0 = R 16 (next_code lens 16).
Proof.
  rewrite sorted_is. exact (chunks_trace lens 15 1 ltac:(lia)).
Qed.

(** ** A complete code ends at nought *)

Lemma below_all max lens L :
  Forall (fun l => (l < L)%nat) lens -> below max lens L = space_used max lens.
Proof.
  intro F. rewrite space_used_weight. unfold below.
  induction F as [|l lens Hl F IH]; [reflexivity|].
  cbn [map]. rewrite !list_sum_cons, IH.
  replace (l <? L)%nat with true by (symmetry; now apply Nat.ltb_lt).
  reflexivity.
Qed.

Lemma next_code_16 lens :
  Forall (fun l => (l <= 15)%nat) lens ->
  next_code lens 16 = (2 * space_used 15 lens)%nat.
Proof.
  intro F. change (next_code lens 16)
    with (2 * (next_code lens 15 + bl_count lens 15))%nat. f_equal.
  pose proof (next_code_below 15 lens 15 ltac:(lia)) as N.
  pose proof (below_S 15 lens 15) as B.
  rewrite Nat.sub_diag in N, B. cbn [Nat.pow] in N, B.
  rewrite <- (below_all 15 lens 16)
    by (eapply Forall_impl; [|exact F]; cbn; intros; lia).
  lia.
Qed.

Theorem full_ends_at_nought lens :
  full 15 lens -> huff_end lens (sorted lens) 0 = 0.
Proof.
  intros [F S]. destruct (sorted_trace lens) as [_ E]. rewrite E.
  rewrite (next_code_16 lens F), S, R_double. vm_compute. reflexivity.
Qed.
