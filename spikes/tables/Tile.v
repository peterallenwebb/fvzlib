(** The codes of a complete code leave no string of bits without a
    code at its beginning. *)
From Stdlib Require Import List Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Accepts Single InOrder Walk.
Import ListNotations.
Open Scope nat_scope.

(** ** The code values of one length are consecutive *)

Lemma chunk_values lens l m : forall i,
  i + m <= length lens ->
  map (code_value lens) (filter (fun s => nth s lens 0 =? l) (seq i m))
  = seq (next_code lens l + count_occ Nat.eq_dec (firstn i lens) l)
      (length (filter (fun s => nth s lens 0 =? l) (seq i m))).
Proof.
  induction m as [|m IH]; intros i H; [reflexivity|].
  cbn [seq filter]. pose proof (firstn_S_count lens l i ltac:(lia)) as C.
  destruct (Nat.eqb_spec (nth i lens 0) l) as [E|N].
  - destruct (Nat.eq_dec (nth i lens 0) l) as [_|X]; [|contradiction].
    cbn [map length seq]. f_equal.
    + unfold code_value. cbv zeta. rewrite E. reflexivity.
    + rewrite IH by lia. f_equal. lia.
  - destruct (Nat.eq_dec (nth i lens 0) l) as [X|_]; [contradiction|].
    rewrite IH by lia. f_equal. lia.
Qed.

Lemma nth_chunk_value lens l k :
  k < length (chunk lens l) ->
  code_value lens (nth k (chunk lens l) 0) = next_code lens l + k.
Proof.
  intro H. pose proof (chunk_values lens l (length lens) 0 (le_n _)) as V.
  cbn [firstn count_occ] in V. rewrite Nat.add_0_r in V.
  change (filter (fun s => nth s lens 0 =? l) (seq 0 (length lens)))
    with (chunk lens l) in V.
  apply (f_equal (fun xs => nth k xs 0)) in V.
  rewrite seq_nth in V by exact H. rewrite <- V.
  rewrite (nth_indep (map (code_value lens) (chunk lens l)) 0 (code_value lens 0))
    by (now rewrite length_map).
  now rewrite map_nth.
Qed.

(** ** Every value below the room used is in some code's range *)

Lemma tile max lens X : forall L,
  L <= S max -> X < below max lens L ->
  exists s, s < length lens /\ lenof lens s <> 0 /\ lenof lens s <= max
    /\ code_value lens s * 2 ^ (max - lenof lens s) <= X
    /\ X < (code_value lens s + 1) * 2 ^ (max - lenof lens s).
Proof.
  induction L as [|L IH]; intros HL HX.
  - rewrite below_0 in HX. lia.
  - rewrite below_S in HX.
    destruct (Nat.lt_ge_cases X (below max lens L)) as [Lt|Ge];
      [apply IH; [lia|exact Lt]|].
    destruct (Nat.eq_dec L 0) as [L0|L0].
    { subst L. cbn [bl_count] in HX. lia. }
    assert (Lm : L <= max) by lia.
    rewrite bl_count_positive in HX by exact L0. rewrite <- length_chunk in HX.
    pose proof (next_code_below max lens L Lm) as NB.
    set (W := 2 ^ (max - L)) in *.
    assert (Wp : W <> 0) by (apply Nat.pow_nonzero; discriminate).
    set (k := (X - below max lens L) / W).
    assert (K : k < length (chunk lens L)).
    { apply Nat.Div0.div_lt_upper_bound. lia. }
    assert (I : In (nth k (chunk lens L) 0) (chunk lens L)) by (now apply nth_In).
    apply in_chunk in I. destruct I as [Hs Hl].
    exists (nth k (chunk lens L) 0). rewrite Hl.
    rewrite (nth_chunk_value lens L k K). fold W.
    pose proof (Nat.div_mod_eq (X - below max lens L) W) as D. fold k in D.
    pose proof (Nat.mod_upper_bound (X - below max lens L) W Wp) as U.
    assert (G : below max lens L <= X) by exact Ge.
    assert (E1 : (next_code lens L + k) * W = below max lens L + W * k)
      by (rewrite Nat.mul_add_distr_r, NB; lia).
    assert (E2 : (next_code lens L + k + 1) * W = below max lens L + W * k + W)
      by (rewrite !Nat.mul_add_distr_r, NB; lia).
    rewrite E1, E2.
    repeat split; [exact Hs|exact L0|exact Lm| |];
      clear E1 E2 NB K HX IH Hs Hl;
      set (r := (X - below max lens L) mod W) in *;
      set (p := W * k) in *; clearbody r p; clear k; clearbody W; lia.
Qed.

(** ** A complete code, counted in units of its longest code *)

Lemma space_scale max lens :
  Forall (fun l => l <= max) lens -> max <= 15 ->
  space_used 15 lens = 2 ^ (15 - max) * space_used max lens.
Proof.
  intros F M. rewrite !space_used_weight.
  induction F as [|l lens Hl F IH];
    [cbn [map list_sum]; now rewrite Nat.mul_0_r|].
  cbn [map]. rewrite !list_sum_cons, IH, Nat.mul_add_distr_l. f_equal.
  unfold weight. destruct l as [|l]; [now rewrite Nat.mul_0_r|].
  rewrite <- Nat.pow_add_r. f_equal. lia.
Qed.

Lemma full_at max lens :
  full 15 lens -> Forall (fun l => l <= max) lens -> max <= 15 ->
  space_used max lens = 2 ^ max.
Proof.
  intros [_ S] F M. pose proof (space_scale max lens F M) as H.
  rewrite S in H. replace 15 with ((15 - max) + max) in H at 1 by lia.
  rewrite Nat.pow_add_r in H.
  apply Nat.mul_cancel_l in H; [now symmetry|].
  apply Nat.pow_nonzero. discriminate.
Qed.

Lemma all_le_max lens :
  Forall (fun l => l <= 15) lens ->
  Forall (fun l => l <= max_from (counts lens) 15) lens.
Proof.
  intro F. rewrite Forall_forall in *. intros l I.
  destruct (In_nth lens l 0 I) as (s & _ & <-).
  apply (lenof_le_max lens s). apply F. exact I.
Qed.

(** **Every string as long as the longest code begins with a code,**
    where the code is complete. *)
Theorem every_string lens max x :
  full 15 lens -> max = max_from (counts lens) 15 -> length x = max ->
  exists s, In s (sorted lens)
    /\ firstn (lenof lens s) x
       = code_bits (lenof lens s) (code_value lens s).
Proof.
  intros Fu E Lx. pose proof Fu as [F _].
  assert (M15 : max <= 15).
  { destruct (Nat.eq_dec max 0) as [Z0|N]; [lia|].
    rewrite E in *. now destruct (max_from_has (counts lens) 15 N). }
  assert (Fm : Forall (fun l => l <= max) lens) by (rewrite E; now apply all_le_max).
  pose proof (full_at max lens Fu Fm M15) as Sp.
  set (X := value_of (rev x)).
  assert (XB : X < below max lens (S max)).
  { rewrite (below_all max lens (S max))
      by (eapply Forall_impl; [|exact Fm]; cbn; intros; lia).
    rewrite Sp. unfold X. pose proof (value_of_bound (rev x)) as B.
    now rewrite length_rev, Lx in B. }
  destruct (tile max lens X (S max) (le_n _) XB) as (s & Hs & L0 & Lm & Lo & Hi).
  set (l := lenof lens s) in *. set (v := code_value lens s) in *.
  exists s. split.
  { apply in_sorted. fold l. lia. }
  assert (Sx : X = value_of (rev (skipn l x))
                   + 2 ^ (max - l) * value_of (rev (firstn l x))).
  { unfold X. rewrite <- (firstn_skipn l x) at 1.
    rewrite rev_app_distr, value_of_app, length_rev, length_skipn, Lx.
    reflexivity. }
  pose proof (value_of_bound (rev (skipn l x))) as A.
  rewrite length_rev, length_skipn, Lx in A.
  set (W := 2 ^ (max - l)) in *.
  set (a := value_of (rev (skipn l x))) in *.
  set (b := value_of (rev (firstn l x))) in *.
  assert (Eb : b = v) by (clearbody W a b v; nia).
  pose proof (number_bits_value_of (rev (firstn l x))) as NB.
  rewrite length_rev, length_firstn, Lx in NB.
  replace (Nat.min l max) with l in NB by lia.
  fold b in NB. rewrite Eb in NB.
  change (firstn l x = code_bits l v).
  unfold code_bits. rewrite NB. now rewrite rev_involutive.
Qed.
