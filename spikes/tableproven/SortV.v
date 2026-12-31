(** zlib's offsets and its sort of the symbols, as the C's two arrays
    hold them: what the model of the sort (Sort.v of the tables spike)
    gives a proof of the C. *)
Require Import VST.floyd.proofauto.
Require Table Sort InOrder Accepts.
Require Import Bridge.

Local Open Scope nat_scope.

(** A place of [sorted] is a place of one length's symbols. *)
Lemma sorted_at lens l j :
  1 <= l <= 15 -> j < length (InOrder.chunk lens l) ->
  nth (Sort.base lens l + j) (Table.sorted lens) 0
  = nth j (InOrder.chunk lens l) 0.
Proof.
  intros Hl Hj. rewrite InOrder.sorted_is. unfold Sort.base.
  replace 15 with ((l - 1) + S (15 - l)) by lia.
  rewrite List.seq_app, List.flat_map_app. replace (1 + (l - 1)) with l by lia.
  rewrite List.app_nth2_plus. cbn [seq flat_map]. rewrite List.app_nth1 by exact Hj.
  reflexivity.
Qed.

Lemma sorted_place lens : forall m i,
  i < length (flat_map (InOrder.chunk lens) (seq 1 m)) ->
  exists l j, 1 <= l <= m /\ j < length (InOrder.chunk lens l)
              /\ i = Sort.base lens l + j.
Proof.
  induction m as [|m IH]; intros i Hi; [cbn in Hi; lia|].
  rewrite List.seq_S, List.flat_map_app, List.length_app in Hi. cbn [flat_map] in Hi.
  rewrite List.app_nil_r in Hi. replace (1 + m) with (S m) in Hi by lia.
  destruct (Nat.lt_ge_cases i (length (flat_map (InOrder.chunk lens) (seq 1 m))))
    as [Lt|Ge].
  - destruct (IH i Lt) as (l & j & Hl & Hj & E). exists l, j.
    split; [lia|]. split; assumption.
  - exists (S m), (i - length (flat_map (InOrder.chunk lens) (seq 1 m))).
    split; [lia|]. split; [lia|]. unfold Sort.base.
    replace (S m - 1) with m by lia. lia.
Qed.

Lemma base_le_all lens l : 1 <= l <= 16 -> Sort.base lens l <= length (Table.sorted lens).
Proof.
  intro H. rewrite <- Sort.base_all. apply Sort.base_mono. lia.
Qed.

Lemma upto_none lens l : Sort.upto lens 0 l = [].
Proof. reflexivity. Qed.

Lemma upto_all lens l : Sort.upto lens (length lens) l = InOrder.chunk lens l.
Proof. reflexivity. Qed.

Local Open Scope Z_scope.

(** The offsets after [k] symbols are placed. *)
Definition offs_ok (lens : list nat) (k : nat) (ov : list val) : Prop :=
  Zlength ov = 16
  /\ forall l, (1 <= l <= 15)%nat ->
       Znth (Z.of_nat l) ov
       = nv (Sort.base lens l + length (Sort.upto lens k l)).

(** [work] after [k] symbols are placed. *)
Definition work_ok (lens : list nat) (k : nat) (w0 wv : list val) : Prop :=
  Zlength wv = Zlength w0
  /\ (forall l j, (1 <= l <= 15)%nat -> (j < length (Sort.upto lens k l))%nat ->
        Znth (Z.of_nat (Sort.base lens l + j)) wv
        = nv (nth j (Sort.upto lens k l) 0%nat))
  /\ (forall i, Z.of_nat (length (Table.sorted lens)) <= i < Zlength w0 ->
        Znth i wv = Znth i w0).

Lemma work_start lens w0 : work_ok lens 0 w0 w0.
Proof.
  split; [reflexivity|]. split; [|reflexivity].
  intros l j _ Hj. rewrite upto_none in Hj. cbn in Hj. lia.
Qed.

(** A symbol with no code is passed over. *)
Lemma sort_skip lens k ov w0 wv :
  nth k lens 0%nat = 0%nat ->
  offs_ok lens k ov -> work_ok lens k w0 wv ->
  offs_ok lens (S k) ov /\ work_ok lens (S k) w0 wv.
Proof.
  intros Z0 [O1 O2] (W1 & W2 & W3).
  assert (U : forall l, (1 <= l <= 15)%nat ->
            Sort.upto lens (S k) l = Sort.upto lens k l).
  { intros l Hl. rewrite Sort.upto_S, Z0.
    destruct (Nat.eqb_spec 0 l); [lia|]. apply List.app_nil_r. }
  split.
  - split; [exact O1|]. intros l Hl. rewrite (U l Hl). apply O2; exact Hl.
  - split; [exact W1|]. split; [|exact W3].
    intros l j Hl Hj. rewrite (U l Hl) in Hj |- *. apply W2; assumption.
Qed.

(** A symbol with a code is put in its place. *)
Lemma sort_step lens k l ov w0 wv :
  (k < length lens)%nat -> nth k lens 0%nat = l -> (1 <= l <= 15)%nat ->
  Z.of_nat (length (Table.sorted lens)) <= Zlength w0 ->
  offs_ok lens k ov -> work_ok lens k w0 wv ->
  let p := (Sort.base lens l + length (Sort.upto lens k l))%nat in
  (p < length (Table.sorted lens))%nat
  /\ offs_ok lens (S k) (upd_Znth (Z.of_nat l) ov (nv (S p)))
  /\ work_ok lens (S k) w0 (upd_Znth (Z.of_nat p) wv (nv k)).
Proof.
  intros Hk El Hl Room [O1 O2] (W1 & W2 & W3) p.
  pose proof (Sort.upto_lt lens k l Hk El) as Up.
  pose proof (Sort.base_S lens l (proj1 Hl)) as BS.
  pose proof (base_le_all lens (S l) ltac:(lia)) as BM.
  assert (Hp : (p < length (Table.sorted lens))%nat) by (unfold p; lia).
  assert (Us : Sort.upto lens (S k) l = Sort.upto lens k l ++ [k]).
  { rewrite Sort.upto_S, El, Nat.eqb_refl. reflexivity. }
  assert (Uo : forall l', l' <> l -> Sort.upto lens (S k) l' = Sort.upto lens k l').
  { intros l' N. rewrite Sort.upto_S, El.
    destruct (Nat.eqb_spec l l'); [congruence|]. apply List.app_nil_r. }
  split; [exact Hp|]. split.
  - split; [rewrite upd_Znth_Zlength by lia; exact O1|].
    intros l' Hl'. destruct (Nat.eq_dec l' l) as [->|N].
    + rewrite upd_Znth_same by lia. rewrite Us, List.length_app. cbn [length].
      unfold p. f_equal. f_equal. lia.
    + rewrite upd_Znth_diff by lia. rewrite (Uo l' N). apply O2; exact Hl'.
  - split; [rewrite upd_Znth_Zlength by lia; exact W1|]. split.
    + intros l' j Hl' Hj. destruct (Nat.eq_dec l' l) as [->|N].
      * rewrite Us in Hj |- *. rewrite List.length_app in Hj. cbn [length] in Hj.
        destruct (Nat.eq_dec j (length (Sort.upto lens k l))) as [->|Nj].
        -- fold p. rewrite upd_Znth_same by lia.
           rewrite List.nth_middle. reflexivity.
        -- rewrite upd_Znth_diff by (unfold p; lia).
           rewrite List.app_nth1 by lia. apply W2; [exact Hl|lia].
      * rewrite (Uo l' N) in Hj |- *.
        pose proof (Sort.upto_le lens k l' ltac:(lia)) as Up'.
        pose proof (Sort.base_S lens l' (proj1 Hl')) as BS'.
        pose proof (base_le_all lens (S l') ltac:(lia)) as BM'.
        assert (Sort.base lens l' + j <> p)%nat.
        { destruct (Nat.lt_ge_cases l' l) as [Lt|Ge].
          - pose proof (Sort.base_mono lens (S l') l ltac:(lia)). unfold p. lia.
          - pose proof (Sort.base_mono lens (S l) l' ltac:(lia)). unfold p. lia. }
        rewrite upd_Znth_diff by lia. apply W2; assumption.
    + intros i Hi. rewrite upd_Znth_diff by lia. apply W3; exact Hi.
Qed.

(** When every symbol is placed, [work] begins with the model's sorted
    symbols and is otherwise as it was. *)
Lemma sort_done lens w0 wv :
  Z.of_nat (length (Table.sorted lens)) <= Zlength w0 ->
  work_ok lens (length lens) w0 wv ->
  wv = natv (Table.sorted lens)
       ++ sublist (Z.of_nat (length (Table.sorted lens))) (Zlength w0) w0.
Proof.
  intros Room (W1 & W2 & W3).
  set (T := Z.of_nat (length (Table.sorted lens))) in *.
  assert (HT : Zlength (natv (Table.sorted lens)) = T)
    by (unfold natv; rewrite Zlength_map, Zlength_correct; reflexivity).
  apply (@Znth_eq_ext val Inhabitant_val).
  - rewrite Zlength_app, HT, Zlength_sublist by lia. lia.
  - intros i Hi. rewrite W1 in Hi.
    destruct (Z_lt_ge_dec i T) as [Lt|Ge].
    + rewrite app_Znth1 by lia.
      assert (Hn : (Z.to_nat i < length (flat_map (InOrder.chunk lens) (seq 1 15)))%nat)
        by (rewrite <- InOrder.sorted_is; unfold T in Lt; lia).
      destruct (sorted_place lens 15 (Z.to_nat i) Hn) as (l & j & Hl & Hj & E).
      replace i with (Z.of_nat (Sort.base lens l + j)) by lia.
      rewrite W2 by (rewrite ?upto_all; assumption).
      rewrite upto_all. unfold natv.
      rewrite Znth_map by (rewrite Zlength_correct; unfold T in Lt; lia).
      rewrite <- nth_Znth by (rewrite Zlength_correct; unfold T in Lt; lia).
      rewrite Nat2Z.id. rewrite sorted_at by assumption. reflexivity.
    + rewrite app_Znth2 by lia. rewrite HT.
      rewrite Znth_sublist by lia. rewrite W3 by lia. f_equal. lia.
Qed.
