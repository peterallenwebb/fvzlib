(** The model's values as the C holds them. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe.
Require Import Loop.

Abbreviation Delta_table :=
  (func_tycontext f_inflate_table_split Vprog (@nil (ident * funspec)) nil).

(** An entry of a table, as three values. *)
Definition centry : Type := (val * (val * val))%type.

Definition code_of (ty : Table.codetype) : Z :=
  match ty with Table.CODES => 0 | Table.LENS => 1 | Table.DISTS => 2 end.

Abbreviation nv n := (Vint (Int.repr (Z.of_nat n))).
Abbreviation zv z := (Vint (Int.repr z)).
Definition natv (l : list nat) : list val := map (fun n => nv n) l.
Definition zsv (l : list Z) : list val := map (fun z => zv z) l.

Definition entry_val (e : Table.entry) : centry :=
  match e with (op, b, v) => (zv op, (zv b, zv v)) end.

(** The table in memory: where the model has written, the model's entry;
    elsewhere what was there. *)
Fixpoint tabv (old : list centry) (t : Table.table) : list centry :=
  match old with
  | [] => []
  | o :: old' =>
      match t with
      | [] => o :: old'
      | Some e :: t' => entry_val e :: tabv old' t'
      | None :: t' => o :: tabv old' t'
      end
  end.

Lemma Zlength_tabv old : forall t, Zlength (tabv old t) = Zlength old.
Proof.
  induction old as [|o old IH]; intro t; [reflexivity|].
  destruct t as [|[e|] t]; cbn [tabv]; rewrite ?Zlength_cons, ?IH; reflexivity.
Qed.

Lemma Zlength_natv l : Zlength (natv l) = Zlength l.
Proof. apply Zlength_map. Qed.

Lemma Znth_natv_app l rest i :
  (i < length l)%nat ->
  Znth (Z.of_nat i) (natv l ++ rest) = nv (nth i l 0%nat).
Proof.
  intro H. rewrite app_Znth1 by (rewrite Zlength_natv, Zlength_correct; lia).
  unfold natv. rewrite Znth_map by (rewrite Zlength_correct; lia).
  f_equal. rewrite <- nth_Znth by (rewrite Zlength_correct; lia).
  rewrite Nat2Z.id. reflexivity.
Qed.

Lemma Znth_natv l i :
  (i < length l)%nat -> Znth (Z.of_nat i) (natv l) = nv (nth i l 0%nat).
Proof.
  intro H. rewrite <- (app_nil_r (natv l)). now apply Znth_natv_app.
Qed.

(** ** Casts that change nothing *)
Lemma zext8 x : 0 <= x < 256 -> Int.zero_ext 8 (Int.repr x) = Int.repr x.
Proof.
  intro H. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  simpl. lia.
Qed.
Lemma zext16 x : 0 <= x < 65536 -> Int.zero_ext 16 (Int.repr x) = Int.repr x.
Proof.
  intro H. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  simpl. lia.
Qed.

(** ** The tables of base values and extra bits *)
Lemma tables_range ty i :
  0 <= i < Zlength (Table.extra_of ty) ->
  0 <= Znth i (Table.extra_of ty) < 256
  /\ 0 <= Znth i (Table.base_of ty) < 65536.
Proof.
  intro H.
  assert (F : Forall (fun x => 0 <= x < 256) (Table.extra_of ty)
              /\ Forall (fun x => 0 <= x < 65536) (Table.base_of ty)
              /\ Zlength (Table.base_of ty) = Zlength (Table.extra_of ty)).
  { destruct ty; (split; [|split]); try reflexivity;
      repeat constructor; lia. }
  destruct F as (Fe & Fb & E). split.
  - exact (proj1 (Forall_Znth _ _) Fe i H).
  - apply (proj1 (Forall_Znth _ _) Fb i). rewrite E. exact H.
Qed.

Lemma Znth_zsv l i : 0 <= i < Zlength l -> Znth i (zsv l) = zv (Znth i l).
Proof. intro H. unfold zsv. now rewrite Znth_map. Qed.

Lemma nth_as_Znth (l : list Z) (i : nat) :
  (i < length l)%nat -> nth i l 0 = Znth (Z.of_nat i) l.
Proof.
  intro H. rewrite <- nth_Znth by (rewrite Zlength_correct; lia).
  now rewrite Nat2Z.id.
Qed.

Lemma shl_pow k :
  0 <= k < 32 -> Int.shl (Int.repr 1) (Int.repr k) = Int.repr (2 ^ k).
Proof.
  intro H. rewrite Int.shl_mul_two_p, Int.unsigned_repr by rep_lia.
  rewrite two_p_correct, mul_repr. f_equal. lia.
Qed.

(** ** The entry made for a symbol fits the fields of a [code] *)
Definition entry_fits (e : Table.entry) : Prop :=
  match e with (op, b, v) => 0 <= op < 256 /\ 0 <= b < 256 /\ 0 <= v < 65536 end.

Lemma entry_for_fits ty w b :
  (w < Safe.syms ty)%nat -> 0 <= b < 256 ->
  entry_fits (Table.entry_for ty w b).
Proof.
  intros Hw Hb. unfold Table.entry_for.
  destruct (Nat.ltb_spec (w + 1) (Table.match_of ty)).
  - unfold entry_fits. unfold Safe.syms in Hw. destruct ty; lia.
  - destruct (Nat.leb_spec (Table.match_of ty) w).
    + pose proof (Safe.within_tables ty w Hw H0) as [He Hbs].
      rewrite !nth_as_Znth by assumption.
      assert (Hi : 0 <= Z.of_nat (w - Table.match_of ty)
                   < Zlength (Table.extra_of ty))
        by (rewrite Zlength_correct; lia).
      pose proof (tables_range ty _ Hi) as [R1 R2].
      unfold entry_fits. lia.
    + unfold entry_fits. lia.
Qed.

(** ** Writing the same entry in several places *)
Lemma set_at_same_comm {A} (v : A) : forall l i j,
  Table.set_at i v (Table.set_at j v l) = Table.set_at j v (Table.set_at i v l).
Proof.
  induction l as [|a l IH]; intros i j; [destruct i, j; reflexivity|].
  destruct i, j; cbn [Table.set_at]; try reflexivity. now rewrite IH.
Qed.

Lemma set_at_fill e incr : forall m b i t,
  Table.set_at i (Some e) (Table.fill m b incr e t)
  = Table.fill m b incr e (Table.set_at i (Some e) t).
Proof.
  induction m as [|m IH]; intros b i t; [reflexivity|].
  cbn [Table.fill]. rewrite IH. f_equal. apply set_at_same_comm.
Qed.

(** One place more, below those written. *)
Lemma fill_one_more e incr m a t :
  Table.set_at (Z.to_nat a) (Some e) (Table.fill m (a + incr) incr e t)
  = Table.fill (S m) a incr e t.
Proof. cbn [Table.fill]. apply set_at_fill. Qed.

Lemma length_set_at {A} (v : A) : forall l i,
  length (Table.set_at i v l) = length l.
Proof.
  induction l as [|a l IH]; intro i; [destruct i; reflexivity|].
  destruct i; cbn [Table.set_at length]; [reflexivity | now rewrite IH].
Qed.

Lemma length_fill e incr : forall m b t,
  length (Table.fill m b incr e t) = length t.
Proof.
  induction m as [|m IH]; intros b t; [reflexivity|].
  cbn [Table.fill]. now rewrite IH, length_set_at.
Qed.

(** A write in the model is a write in memory. *)
Lemma tabv_set e : forall n old t,
  (n < length t)%nat -> (length t <= length old)%nat ->
  tabv old (Table.set_at n (Some e) t)
  = upd_Znth (Z.of_nat n) (tabv old t) (entry_val e).
Proof.
  induction n as [|n IH]; intros old t Hn Hl.
  - destruct t as [|h t]; [simpl in Hn; lia|].
    destruct old as [|o old]; [simpl in Hl; lia|].
    cbn [Table.set_at tabv]. destruct h; rewrite upd_Znth0; reflexivity.
  - destruct t as [|h t]; [simpl in Hn; lia|].
    destruct old as [|o old]; [simpl in Hl; lia|].
    simpl in Hn, Hl.
    cbn [Table.set_at tabv].
    destruct h; rewrite upd_Znth_cons by lia;
      replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia;
      rewrite <- IH by lia; reflexivity.
Qed.

Lemma tabv_set_Z e i old t :
  0 <= i < Z.of_nat (length t) -> (length t <= length old)%nat ->
  upd_Znth i (tabv old t) (entry_val e)
  = tabv old (Table.set_at (Z.to_nat i) (Some e) t).
Proof.
  intros Hi Hl. rewrite tabv_set by lia. now rewrite Z2Nat.id by lia.
Qed.

(** The table in two parts, at the place where [next] points. *)
Lemma table_split sh N (c : list (reptype tcode)) tab k :
  field_compatible (tarray tcode N) [] tab ->
  0 <= k <= N -> Zlength c = N ->
  data_at sh (tarray tcode N) c tab
  = (data_at sh (tarray tcode k) (sublist 0 k c) tab
     * data_at sh (tarray tcode (N - k)) (sublist k N c)
         (offset_val (4 * k) tab))%logic.
Proof.
  intros F Hk Hc.
  rewrite (split2_data_at_Tarray sh tcode N k c c (sublist 0 k c) (sublist k N c))
    by (auto; try lia; rewrite sublist_same; auto).
  f_equal. f_equal.
  rewrite field_address0_offset by auto with field_compatible.
  reflexivity.
Qed.

Lemma pow_split (C k : nat) :
  (k <= C)%nat ->
  Z.of_nat (2 ^ (C - k)) * 2 ^ Z.of_nat k = 2 ^ Z.of_nat C.
Proof.
  intro H. rewrite Nat2Z.inj_pow. change (Z.of_nat 2) with 2.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma pow_nat_pos (k : nat) : (1 <= 2 ^ k)%nat.
Proof. induction k; simpl; lia. Qed.

Lemma shru_repr h d :
  0 <= h <= Int.max_unsigned -> 0 <= d < 32 ->
  Int.shru (Int.repr h) (Int.repr d) = Int.repr (Z.shiftr h d).
Proof.
  intros Hh Hd. unfold Int.shru.
  rewrite !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma shiftr_small h d m :
  0 <= h -> 0 <= d -> Z.shiftr h d < m -> h < m * 2 ^ d.
Proof.
  intros Hh Hd Hs. rewrite Z.shiftr_div_pow2 in Hs by lia.
  assert (P : 0 < 2 ^ d) by lia.
  pose proof (Z.mul_succ_div_gt h (2 ^ d) P). nia.
Qed.

(** One more place written, as the two parts of the table see it. *)
Lemma fill_step_mem (old : list centry) e incr t (N NX a : Z) m :
  Zlength old = N -> Z.of_nat (length t) <= N -> 0 <= NX <= a ->
  a < Z.of_nat (length t) ->
  sublist 0 NX (tabv old (Table.fill (S m) a incr e t))
  = sublist 0 NX (tabv old (Table.fill m (a + incr) incr e t))
  /\ sublist NX N (tabv old (Table.fill (S m) a incr e t))
     = upd_Znth (a - NX)
         (sublist NX N (tabv old (Table.fill m (a + incr) incr e t)))
         (entry_val e).
Proof.
  intros HN Hl Hk Ha.
  rewrite <- fill_one_more.
  assert (Hlo : (length (Table.fill m (a + incr) incr e t) <= length old)%nat)
    by (rewrite length_fill; rewrite Zlength_correct in HN; lia).
  rewrite <- tabv_set_Z by first [exact Hlo | rewrite length_fill; lia].
  assert (HZ : Zlength (tabv old (Table.fill m (a + incr) incr e t)) = N)
    by (rewrite Zlength_tabv; exact HN).
  set (c := tabv old (Table.fill m (a + incr) incr e t)) in *.
  clearbody c. split.
  - apply sublist_upd_Znth_l; lia.
  - apply sublist_upd_Znth_lr; lia.
Qed.

(** ** One bit of a code *)
Lemma land_pow2 h k :
  0 <= k -> Z.land h (2 ^ k) = if Z.testbit h k then 2 ^ k else 0.
Proof.
  intros Hk. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec k n) as [->|Hne].
  - rewrite andb_true_r. destruct (Z.testbit h n) eqn:B.
    + rewrite Z.pow2_bits_true by lia. reflexivity.
    + rewrite Z.bits_0. reflexivity.
  - rewrite andb_false_r. destruct (Z.testbit h k).
    + rewrite Z.pow2_bits_false by lia. reflexivity.
    + rewrite Z.bits_0. reflexivity.
Qed.

Lemma and_bit h k :
  Int.and (Int.repr h) (Int.repr (2 ^ k))
  = Int.repr (Z.land h (2 ^ k)).
Proof. apply and_repr. Qed.

(** The bit that [incr] is at, as the loop of the backward increment
    moves it down: nought when it has gone below the lowest. *)
Definition incr_of (j : nat) : Z :=
  match j with O => 0 | S j' => 2 ^ Z.of_nat j' end.

Lemma incr_of_range j : (j <= 15)%nat -> 0 <= incr_of j <= 16384.
Proof.
  intro H. destruct j as [|j]; cbn [incr_of]; [lia|].
  assert (2 ^ Z.of_nat j <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 14) with 16384 in *. lia.
Qed.

Lemma incr_of_half j :
  Z.shiftr (incr_of (S j)) 1 = incr_of j.
Proof.
  cbn [incr_of]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  destruct j as [|j]; cbn [incr_of]; [reflexivity|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
Qed.

Lemma back_increment_range : forall L h,
  0 <= h -> 0 <= Table.back_increment L h < 2 ^ Z.of_nat L.
Proof.
  induction L as [|L IH]; intros h Hh; cbn [Table.back_increment].
  - change (2 ^ Z.of_nat 0) with 1. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct (Z.testbit h (Z.of_nat L)).
    + specialize (IH h Hh). lia.
    + assert (0 <= Z.land h (2 ^ Z.of_nat L - 1) < 2 ^ Z.of_nat L).
      { change (2 ^ Z.of_nat L - 1) with (Z.pred (2 ^ Z.of_nat L)).
        rewrite <- Z.ones_equiv, Z.land_ones by lia.
        apply Z.mod_pos_bound. lia. }
      lia.
Qed.

Lemma pow_le_16384 (j : nat) : (j <= 14)%nat -> 0 < 2 ^ Z.of_nat j <= 16384.
Proof.
  intro H. assert (2 ^ Z.of_nat j <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 14) with 16384 in *. lia.
Qed.

Lemma land_incr_zero h j :
  (j <= 15)%nat ->
  (Int.and (Int.repr h) (Int.repr (incr_of j)) = Int.zero
   <-> Z.land h (incr_of j) = 0).
Proof.
  intros Hj. rewrite and_repr.
  destruct j as [|j]; cbn [incr_of].
  - rewrite Z.land_0_r. split; reflexivity.
  - pose proof (pow_le_16384 j ltac:(lia)).
    rewrite land_pow2 by lia. destruct (Z.testbit h (Z.of_nat j)).
    + split; intro A; [ | rewrite A; reflexivity ].
      apply repr_inj_unsigned in A; [ exact A | rep_lia | rep_lia ].
    + split; reflexivity.
Qed.

Lemma bit_of_land h j :
  Z.testbit h (Z.of_nat j) = negb (Z.land h (2 ^ Z.of_nat j) =? 0).
Proof.
  rewrite land_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j)).
  destruct (Z.testbit h (Z.of_nat j)); [ | reflexivity ].
  destruct (Z.eqb_spec (2 ^ Z.of_nat j) 0); [lia | reflexivity].
Qed.

(** A write in a list of numbers is a write in memory. *)
Lemma natv_set v : forall l i,
  (i < length l)%nat ->
  upd_Znth (Z.of_nat i) (natv l) (nv v) = natv (Table.set_at i v l).
Proof.
  induction l as [|a l IH]; intros i Hi; [simpl in Hi; lia|].
  destruct i as [|i]; cbn [Table.set_at natv map].
  - apply upd_Znth0.
  - simpl in Hi. change (map (fun n : nat => nv n) l) with (natv l).
    rewrite upd_Znth_cons by lia.
    replace (Z.of_nat (S i) - 1) with (Z.of_nat i) by lia.
    rewrite IH by lia. reflexivity.
Qed.

Lemma nth_set_at_le (b : Z) v : forall l i,
  Forall (fun c => Z.of_nat c <= b) l -> Z.of_nat v <= b ->
  Forall (fun c => Z.of_nat c <= b) (Table.set_at i v l).
Proof.
  induction l as [|a l IH]; intros i F Hv; [destruct i; constructor|].
  inversion F; subst.
  destruct i; cbn [Table.set_at]; constructor; auto.
Qed.

Lemma Forall_nth_le (b : Z) : 0 <= b -> forall l i,
  Forall (fun c => Z.of_nat c <= b) l -> Z.of_nat (nth i l 0%nat) <= b.
Proof.
  intros Hb. induction l as [|a l IH]; intros i F; [destruct i; simpl; lia|].
  inversion F; subst. destruct i; simpl; auto.
Qed.

Lemma Forall_nth_le_nat (b : nat) : forall (l : list nat) i,
  Forall (fun c => (c <= b)%nat) l -> (nth i l 0 <= b)%nat.
Proof.
  induction l as [|a l IH]; intros i F; [destruct i; simpl; lia|].
  inversion F; subst. destruct i; simpl; auto.
Qed.

Lemma syms_le ty : (Safe.syms ty <= 288)%nat.
Proof. unfold Safe.syms. destruct ty; lia. Qed.

(** Places not yet written hold what was there. *)
Lemma tabv_app_none : forall (old : list centry) t k,
  tabv old (t ++ repeat None k) = tabv old t.
Proof.
  induction old as [|o old IH]; intros t k; [reflexivity|].
  destruct t as [|h t]; cbn [app tabv].
  - destruct k; cbn [repeat tabv]; [reflexivity|].
    f_equal. specialize (IH [] k). cbn [app] in IH. rewrite IH.
    destruct old; reflexivity.
  - destruct h; f_equal; apply IH.
Qed.

(** The difference of a pointer into a table of codes and the table. *)
Lemma code_diff0 n p j :
  field_compatible (tarray tcode n) [] p -> 0 <= j <= n -> n <= 65536 ->
  force_val (sem_sub_pp tcode (offset_val (4 * j) p) p) = Vlong (Int64.repr j).
Proof.
  intros F Hj Hn. assert (isptr p) by (destruct F; assumption).
  destruct p; try contradiction.
  simpl. unfold sem_sub_pp. rewrite if_true by reflexivity. simpl.
  rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l.
  unfold Ptrofs.divs. rewrite !Ptrofs.signed_repr by rep_lia.
  rewrite Z.mul_comm, Z.quot_mul by lia.
  unfold Vptrofs. simpl. unfold Ptrofs.to_int64.
  rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

(** ** The root index of a code, and the test against the last one linked *)
Lemma land_mask_range h r :
  0 <= r -> 0 <= Z.land h (2 ^ r - 1) < 2 ^ r.
Proof.
  intro Hr. change (2 ^ r - 1) with (Z.pred (2 ^ r)).
  rewrite <- Z.ones_equiv, Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma pow_le_32768 (r : nat) : (r <= 15)%nat -> 0 < 2 ^ Z.of_nat r <= 32768.
Proof.
  intro H. assert (2 ^ Z.of_nat r <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in *. lia.
Qed.

Lemma eq_low a lw :
  0 <= a < 65536 -> -1 <= lw < 65536 ->
  Int.eq (Int.repr a) (Int.repr lw) = (a =? lw).
Proof.
  intros Ha Hl. destruct (Z.eq_dec lw (-1)) as [->|Hn].
  - rewrite Int.eq_false.
    + destruct (Z.eqb_spec a (-1)); [lia | reflexivity].
    + intro A. apply (f_equal Int.unsigned) in A.
      rewrite Int.unsigned_repr in A by rep_lia.
      change (Int.unsigned (Int.repr (-1))) with 4294967295 in A. lia.
  - destruct (Z.eqb_spec a lw) as [->|Hne]; [apply Int.eq_true|].
    apply Int.eq_false. intro A. apply repr_inj_unsigned in A; rep_lia.
Qed.

(** ** "determine length of next table" *)
Lemma grow_stop f cnt mx drop curr lf :
  (mx <= curr + drop)%nat -> Table.grow f cnt mx drop curr lf = curr.
Proof.
  intro H. destruct f; cbn [Table.grow]; [reflexivity|].
  rewrite (proj2 (Nat.ltb_ge (curr + drop) mx) H). reflexivity.
Qed.

Lemma grow_step f cnt mx drop curr lf :
  (curr + drop < mx)%nat ->
  Table.grow (S f) cnt mx drop curr lf
  = (if lf - Z.of_nat (nth (curr + drop) cnt 0%nat) <=? 0 then curr
     else Table.grow f cnt mx drop (S curr)
            (2 * (lf - Z.of_nat (nth (curr + drop) cnt 0%nat)))).
Proof.
  intro H. cbn [Table.grow].
  rewrite (proj2 (Nat.ltb_lt (curr + drop) mx) H). reflexivity.
Qed.

(** A pointer into the table, moved on by a number of entries. *)
Lemma next_add p a k :
  isptr p -> 0 <= k <= Int.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tcode) tuint
               (offset_val (4 * a) p) (Vint (Int.repr k)))
  = offset_val (4 * (a + k)) p.
Proof.
  intros Hp Hk.
  change (sem_binary_operation' Oadd (tptr tcode) tuint
            (offset_val (4 * a) p) (Vint (Int.repr k)))
    with (sem_add_ptr_int tcode Unsigned (offset_val (4 * a) p)
            (Vint (Int.repr k))).
  rewrite sem_add_pi' by first [reflexivity | solve [auto] | rep_lia].
  change (sizeof tcode) with 4. rewrite offset_offset_val. f_equal. lia.
Qed.

Lemma shl1 x : Int.shl (Int.repr x) (Int.repr 1) = Int.repr (2 * x).
Proof.
  rewrite Int.shl_mul_two_p.
  change (two_p (Int.unsigned (Int.repr 1))) with 2.
  rewrite mul_repr. f_equal. lia.
Qed.

(** ** The type of code, as the C's number *)
Lemma code_is_lens ty :
  Int.repr (code_of ty) = Int.repr 1 -> ty = Table.LENS.
Proof.
  destruct ty; cbn [code_of]; intro A; try reflexivity;
    apply repr_inj_unsigned in A; rep_lia.
Qed.
Lemma code_is_dists ty :
  Int.repr (code_of ty) = Int.repr 2 -> ty = Table.DISTS.
Proof.
  destruct ty; cbn [code_of]; intro A; try reflexivity;
    apply repr_inj_unsigned in A; rep_lia.
Qed.
Lemma code_not_lens ty :
  Int.repr (code_of ty) <> Int.repr 1 -> ty <> Table.LENS.
Proof. intros A B. apply A. rewrite B. reflexivity. Qed.
Lemma code_not_dists ty :
  Int.repr (code_of ty) <> Int.repr 2 -> ty <> Table.DISTS.
Proof. intros A B. apply A. rewrite B. reflexivity. Qed.

Lemma zlt_ltb a b : proj_sumbool (zlt a b) = (a <? b).
Proof. destruct (zlt a b); destruct (Z.ltb_spec a b); try reflexivity; lia. Qed.

(** The link's value: the number of entries from the table's start, as
    the C casts it. *)
Lemma link_val j :
  0 <= j < 65536 ->
  force_val (sem_cast_i2i I16 Unsigned
               (force_val (sem_cast_l2i I16 Unsigned (Vlong (Int64.repr j)))))
  = Vint (Int.repr j).
Proof.
  intro H. simpl.
  rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia.
  rewrite !zext16 by lia. reflexivity.
Qed.

(** One entry set, in the part of the table that [next] points at. *)
Lemma set_step_mem (old : list centry) e t (N NX a : Z) :
  Zlength old = N -> Z.of_nat (length t) <= N -> 0 <= NX <= a ->
  a < Z.of_nat (length t) ->
  sublist 0 NX (tabv old (Table.set_at (Z.to_nat a) (Some e) t))
  = sublist 0 NX (tabv old t)
  /\ sublist NX N (tabv old (Table.set_at (Z.to_nat a) (Some e) t))
     = upd_Znth (a - NX) (sublist NX N (tabv old t)) (entry_val e).
Proof.
  intros HN Hl Hk Ha.
  assert (Hlo : (length t <= length old)%nat)
    by (rewrite Zlength_correct in HN; lia).
  rewrite <- tabv_set_Z by first [exact Hlo | lia].
  assert (HZ : Zlength (tabv old t) = N) by (rewrite Zlength_tabv; exact HN).
  set (c := tabv old t) in *. clearbody c. split.
  - apply sublist_upd_Znth_l; lia.
  - apply sublist_upd_Znth_lr; lia.
Qed.

Lemma table_add p k :
  isptr p -> 0 <= k <= Int.max_unsigned ->
  force_val (sem_add_ptr_int tcode Unsigned p (Vint (Int.repr k)))
  = offset_val (4 * k) p.
Proof.
  intros Hp Hk.
  rewrite sem_add_pi' by first [reflexivity | solve [auto] | rep_lia].
  reflexivity.
Qed.

Lemma code_range ty : 0 <= code_of ty <= 2.
Proof. destruct ty; cbn [code_of]; lia. Qed.
Lemma code_is_codes ty : code_of ty = 0 -> ty = Table.CODES.
Proof. destruct ty; cbn [code_of]; intro A; try reflexivity; lia. Qed.
Lemma code_1_lens ty : code_of ty = 1 -> ty = Table.LENS.
Proof. destruct ty; cbn [code_of]; intro A; try reflexivity; lia. Qed.
Lemma code_2_dists ty : code_of ty = 2 -> ty = Table.DISTS.
Proof. destruct ty; cbn [code_of]; intro A; try reflexivity; lia. Qed.

Lemma tabv_none (old : list centry) k : tabv old (repeat None k) = old.
Proof.
  pose proof (tabv_app_none old [] k) as A. cbn [app] in A. rewrite A.
  destruct old; reflexivity.
Qed.
