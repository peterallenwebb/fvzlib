(** The loop of inflate_table with sub-tables: what each step keeps. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order.
Import ListNotations.
Open Scope Z_scope.

(** ** Arithmetic *)

Lemma nat_pow_Z n : Z.of_nat (2 ^ n) = 2 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma mod_pow_mod x m n :
  (m <= n)%nat -> (x mod 2 ^ Z.of_nat n) mod 2 ^ Z.of_nat m = x mod 2 ^ Z.of_nat m.
Proof.
  intro H. replace (Z.of_nat n) with (Z.of_nat m + Z.of_nat (n - m)) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.rem_mul_r by (try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg; lia).
  rewrite (Z.mul_comm (2 ^ Z.of_nat m)), Z.mod_add by (apply Z.pow_nonzero; lia).
  apply Z.mod_mod. apply Z.pow_nonzero; lia.
Qed.

Lemma split_mod x r e :
  x mod 2 ^ Z.of_nat (r + e)
  = x mod 2 ^ Z.of_nat r + 2 ^ Z.of_nat r * ((x / 2 ^ Z.of_nat r) mod 2 ^ Z.of_nat e).
Proof.
  rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
  apply Z.rem_mul_r; [apply Z.pow_nonzero; lia|apply Z.pow_pos_nonneg; lia].
Qed.

Lemma add_mul_mod h k d m :
  (m <= d)%nat -> (h + k * 2 ^ Z.of_nat d) mod 2 ^ Z.of_nat m = h mod 2 ^ Z.of_nat m.
Proof.
  intro H. replace (Z.of_nat d) with (Z.of_nat (d - m) + Z.of_nat m) by lia.
  rewrite Z.pow_add_r, Z.mul_assoc by lia.
  apply Z.mod_add. apply Z.pow_nonzero; lia.
Qed.

(** A place that [fill] does not come to is as it was. *)
Lemma fill_other n here incr : forall at_ t j,
  0 <= at_ -> 0 <= incr ->
  (forall k, (k < n)%nat -> Z.of_nat j <> at_ + Z.of_nat k * incr) ->
  nth j (fill n at_ incr here t) None = nth j t None.
Proof.
  induction n as [|n IH]; intros at_ t j A I H; [reflexivity|].
  cbn [fill]. rewrite IH.
  - rewrite nth_set_at.
    destruct (Nat.eqb_spec j (Z.to_nat at_)) as [->|N]; [|reflexivity].
    exfalso. apply (H 0%nat); [lia|]. rewrite Z2Nat.id by lia. cbn. lia.
  - lia.
  - exact I.
  - intros k Hk. specialize (H (S k) ltac:(lia)).
    rewrite Nat2Z.inj_succ in H. lia.
Qed.

Lemma ascending_cross (xs ys : list nat) x y :
  ascending (xs ++ ys) -> In x xs -> In y ys -> (x <= y)%nat.
Proof.
  induction xs as [|x0 xs IH]; [intros _ []|].
  cbn. intros [H A] [->|I] Iy.
  - apply H. apply in_or_app. now right.
  - now apply IH.
Qed.

Section Within.
Variables (ty : codetype) (lens : list nat) (root : nat).
Hypothesis F : full 15 lens.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).

(** The code of a symbol as zlib holds it. *)
Definition rv (s : nat) : Z := R (lenof lens s) (code_value lens s).

Lemma rv_range s : 0 <= rv s < 2 ^ Z.of_nat (lo s).
Proof. apply R_bound. Qed.

Lemma lowof_is s : lowof s = rv s mod 2 ^ Z.of_nat root.
Proof. reflexivity. Qed.

(** ** The walk of the codes *)

Lemma trace_length xs : forall h, length (trace lens xs h) = length xs.
Proof. induction xs as [|x xs IH]; intro h; cbn; [reflexivity|now rewrite IH]. Qed.

Lemma huff_at pre a rest :
  sorted lens = pre ++ a :: rest -> huff_end lens pre 0 = rv a.
Proof.
  intro E. pose proof (proj1 (sorted_trace lens)) as T.
  rewrite E, trace_app, map_app in T. cbn [trace map] in T.
  apply (f_equal (fun l => nth (length pre) l (0%nat, 0))) in T.
  rewrite <- (trace_length pre 0) in T at 1. rewrite nth_middle in T.
  rewrite <- (length_map (fun s => (s, R (lo s) (code_value lens s))) pre) in T.
  rewrite nth_middle in T. injection T as T. exact T.
Qed.

Lemma huff_next pre a b rest :
  sorted lens = pre ++ a :: b :: rest -> back_increment (lo a) (rv a) = rv b.
Proof.
  intro E. rewrite <- (huff_at pre a (b :: rest) E).
  replace (pre ++ a :: b :: rest) with ((pre ++ [a]) ++ b :: rest) in E
    by (rewrite <- app_assoc; reflexivity).
  rewrite <- (huff_at _ _ _ E), huff_end_app. reflexivity.
Qed.

Lemma huff_last pre a :
  sorted lens = pre ++ [a] -> back_increment (lo a) (rv a) = 0.
Proof.
  intro E. pose proof (full_ends_at_nought lens F) as Z0.
  rewrite E, huff_end_app in Z0. cbn [huff_end] in Z0.
  rewrite (huff_at pre a [] E) in Z0. exact Z0.
Qed.

Lemma before_shorter pre a rest s :
  sorted lens = pre ++ a :: rest -> In s pre -> (lo s <= lo a)%nat.
Proof.
  intros E I. pose proof (sorted_ascending lens) as A.
  rewrite E, map_app in A.
  apply (ascending_cross _ _ _ _ A); [now apply in_map|now left].
Qed.

(** Two codes that come one before the other do not begin alike. *)
Lemma clash pre a rest s :
  sorted lens = pre ++ a :: rest -> In s pre -> (lo s <= lo a)%nat ->
  rv a mod 2 ^ Z.of_nat (lo s) = rv s -> False.
Proof.
  intros E I L M.
  assert (Is : In s (sorted lens)) by (rewrite E; apply in_or_app; now left).
  assert (Ia : In a (sorted lens)) by (rewrite E; apply in_or_app; right; now left).
  assert (Eq : s = a) by (apply (no_prefix lens s a F Is Ia L M)).
  subst s. pose proof (before_le lens _ _ _ _ E I).
  destruct (wt_positive lens a Ia). lia.
Qed.

(** ** What the table holds for a symbol

    For a code no longer than the root: its entry at every place of the
    root table whose low bits are the code.  For a longer code: a link
    at the place of its first [root] bits, to a sub-table that holds its
    entry at every place whose low bits are the rest of the code.  The
    sub-table lies wholly before [nx], or it is the one being filled:
    it is at [nx], of [cu] bits, for the beginning [lw]. *)
Definition ent (t : table) (nx : Z) (cu : nat) (lw : Z) (s : nat) : Prop :=
  ((lo s <= root)%nat ->
     forall j, (j < 2 ^ root)%nat ->
       Z.of_nat j mod 2 ^ Z.of_nat (lo s) = rv s ->
       nth j t None = Some (entry_for ty s (Z.of_nat (lo s))))
  /\ ((root < lo s)%nat ->
      exists c off,
        nth (Z.to_nat (lowof s)) t None
        = Some (Z.of_nat c, Z.of_nat root, off)
        /\ (lo s - root <= c <= 15)%nat /\ 2 ^ Z.of_nat root <= off
        /\ (forall j, (j < 2 ^ c)%nat ->
              Z.of_nat j mod 2 ^ Z.of_nat (lo s - root)
              = rv s / 2 ^ Z.of_nat root ->
              nth (Z.to_nat (off + Z.of_nat j)) t None
              = Some (entry_for ty s (Z.of_nat (lo s - root))))
        /\ (off + 2 ^ Z.of_nat c <= nx
            \/ (off = nx /\ c = cu /\ lowof s = lw))).

(** **A step in the root table.** *)
Lemma fill_A pre a rest (t : table) :
  sorted lens = pre ++ a :: rest -> (lo a <= root)%nat ->
  length t = (2 ^ root)%nat ->
  (forall s, In s pre -> ent t 0 root (-1) s) ->
  forall s, In s (pre ++ [a]) ->
  ent (fill (2 ^ (root - lo a)) (rv a) (2 ^ Z.of_nat (lo a))
         (entry_for ty a (Z.of_nat (lo a))) t) 0 root (-1) s.
Proof.
  intros E La Len H s I. apply in_app_or in I. destruct I as [I|[<-|[]]].
  - pose proof (before_shorter _ _ _ _ E I) as Ls.
    destruct (H s I) as [E1 _]. split; [|lia].
    intros _ j Hj Hm.
    rewrite fill_other;
      [apply E1; [lia|exact Hj|exact Hm]|apply (proj1 (rv_range a))
      |apply Z.pow_nonneg; lia|].
    intros k Hk Eq. apply (clash _ _ _ _ E I Ls).
    rewrite <- Hm, Eq. symmetry. now apply add_mul_mod.
  - split; [|lia]. intros _ j Hj Hm.
    apply fill_low; [apply rv_range|exact La|exact Hj|exact Len|exact Hm].
Qed.

(** **A step in a sub-table.** *)
Lemma fill_B pre a rest (t : table) nx cu :
  sorted lens = pre ++ a :: rest -> (root < lo a)%nat ->
  2 ^ Z.of_nat root <= nx -> nx + 2 ^ Z.of_nat cu = Z.of_nat (length t) ->
  nth (Z.to_nat (lowof a)) t None = Some (Z.of_nat cu, Z.of_nat root, nx) ->
  (lo a - root <= cu <= 15)%nat ->
  (forall s, In s pre -> ent t nx cu (lowof a) s) ->
  let t1 := fill (2 ^ (cu - (lo a - root))) (nx + rv a / 2 ^ Z.of_nat root)
              (2 ^ Z.of_nat (lo a - root))
              (entry_for ty a (Z.of_nat (lo a - root))) t in
  nth (Z.to_nat (lowof a)) t1 None = Some (Z.of_nat cu, Z.of_nat root, nx)
  /\ forall s, In s (pre ++ [a]) -> ent t1 nx cu (lowof a) s.
Proof.
  intros E La Nx Len Lk Dc H t1.
  set (d := (lo a - root)%nat) in *. set (q := rv a / 2 ^ Z.of_nat root) in *.
  pose proof (rv_range a) as Ra.
  assert (P2 : 0 < 2 ^ Z.of_nat root) by (apply Z.pow_pos_nonneg; lia).
  assert (Pd : 0 < 2 ^ Z.of_nat d) by (apply Z.pow_pos_nonneg; lia).
  assert (Q : 0 <= q < 2 ^ Z.of_nat d).
  { unfold q. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|].
    rewrite <- Z.pow_add_r by lia. replace (Z.of_nat root + Z.of_nat d)
      with (Z.of_nat (lo a)) by lia. lia. }
  pose proof (lowof_range lens root a) as Rla.
  assert (Other : forall j, (Z.of_nat j < nx) ->
            nth j t1 None = nth j t None).
  { intros j Hj. unfold t1. apply fill_other; [lia|lia|].
    intros k Hk. assert (0 <= Z.of_nat k * 2 ^ Z.of_nat d) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Lk1 : nth (Z.to_nat (lowof a)) t1 None
                = Some (Z.of_nat cu, Z.of_nat root, nx)).
  { rewrite Other; [exact Lk|]. rewrite Z2Nat.id by lia. lia. }
  split; [exact Lk1|].
  intros s I. apply in_app_or in I. destruct I as [I|[<-|[]]].
  - pose proof (before_shorter _ _ _ _ E I) as Ls.
    destruct (H s I) as [E1 E2]. split.
    + intros Lr j Hj Hm. rewrite Other; [now apply E1|].
      apply Nat2Z.inj_lt in Hj. rewrite nat_pow_Z in Hj. lia.
    + intros Lr. destruct (E2 Lr) as (c & off & Lks & Dcs & Off & Ents & Cl).
      exists c, off. pose proof (lowof_range lens root s) as Rls.
      split; [|split; [exact Dcs|split; [exact Off|split; [|exact Cl]]]].
      * rewrite Other; [exact Lks|]. rewrite Z2Nat.id by lia. lia.
      * intros j Hj Hm.
        assert (Jz : Z.of_nat j < 2 ^ Z.of_nat c) by (rewrite <- nat_pow_Z; lia).
        unfold t1. rewrite fill_other; [now apply Ents|lia|lia|].
        intros k Hk Eq. rewrite Z2Nat.id in Eq by lia.
        assert (Kn : 0 <= Z.of_nat k * 2 ^ Z.of_nat d) by (apply Z.mul_nonneg_nonneg; lia).
        destruct Cl as [Cl|(-> & -> & Lw)]; [lia|].
        assert (Ej : Z.of_nat j = q + Z.of_nat k * 2 ^ Z.of_nat d) by lia.
        apply (clash _ _ _ _ E I Ls).
        set (e := (lo s - root)%nat) in *.
        replace (lo s) with (root + e)%nat by lia.
        rewrite split_mod. fold q.
        rewrite Ej, add_mul_mod in Hm by lia. rewrite Hm.
        change (rv a mod 2 ^ Z.of_nat root) with (lowof a). rewrite <- Lw.
        unfold Order.lowof. fold (rv s).
        rewrite (Z.div_mod (rv s) (2 ^ Z.of_nat root)) at 3 by lia. lia.
  - split; [lia|]. intros _. exists cu, nx.
    split; [exact Lk1|split; [exact Dc|split; [exact Nx|split]]].
    + intros j Hj Hm.
      assert (Jz : Z.of_nat j < 2 ^ Z.of_nat cu) by (rewrite <- nat_pow_Z; lia).
      unfold t1. apply (fill_hit _ _ _ _ _ _ (Z.to_nat (Z.of_nat j / 2 ^ Z.of_nat d)));
        [lia|lia| | |].
      * apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        rewrite nat_pow_Z. apply Z.div_lt_upper_bound; [lia|].
        rewrite <- Z.pow_add_r by lia.
        replace (Z.of_nat d + Z.of_nat (cu - d)) with (Z.of_nat cu) by lia. exact Jz.
      * rewrite !Z2Nat.id by (try apply Z.div_pos; lia).
        rewrite (Z.div_mod (Z.of_nat j) (2 ^ Z.of_nat d)) at 1 by lia.
        fold d in Hm. fold q in Hm. rewrite Hm. ring.
      * apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        apply (Z.lt_le_trans _ (nx + 2 ^ Z.of_nat cu)); [lia|].
        apply Z.eq_le_incl. exact Len.
    + right. repeat split.
Qed.

(** **A new sub-table,** and its link. *)
Lemma new_table P (t1 : table) nx cu lw low1 c1 :
  (2 ^ root <= length t1)%nat -> nx + 2 ^ Z.of_nat cu = Z.of_nat (length t1) ->
  0 <= low1 < 2 ^ Z.of_nat root ->
  (forall s, In s P -> (lo s <= root)%nat -> low1 mod 2 ^ Z.of_nat (lo s) <> rv s) ->
  (forall s, In s P -> (root < lo s)%nat -> lowof s <> low1) ->
  (forall s, In s P -> ent t1 nx cu lw s) ->
  forall s, In s P ->
  ent (set_at (Z.to_nat low1)
         (Some (Z.of_nat c1, Z.of_nat root, nx + 2 ^ Z.of_nat cu))
         (t1 ++ repeat None (2 ^ c1)))
      (nx + 2 ^ Z.of_nat cu) c1 low1 s.
Proof.
  intros Len U0 Lr C1 C2 E s I. destruct (E s I) as [E1 E2].
  assert (Zr : Z.of_nat (2 ^ root) = 2 ^ Z.of_nat root) by apply nat_pow_Z.
  assert (Pc : 0 < 2 ^ Z.of_nat cu) by (apply Z.pow_pos_nonneg; lia).
  split.
  - intros Ls j Hj Hm. rewrite nth_set_at.
    destruct (Nat.eqb_spec j (Z.to_nat low1)) as [->|N].
    + exfalso. apply (C1 s I Ls). rewrite Z2Nat.id in Hm by lia. exact Hm.
    + cbn [andb]. rewrite app_nth1 by lia. now apply E1.
  - intros Ls. destruct (E2 Ls) as (c & off & Lk & Dc & Off & Ents & Cl).
    exists c, off. pose proof (lowof_range lens root s) as Rs.
    split; [|split; [exact Dc|split; [exact Off|split]]].
    + rewrite nth_set_at.
      destruct (Nat.eqb_spec (Z.to_nat (lowof s)) (Z.to_nat low1)) as [Eq|N].
      * exfalso. apply (C2 s I Ls). apply Z2Nat.inj in Eq; lia.
      * cbn [andb]. rewrite app_nth1; [exact Lk|].
        apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
    + intros j Hj Hm. rewrite nth_set_at.
      assert (Jz : Z.of_nat j < 2 ^ Z.of_nat c) by (rewrite <- nat_pow_Z; lia).
      destruct (Nat.eqb_spec (Z.to_nat (off + Z.of_nat j)) (Z.to_nat low1)) as [Eq|N].
      * exfalso. apply Z2Nat.inj in Eq; lia.
      * cbn [andb]. rewrite app_nth1; [now apply Ents|].
        apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        destruct Cl as [Cl|(-> & -> & _)]; lia.
    + left. destruct Cl as [Cl|(-> & -> & _)]; lia.
Qed.

End Within.
