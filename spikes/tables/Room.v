(** The room a table needs: a count of entries as a sum over the
    lengths, and a search that is proven to bound it for every complete
    code.

    The search is that of zlib's examples/enough.c, kept to the largest
    count for each state.  Nothing here is about the model of
    inflate_table or about zlib's C. *)
From Stdlib Require Import ZArith List Lia FMapPositive Bool.
Import ListNotations.
Open Scope Z_scope.
Module M := PositiveMap.

(** ** The count, length by length

    [left] is the number of bit patterns of this length that no shorter
    code begins.  [use] of them are codes.  [S] is the size of a
    sub-table opened at this length, or 0 where the length is within
    the root table. *)
Definition size (root len : Z) : Z :=
  if len <=? root then 0 else 2 ^ (len - root).

(** The entries added at one length: [S] for each sub-table opened,
    and [S] more when the last one is not full and so goes on to the
    next length, twice the size. *)
Definition incr_at (S left use : Z) : Z :=
  if S =? 0 then 0
  else S * (left / S - (left - use) / S
            + (if (left - use) mod S =? 0 then 0 else 1)).

Definition incr (root len left use : Z) : Z := incr_at (size root len) left use.

Fixpoint reckon_from (root len left : Z) (cs : list Z) : Z :=
  match cs with
  | [] => 0
  | c :: cs' => incr root len left c
                + reckon_from root (len + 1) (2 * (left - c)) cs'
  end.

(** [cs] is the number of codes of each length, from 1. *)
Definition reckon (root : Z) (cs : list Z) : Z :=
  2 ^ root + reckon_from root 1 2 cs.

(** The counts from here on use up [n] symbols and every pattern. *)
Fixpoint completes (cs : list Z) (n left : Z) : Prop :=
  match cs with
  | [] => n = 0 /\ left = 0
  | c :: cs' => 0 <= c <= left /\ c <= n
                /\ completes cs' (n - c) (2 * (left - c))
  end.

Lemma completes_between cs : forall n left,
  cs <> [] -> completes cs n left ->
  left <= n <= left * 2 ^ (Z.of_nat (length cs) - 1).
Proof.
  induction cs as [|c cs IH]; intros n left NE C; [congruence|].
  destruct C as (C1 & C2 & C3).
  destruct cs as [|d cs].
  - destruct C3 as [C3 C4]. change (Z.of_nat (length [c]) - 1) with 0.
    rewrite Z.pow_0_r. lia.
  - assert (NE' : d :: cs <> []) by discriminate.
    specialize (IH _ _ NE' C3).
    set (j := Z.of_nat (length (d :: cs)) - 1) in *.
    replace (Z.of_nat (length (c :: d :: cs)) - 1) with (j + 1)
      by (unfold j; cbn [length]; lia).
    assert (J : 0 <= j) by (unfold j; cbn [length]; lia).
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    assert (P : 1 <= 2 ^ j) by (pose proof (Z.pow_pos_nonneg 2 j); lia).
    nia.
Qed.

(** ** The search *)

Definition key (n left : Z) : positive := Z.to_pos (1 + n + 512 * left).
Definition key_n (k : positive) : Z := (Z.pos k - 1) mod 512.
Definition key_left (k : positive) : Z := (Z.pos k - 1) / 512.

Lemma key_back n left :
  0 <= n < 512 -> 0 <= left ->
  key_n (key n left) = n /\ key_left (key n left) = left.
Proof.
  intros N L. unfold key_n, key_left, key.
  rewrite Z2Pos.id by lia.
  replace (1 + n + 512 * left - 1) with (n + left * 512) by lia.
  rewrite Z.mod_add, Z.div_add, Z.mod_small, Z.div_small by lia. lia.
Qed.

(** Keep the largest count for a state. *)
Definition put (k : positive) (v : Z) (m : M.t Z) : M.t Z :=
  match M.find k m with
  | Some w => if w <? v then M.add k v m else m
  | None => M.add k v m
  end.

Fixpoint spread (cnt : nat) (S n left use mem : Z) (m : M.t Z) : M.t Z :=
  match cnt with
  | O => m
  | Datatypes.S c =>
      spread c S n left (use + 1) mem
        (put (key (n - use) (2 * (left - use))) (mem + incr_at S left use) m)
  end.

(** The fewest and the most codes of this length that leave a code
    that can be completed; [K] is 2 to the number of lengths after
    this one. *)
Definition least (n left : Z) : Z := Z.max (2 * left - n) 0.
Definition most (K n left : Z) : Z :=
  if K =? 1 then left else (left * K - n) / (K - 1).

Definition expand (S K : Z) (k : positive) (mem : Z) (next : M.t Z) : M.t Z :=
  let n := key_n k in
  let left := key_left k in
  let lo := least n left in
  let hi := most K n left in
  if hi <? lo then next
  else spread (Z.to_nat (hi - lo + 1)) S n left lo mem next.

(** [j] lengths are left, this one among them. *)
Fixpoint layers (j : nat) (root len : Z) (cur : M.t Z) : M.t Z :=
  match j with
  | O => cur
  | Datatypes.S j' =>
      layers j' root (len + 1)
        (M.fold (expand (size root len) (2 ^ Z.of_nat j')) cur (M.empty Z))
  end.

Fixpoint tops (k : nat) (m mem : Z) (acc : M.t Z) : M.t Z :=
  match k with
  | O => acc
  | Datatypes.S k' => tops k' (m + 1) mem (put (key m 2) mem acc)
  end.

(** The largest count the search comes to, for codes of 2 to [syms]
    symbols and lengths 1 to [mx]. *)
Definition room (syms root : Z) (mx : nat) : option Z :=
  M.find (key 0 0)
    (layers mx root 1 (tops (Z.to_nat (syms - 1)) 2 (2 ^ root) (M.empty Z))).

(** ** The search covers every complete code *)

Definition ge_at (m : M.t Z) (k : positive) (v : Z) : Prop :=
  exists w, M.find k m = Some w /\ v <= w.
Definition keeps (m m' : M.t Z) : Prop := forall k v, ge_at m k v -> ge_at m' k v.

Lemma keeps_refl m : keeps m m.
Proof. intros k v H. exact H. Qed.
Lemma keeps_trans m1 m2 m3 : keeps m1 m2 -> keeps m2 m3 -> keeps m1 m3.
Proof. intros A B k v H. apply B, A, H. Qed.
Lemma ge_at_less m k v v' : ge_at m k v -> v' <= v -> ge_at m k v'.
Proof. intros (w & F & L) H. exists w. split; [exact F|lia]. Qed.

Lemma put_at k v m : ge_at (put k v m) k v.
Proof.
  unfold put, ge_at. destruct (M.find k m) as [w|] eqn:F.
  - destruct (w <? v) eqn:T.
    + exists v. rewrite M.gss. split; [reflexivity|lia].
    + apply Z.ltb_ge in T. exists w. split; [exact F|lia].
  - exists v. rewrite M.gss. split; [reflexivity|lia].
Qed.

Lemma put_keeps k v m : keeps m (put k v m).
Proof.
  intros k' x (w' & F' & L'). unfold put, ge_at.
  destruct (Pos.eq_dec k' k) as [->|NE].
  - rewrite F'. destruct (w' <? v) eqn:T.
    + apply Z.ltb_lt in T. exists v. rewrite M.gss. split; [reflexivity|lia].
    + exists w'. split; [exact F'|lia].
  - destruct (M.find k m) as [w|].
    + destruct (w <? v).
      * exists w'. rewrite M.gso by exact NE. split; [exact F'|lia].
      * exists w'. split; [exact F'|lia].
    + exists w'. rewrite M.gso by exact NE. split; [exact F'|lia].
Qed.

Lemma spread_keeps cnt S n left : forall use mem m,
  keeps m (spread cnt S n left use mem m).
Proof.
  induction cnt as [|c IH]; intros use mem m; [apply keeps_refl|].
  cbn [spread]. eapply keeps_trans; [apply put_keeps|apply IH].
Qed.

Lemma spread_at cnt S n left mem : forall use m u,
  use <= u < use + Z.of_nat cnt ->
  ge_at (spread cnt S n left use mem m) (key (n - u) (2 * (left - u)))
        (mem + incr_at S left u).
Proof.
  induction cnt as [|c IH]; intros use m u R; [cbn in R; lia|].
  cbn [spread]. destruct (Z.eq_dec u use) as [->|NE].
  - apply spread_keeps, put_at.
  - apply IH. lia.
Qed.

Lemma expand_keeps S K k mem next : keeps next (expand S K k mem next).
Proof.
  unfold expand. destruct (_ <? _); [apply keeps_refl|apply spread_keeps].
Qed.

Lemma expand_at S K k mem next u :
  least (key_n k) (key_left k) <= u <= most K (key_n k) (key_left k) ->
  ge_at (expand S K k mem next)
        (key (key_n k - u) (2 * (key_left k - u))) (mem + incr_at S (key_left k) u).
Proof.
  intros R. unfold expand.
  destruct (_ <? _) eqn:T; [apply Z.ltb_lt in T; lia|].
  apply spread_at. lia.
Qed.

Definition step (S K : Z) (a : M.t Z) (p : positive * Z) : M.t Z :=
  expand S K (fst p) (snd p) a.

Lemma fold_keeps S K : forall l acc, keeps acc (fold_left (step S K) l acc).
Proof.
  induction l as [|p l IH]; intros acc; [apply keeps_refl|].
  cbn [fold_left]. eapply keeps_trans; [apply expand_keeps|apply IH].
Qed.

Lemma fold_at S K : forall l acc k mem u,
  In (k, mem) l ->
  least (key_n k) (key_left k) <= u <= most K (key_n k) (key_left k) ->
  ge_at (fold_left (step S K) l acc)
        (key (key_n k - u) (2 * (key_left k - u))) (mem + incr_at S (key_left k) u).
Proof.
  induction l as [|p l IH]; intros acc k mem u I R; [destruct I|].
  cbn [fold_left]. destruct I as [->|I].
  - apply fold_keeps. unfold step. cbn [fst snd]. now apply expand_at.
  - now apply IH.
Qed.

(** A number of codes that leaves a code that can be completed is one
    the search tries. *)
Lemma tried c cs n left :
  completes (c :: cs) n left ->
  least n left <= c <= most (2 ^ Z.of_nat (length cs)) n left.
Proof.
  intros C. pose proof C as (C1 & C2 & C3).
  unfold least, most. destruct cs as [|d cs].
  - destruct C3 as [C3 C4]. cbn [length]. change (2 ^ Z.of_nat 0) with 1.
    change (1 =? 1) with true. cbv iota. lia.
  - assert (NE : d :: cs <> []) by discriminate.
    pose proof (completes_between _ _ _ NE C3) as B.
    set (j := Z.of_nat (length (d :: cs)) - 1) in *.
    assert (J : 0 <= j) by (unfold j; cbn [length]; lia).
    replace (Z.of_nat (length (d :: cs))) with (j + 1) by (unfold j; lia).
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    assert (P : 1 <= 2 ^ j) by (pose proof (Z.pow_pos_nonneg 2 j); lia).
    set (p := 2 ^ j) in *.
    destruct (p * 2 =? 1) eqn:T; [apply Z.eqb_eq in T; lia|].
    split; [lia|].
    apply Z.div_le_lower_bound; [lia|]. nia.
Qed.

Lemma layers_cover syms root :
  syms < 512 ->
  forall cs len cur n left mem,
  completes cs n left -> 0 <= n <= syms -> 0 <= left ->
  ge_at cur (key n left) mem ->
  ge_at (layers (length cs) root len cur) (key 0 0)
        (mem + reckon_from root len left cs).
Proof.
  intros Sy. induction cs as [|c cs IH]; intros len cur n left mem C N L G.
  - destruct C as [-> ->]. cbn. now rewrite Z.add_0_r.
  - cbn [length layers reckon_from]. pose proof C as (C1 & C2 & C3).
    rewrite Z.add_assoc. apply (IH _ _ (n - c) (2 * (left - c))); [exact C3|lia|lia|].
    destruct G as (w & F & Lw).
    apply M.elements_correct in F.
    rewrite M.fold_1.
    destruct (key_back n left ltac:(lia) L) as [Kn Kl].
    pose proof (fold_at (size root len) (2 ^ Z.of_nat (length cs))
                  (M.elements cur) (M.empty Z) (key n left) w c F) as H.
    rewrite Kn, Kl in H. specialize (H (tried _ _ _ _ C)).
    eapply ge_at_less; [exact H|]. unfold incr. lia.
Qed.

Lemma tops_at k : forall m mem acc x,
  m <= x < m + Z.of_nat k -> ge_at (tops k m mem acc) (key x 2) mem.
Proof.
  induction k as [|k IH]; intros m mem acc x R; [cbn in R; lia|].
  cbn [tops]. destruct (Z.eq_dec x m) as [->|NE].
  - assert (K : forall j a b, keeps b (tops j a mem b)).
    { induction j as [|j IHj]; intros a b; [apply keeps_refl|].
      cbn [tops]. eapply keeps_trans; [apply put_keeps|apply IHj]. }
    apply K, put_at.
  - apply IH. lia.
Qed.

(** **The bound.**  Whatever the search comes to is at least the count
    of every complete code of no more symbols and no longer codes. *)
Theorem room_bounds syms root cs n B :
  syms < 512 ->
  room syms root (length cs) = Some B ->
  completes cs n 2 -> n <= syms ->
  reckon root cs <= B.
Proof.
  intros Sy R C N. unfold room in R.
  assert (NE : cs <> []) by (intros ->; cbn in C; lia).
  pose proof (completes_between _ _ _ NE C) as Bt.
  pose proof (layers_cover syms root Sy cs 1
                (tops (Z.to_nat (syms - 1)) 2 (2 ^ root) (M.empty Z))
                n 2 (2 ^ root) C ltac:(lia) ltac:(lia)) as H.
  destruct H as (w & F & Lw).
  - apply tops_at. lia.
  - rewrite F in R. injection R as <-. unfold reckon. exact Lw.
Qed.

(** ** The two rooms of zlib *)

Lemma room_lens : room 286 9 15 = Some 852.
Proof. vm_compute. reflexivity. Qed.

Lemma room_dists : room 30 6 15 = Some 592.
Proof. vm_compute. reflexivity. Qed.

(** Every complete code of at most 286 symbols and 15 bits, with a root
    table of 9 bits, takes 852 entries at most. *)
Theorem lens_room cs n :
  length cs = 15%nat -> completes cs n 2 -> n <= 286 -> reckon 9 cs <= 852.
Proof.
  intros Len C N. apply (room_bounds 286 9 cs n); [lia| |exact C|exact N].
  rewrite Len. exact room_lens.
Qed.

(** And of at most 30 symbols, with a root table of 6 bits, 592. *)
Theorem dists_room cs n :
  length cs = 15%nat -> completes cs n 2 -> n <= 30 -> reckon 6 cs <= 592.
Proof.
  intros Len C N. apply (room_bounds 30 6 cs n); [lia| |exact C|exact N].
  rewrite Len. exact room_dists.
Qed.
