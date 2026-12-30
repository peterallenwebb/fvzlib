(** zlib's way of sorting the symbols by length gives the model's
    [sorted]: "generate offsets into symbol table for each length for
    sorting", and "sort symbols by length, by symbol order within each
    length".  The model of inflate_table takes [sorted] as given; this
    is the two loops of inftrees.c that make it. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder.
Import ListNotations.
Open Scope nat_scope.

(** offs[1] = 0; offs[len + 1] = offs[len] + count[len], for len from
    1 to 14.  The list has offs[0], which zlib never sets or reads,
    as 0. *)
Fixpoint run (count : list nat) (l n o : nat) : list nat :=
  match n with
  | O => []
  | S n' => o :: run count (S l) n' (o + nth l count 0)
  end.
Definition offsets (count : list nat) : list nat := 0 :: run count 1 15 0.

(** for (sym = 0; sym < codes; sym++)
      if (lens[sym] != 0) work[offs[lens[sym]]++] = sym; *)
Fixpoint place (sym : nat) (rest offs work : list nat) : list nat * list nat :=
  match rest with
  | [] => (offs, work)
  | l :: rest' =>
      if l =? 0 then place (S sym) rest' offs work
      else place (S sym) rest' (set_at l (S (nth l offs 0)) offs)
             (set_at (nth l offs 0) sym work)
  end.

(** [work] after the two loops, from whatever it held before. *)
Definition sort_symbols (lens work : list nat) : list nat :=
  snd (place 0 lens (offsets (counts lens)) work).

(** What zlib's C needs of the second loop: the length is within
    [offs], and each place written is below [bound]. *)
Fixpoint placed_within (bound : nat) (rest offs : list nat) : Prop :=
  match rest with
  | [] => True
  | l :: rest' =>
      if l =? 0 then placed_within bound rest' offs
      else l < 16 /\ nth l offs 0 < bound
           /\ placed_within bound rest' (set_at l (S (nth l offs 0)) offs)
  end.

Lemma firstn_plus {A : Type} a c : forall l : list A,
  firstn (a + c) l = firstn a l ++ firstn c (skipn a l).
Proof.
  induction a as [|a IH]; intro l; [reflexivity|].
  destruct l as [|x l]; cbn [Nat.add firstn skipn app].
  - now rewrite firstn_nil.
  - now rewrite IH.
Qed.

Section Loops.
Variable lens : list nat.
Hypothesis F : Forall (fun l => l <= 15) lens.

(** Where the symbols of length [l] begin in [work]: after those of
    every shorter length. *)
Definition base (l : nat) : nat :=
  length (flat_map (chunk lens) (seq 1 (l - 1))).

Lemma base_S l : 1 <= l -> base (S l) = base l + length (chunk lens l).
Proof.
  intro H. unfold base. replace (S l - 1) with (S (l - 1)) by lia.
  rewrite seq_S, flat_map_app, length_app. cbn [flat_map].
  rewrite app_nil_r. replace (1 + (l - 1)) with l by lia. reflexivity.
Qed.

Lemma base_mono a b : 1 <= a <= b -> base a <= base b.
Proof.
  intro H. unfold base. replace (b - 1) with ((a - 1) + (b - a)) by lia.
  rewrite seq_app, flat_map_app, length_app. lia.
Qed.

Lemma base_all : base 16 = length (sorted lens).
Proof. reflexivity. Qed.

Lemma run_nth : forall n l o j,
  1 <= l -> l + n <= 16 -> j < n ->
  nth j (run (counts lens) l n o) 0
  = o + length (flat_map (chunk lens) (seq l j)).
Proof.
  induction n as [|n IH]; intros l o j L H J; [lia|].
  cbn [run]. destruct j as [|j]; [cbn [nth seq flat_map length]; lia|].
  cbn [nth]. rewrite IH by lia. cbn [seq flat_map]. rewrite length_app.
  rewrite counts_nth by lia. rewrite length_chunk. lia.
Qed.

Lemma nth_offsets l :
  1 <= l <= 15 -> nth l (offsets (counts lens)) 0 = base l.
Proof.
  intro H. unfold offsets. destruct l as [|l]; [lia|]. cbn [nth].
  rewrite run_nth by lia. unfold base. replace (S l - 1) with l by lia.
  reflexivity.
Qed.

(** The symbols of length [l] among the first [n]. *)
Definition upto (n l : nat) : list nat :=
  filter (fun s => nth s lens 0 =? l) (seq 0 n).

Lemma upto_S n l :
  upto (S n) l = upto n l ++ (if nth n lens 0 =? l then [n] else []).
Proof.
  unfold upto. rewrite seq_S, filter_app. cbn [filter Nat.add].
  destruct (nth n lens 0 =? l); reflexivity.
Qed.

Lemma upto_le n l : n <= length lens -> length (upto n l) <= length (chunk lens l).
Proof.
  intro H. unfold chunk, upto.
  replace (length lens) with (n + (length lens - n)) by lia.
  rewrite seq_app, filter_app, length_app. lia.
Qed.

Lemma upto_lt n l :
  n < length lens -> nth n lens 0 = l ->
  length (upto n l) < length (chunk lens l).
Proof.
  intros H E. pose proof (upto_le (S n) l H) as K.
  rewrite upto_S, E, Nat.eqb_refl, length_app in K. cbn [length] in K. lia.
Qed.

(** What holds when the first [n] symbols are placed. *)
Definition inv (n : nat) (offs work : list nat) : Prop :=
  length offs = 16
  /\ (forall l, 1 <= l <= 15 -> nth l offs 0 = base l + length (upto n l))
  /\ (forall l j, 1 <= l <= 15 -> j < length (upto n l) ->
        nth (base l + j) work 0 = nth j (upto n l) 0).

Lemma place_inv : forall rest pre offs work,
  lens = pre ++ rest -> base 16 <= length work ->
  inv (length pre) offs work ->
  inv (length lens) (fst (place (length pre) rest offs work))
    (snd (place (length pre) rest offs work))
  /\ length (snd (place (length pre) rest offs work)) = length work.
Proof.
  induction rest as [|l rest IH]; intros pre offs work W Room I.
  - cbn [place fst snd]. rewrite W, app_nil_r. now split.
  - assert (W' : lens = (pre ++ [l]) ++ rest)
      by (rewrite W, <- app_assoc; reflexivity).
    assert (Ln : length (pre ++ [l]) = S (length pre))
      by (rewrite length_app; cbn [length]; lia).
    assert (Nl : nth (length pre) lens 0 = l) by (rewrite W; apply nth_middle).
    assert (Lt : length pre < length lens)
      by (rewrite W, length_app; cbn [length]; lia).
    assert (L15 : l <= 15).
    { rewrite Forall_forall in F. apply F. rewrite W. apply in_or_app.
      right. now left. }
    destruct I as (I1 & I2 & I3). cbn [place].
    destruct (Nat.eqb_spec l 0) as [Z0|NZ].
    + (* no code: nothing is placed *)
      rewrite <- Ln. apply (IH (pre ++ [l]) offs work W' Room).
      rewrite Ln. split; [exact I1|]. split.
      * intros k Hk. rewrite upto_S, Nl, Z0.
        replace (0 =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
        rewrite app_nil_r. now apply I2.
      * intros k j Hk. rewrite upto_S, Nl, Z0.
        replace (0 =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
        rewrite app_nil_r. now apply I3.
    + (* a code of [l] bits: placed after those of its length so far *)
      assert (Hl : 1 <= l <= 15) by lia.
      set (w := nth l offs 0).
      assert (Ew : w = base l + length (upto (length pre) l)) by (apply I2; exact Hl).
      pose proof (upto_lt (length pre) l Lt Nl) as Up.
      pose proof (base_S l (proj1 Hl)) as BS.
      pose proof (base_mono (S l) 16 ltac:(lia)) as BM.
      assert (Ww : w < length work) by lia.
      rewrite <- Ln.
      assert (I' : inv (length (pre ++ [l])) (set_at l (S w) offs)
                     (set_at w (length pre) work)).
      { rewrite Ln. split; [rewrite set_at_length; exact I1|]. split.
        - intros k Hk. rewrite nth_set_at, I1, upto_S, Nl, length_app.
          destruct (Nat.eqb_spec k l) as [->|N].
          + replace (l <? 16) with true by (symmetry; apply Nat.ltb_lt; lia).
            rewrite Nat.eqb_refl. cbn [andb length]. lia.
          + replace (l =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
            cbn [andb length]. rewrite I2 by exact Hk. lia.
        - intros k j Hk Hj. rewrite nth_set_at.
          rewrite upto_S, Nl in Hj |- *. rewrite length_app in Hj.
          destruct (Nat.eqb_spec l k) as [<-|N].
          + cbn [length] in Hj.
            destruct (Nat.eq_dec j (length (upto (length pre) l))) as [->|Nj].
            * rewrite <- Ew, Nat.eqb_refl.
              replace (w <? length work) with true
                by (symmetry; apply Nat.ltb_lt; exact Ww).
              cbn [andb]. rewrite app_nth2 by lia. rewrite Nat.sub_diag.
              reflexivity.
            * replace (base l + j =? w) with false
                by (symmetry; apply Nat.eqb_neq; lia).
              cbn [andb]. rewrite app_nth1 by lia. apply I3; [exact Hl|lia].
          + cbn [length] in Hj. rewrite app_nil_r.
            assert (Hj' : j < length (upto (length pre) k)) by lia.
            pose proof (upto_le (length pre) k ltac:(lia)) as Uk.
            pose proof (base_S k (proj1 Hk)) as BSk.
            assert (Ne : base k + j <> w).
            { destruct (Nat.lt_ge_cases k l) as [Lk|Lk].
              - pose proof (base_mono (S k) l ltac:(lia)). lia.
              - pose proof (base_mono (S l) k ltac:(lia)). lia. }
            replace (base k + j =? w) with false
              by (symmetry; apply Nat.eqb_neq; exact Ne).
            cbn [andb]. apply I3; [exact Hk|exact Hj']. }
      assert (Room' : base 16 <= length (set_at w (length pre) work))
        by (rewrite set_at_length; exact Room).
      destruct (IH (pre ++ [l]) (set_at l (S w) offs)
                  (set_at w (length pre) work) W' Room' I') as [J1 J2].
      split; [exact J1|]. rewrite J2. apply set_at_length.
Qed.

Lemma placed_inv : forall rest pre offs,
  lens = pre ++ rest -> length offs = 16 ->
  (forall l, 1 <= l <= 15 ->
     nth l offs 0 = base l + length (upto (length pre) l)) ->
  placed_within (base 16) rest offs.
Proof.
  induction rest as [|l rest IH]; intros pre offs W I1 I2; [exact I|].
  assert (W' : lens = (pre ++ [l]) ++ rest)
    by (rewrite W, <- app_assoc; reflexivity).
  assert (Ln : length (pre ++ [l]) = S (length pre))
    by (rewrite length_app; cbn [length]; lia).
  assert (Nl : nth (length pre) lens 0 = l) by (rewrite W; apply nth_middle).
  assert (Lt : length pre < length lens)
    by (rewrite W, length_app; cbn [length]; lia).
  assert (L15 : l <= 15).
  { rewrite Forall_forall in F. apply F. rewrite W. apply in_or_app.
    right. now left. }
  cbn [placed_within]. destruct (Nat.eqb_spec l 0) as [Z0|NZ].
  - apply (IH (pre ++ [l]) offs W' I1). intros k Hk.
    rewrite Ln, upto_S, Nl, Z0.
    replace (0 =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite app_nil_r. now apply I2.
  - assert (Hl : 1 <= l <= 15) by lia.
    pose proof (I2 l Hl) as Ew.
    pose proof (upto_lt (length pre) l Lt Nl) as Up.
    pose proof (base_S l (proj1 Hl)) as BS.
    pose proof (base_mono (S l) 16 ltac:(lia)) as BM.
    split; [lia|]. split; [lia|].
    apply (IH (pre ++ [l]) _ W'); [rewrite set_at_length; exact I1|].
    intros k Hk. rewrite Ln, nth_set_at, I1, upto_S, Nl, length_app.
    destruct (Nat.eqb_spec k l) as [->|N].
    + replace (l <? 16) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite Nat.eqb_refl. cbn [andb length]. lia.
    + replace (l =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
      cbn [andb length]. rewrite I2 by exact Hk. lia.
Qed.

(** **Every place the second loop writes is among the first places of
    [work],** as many as there are symbols with a code. *)
Theorem sort_writes_within :
  placed_within (length (sorted lens)) lens (offsets (counts lens)).
Proof.
  rewrite <- base_all. apply (placed_inv lens []); [reflexivity|reflexivity|].
  intros l Hl. rewrite nth_offsets by exact Hl. cbn. lia.
Qed.

(** The first places of [work], as far as the symbols of the lengths
    1 to [m], are those symbols in order. *)
Lemma gathered work : forall m,
  m <= 15 -> base 16 <= length work ->
  (forall l j, 1 <= l <= 15 -> j < length (chunk lens l) ->
     nth (base l + j) work 0 = nth j (chunk lens l) 0) ->
  firstn (base (S m)) work = flat_map (chunk lens) (seq 1 m).
Proof.
  induction m as [|m IH]; intros Hm Room G; [reflexivity|].
  rewrite base_S by lia. rewrite firstn_plus, IH by (try lia; assumption).
  rewrite seq_S, flat_map_app. cbn [flat_map Nat.add]. rewrite app_nil_r.
  f_equal.
  pose proof (base_S (S m) ltac:(lia)) as BS.
  pose proof (base_mono (S (S m)) 16 ltac:(lia)) as BM.
  apply (nth_ext _ _ 0 0).
  - rewrite length_firstn, length_skipn. lia.
  - intros j Hj. rewrite length_firstn, length_skipn in Hj.
    rewrite nth_firstn, nth_skipn.
    replace (j <? length (chunk lens (S m))) with true
      by (symmetry; apply Nat.ltb_lt; lia).
    apply G; lia.
Qed.

(** **zlib's two loops give the model's sorted symbols,** in the first
    places of [work], whatever [work] held; and [work] keeps its
    length. *)
Theorem sort_symbols_is work :
  length (sorted lens) <= length work ->
  firstn (length (sorted lens)) (sort_symbols lens work) = sorted lens
  /\ length (sort_symbols lens work) = length work.
Proof.
  intro Room. unfold sort_symbols.
  assert (I0 : inv (length (@nil nat)) (offsets (counts lens)) work).
  { cbn [length]. split; [reflexivity|]. split.
    - intros l Hl. rewrite nth_offsets by exact Hl. cbn. lia.
    - intros l j _ Hj. cbn in Hj. lia. }
  destruct (place_inv lens [] (offsets (counts lens)) work eq_refl
              ltac:(rewrite base_all; exact Room) I0) as [(_ & _ & I3) L].
  cbn [length] in I3, L |- *. split; [|exact L].
  rewrite <- base_all. rewrite (gathered _ 15 (le_n 15)); [reflexivity| |exact I3].
  rewrite L, base_all. exact Room.
Qed.

End Loops.

(** Two runs of the loops: a code of eight symbols, and a list with
    symbols that have no code.  [work] held 99 in each place. *)
Example sorted_eight :
  sort_symbols [3; 3; 3; 3; 3; 2; 4; 4] (repeat 99 8) = [5; 0; 1; 2; 3; 4; 6; 7].
Proof. reflexivity. Qed.

(** [placed_within] can fail: with offsets that begin one place on,
    the last symbol is placed past the bound. *)
Example placed_past_the_bound : ~ placed_within 2 [1; 1] [0; 1].
Proof. cbn. intros (_ & _ & _ & H & _). lia. Qed.

Example sorted_with_gaps :
  sort_symbols [0; 1; 0; 1] (repeat 99 4) = [1; 3; 99; 99].
Proof. reflexivity. Qed.
