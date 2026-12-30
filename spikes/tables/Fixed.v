(** The fixed tables decode the fixed codes of the specification.

    Nothing here is of zlib's C: [lenfix] and [distfix] are the text
    of inffixed.h. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode.
Require Import Table Inffixed Agrees.
Import ListNotations.
Open Scope Z_scope.

(** ** What an entry means to inflate

    In the order of inflate.c's tests: op nought is a literal; bit 32 is
    the end of a block; bit 64 is an invalid code; and what is left is a
    base value with a number of extra bits. *)
(** ** The model of inflate_table and inffixed.h

    The model builds zlib's fixed distance table, entry for entry.  Of
    the 512 entries of the fixed literal and length table it builds 508
    as inffixed.h has them.  The four others are the entries of the
    symbols 286 and 287, which the format says never occur: inffixed.h
    has op 64 there, and inflate_table gives 71 and 77, as its table
    [lext] says.  All three are an invalid code to inflate. *)
Definition differ_at (a b : list entry) : list nat :=
  map fst (filter (fun x : nat * (entry * entry) =>
                     match snd x with
                     | ((o1, b1, v1), (o2, b2, v2)) =>
                         negb ((o1 =? o2) && (b1 =? b2) && (v1 =? v2))
                     end)
                  (combine (seq 0 (length a)) (combine a b))).

Definition written (t : table) : list entry :=
  flat_map (fun e : option entry => match e with Some x => [x] | None => [] end) t.

Theorem model_builds_distfix :
  inflate_table DISTS fixed_dist 5 = Built (map Some distfix) 5.
Proof. vm_compute. reflexivity. Qed.

Theorem model_and_lenfix :
  exists t, inflate_table LENS fixed_litlen 9 = Built t 9
    /\ length t = 512%nat /\ length (written t) = 512%nat
    /\ differ_at (written t) lenfix = [99; 227; 355; 483]%nat
    /\ map means (written t) = map means lenfix.
Proof.
  eexists. split; [vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

Fixpoint bits_eqb (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Bool.eqb x y && bits_eqb a' b'
  | _, _ => false
  end.

Lemma bits_eqb_eq a b : bits_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; cbn; try discriminate; auto.
  intro H. apply andb_prop in H. destruct H as [E H].
  apply eqb_prop in E. subst. f_equal. auto.
Qed.

Definition agreesb (ty : codetype) (codes : list (nat * option (list bool)))
    (t : table) (root : nat) (bits : list bool) : bool :=
  match read_symbol codes bits with
  | Ok (s, rest) =>
      match look t root bits with
      | Found e taken rest' =>
          meaning_eqb (means e) (means (entry_for ty s 0))
          && (taken =? length bits - length rest)%nat && bits_eqb rest' rest
      | _ => false
      end
  | Short => match look t root bits with More => true | _ => false end
  | Bad => false
  end.

Lemma agreesb_agrees ty codes t root bits :
  agreesb ty codes t root bits = true -> agrees ty codes t root bits.
Proof.
  unfold agreesb, agrees. destruct (read_symbol codes bits) as [[s rest]| |].
  - destruct (look t root bits) as [e taken rest'| |]; try discriminate.
    intro H. apply andb_prop in H. destruct H as [H R].
    apply andb_prop in H. destruct H as [E T].
    apply bits_eqb_eq in R. apply Nat.eqb_eq in T. subst.
    exists e. split; [reflexivity|]. now apply meaning_eqb_eq.
  - destruct (look t root bits); try discriminate. reflexivity.
  - discriminate.
Qed.

(** ** Every list of bits of a length *)
Fixpoint all_bits (n : nat) : list (list bool) :=
  match n with
  | O => [[]]
  | S n' => map (cons false) (all_bits n') ++ map (cons true) (all_bits n')
  end.

Lemma all_bits_all n l : length l = n -> In l (all_bits n).
Proof.
  revert l. induction n as [|n IH]; intros [|b l] H; try discriminate.
  - now left.
  - cbn. apply in_or_app. injection H as H.
    destruct b; [right|left]; apply in_map; auto.
Qed.

(** ** Bits past the longest code change nothing *)

Lemma starts_with_app c p r :
  (length c <= length p)%nat -> starts_with c (p ++ r) = starts_with c p.
Proof.
  revert p. induction c as [|x c IH]; intros [|y p] H; cbn in *; try lia; auto.
  f_equal. apply IH. lia.
Qed.

Lemma number_of_app n p r :
  (n <= length p)%nat -> number_of n (p ++ r) = number_of n p.
Proof.
  revert p. induction n as [|n IH]; intros [|y p] H; cbn in *; try lia; auto.
  rewrite IH by lia. reflexivity.
Qed.

Lemma find_same {A : Type} (f g : A -> bool) l :
  (forall x, In x l -> f x = g x) -> find f l = find g l.
Proof.
  induction l as [|a l IH]; intro H; cbn; auto.
  rewrite <- (H a (or_introl eq_refl)). destruct (f a); auto.
  apply IH. intros x I. apply H. now right.
Qed.

Lemma skipn_front {A : Type} n (p r : list A) :
  (n <= length p)%nat -> skipn n (p ++ r) = skipn n p ++ r.
Proof.
  intro H. rewrite skipn_app. replace (n - length p)%nat with 0%nat by lia.
  reflexivity.
Qed.

Section Short_codes.
  Variable ty : codetype.
  Variable codes : list (nat * option (list bool)).
  Variable t : table.
  Variable n : nat.

  (** No code is longer than [n] bits. *)
  Definition short_codes : bool :=
    forallb (fun e : nat * option (list bool) =>
               match snd e with
               | Some c => (length c <=? n)%nat
               | None => true
               end) codes.

  (** No entry of the table is a link to another table, and none takes
      more than [n] bits. *)
  Definition one_level : bool :=
    forallb (fun e : option entry =>
               match e with
               | Some (op, b, _) =>
                   negb (negb (op =? 0) && (Z.land op 240 =? 0))
                   && (0 <=? b) && (Z.to_nat b <=? n)%nat
               | None => true
               end) t.

  (** Of [n] bits the specification reads a symbol, and the lookup
      agrees. *)
  Definition reads (p : list bool) : bool :=
    match read_symbol codes p with
    | Ok _ => agreesb ty codes t n p
    | _ => false
    end.

  Hypothesis Hshort : short_codes = true.
  Hypothesis Hone : one_level = true.
  Hypothesis Hfull : forallb reads (all_bits n) = true.
  Hypothesis Hless : forallb (agreesb ty codes t n)
                       (flat_map all_bits (seq 0 n)) = true.

  Lemma read_symbol_more p r s rest :
    length p = n -> read_symbol codes p = Ok (s, rest) ->
    read_symbol codes (p ++ r) = Ok (s, rest ++ r).
  Proof.
    intros L. unfold read_symbol.
    assert (F : find (code_starts (p ++ r)) codes = find (code_starts p) codes).
    { apply find_same. intros [s0 [c|]] I; unfold code_starts; cbn; auto.
      apply starts_with_app.
      unfold short_codes in Hshort. rewrite forallb_forall in Hshort.
      specialize (Hshort _ I). cbn in Hshort. apply Nat.leb_le in Hshort. lia. }
    rewrite F. destruct (find (code_starts p) codes) as [[s0 [c|]]|] eqn:E.
    - intro H. injection H as -> <-. f_equal. f_equal.
      apply skipn_front. apply find_some in E. destruct E as [I _].
      unfold short_codes in Hshort. rewrite forallb_forall in Hshort.
      specialize (Hshort _ I). cbn in Hshort. apply Nat.leb_le in Hshort. lia.
    - discriminate.
    - destruct (existsb (begins_a_code p) codes); discriminate.
  Qed.

  Lemma look_more p r e taken rest :
    length p = n -> look t n p = Found e taken rest ->
    look t n (p ++ r) = Found e taken (rest ++ r).
  Proof.
    intros L. unfold look. rewrite number_of_app by lia.
    destruct (nth (Z.to_nat (number_of n p)) t None) as [[[op b] val]|] eqn:E;
      [|discriminate].
    assert (I : In (Some (op, b, val)) t).
    { destruct (Nat.lt_ge_cases (Z.to_nat (number_of n p)) (length t)) as [Lt|Ge].
      - pose proof (nth_In t None Lt) as N. rewrite E in N. exact N.
      - rewrite nth_overflow in E by exact Ge. discriminate. }
    unfold one_level in Hone. rewrite forallb_forall in Hone.
    specialize (Hone _ I). cbn in Hone.
    apply andb_prop in Hone. destruct Hone as [H1 Hb].
    apply andb_prop in H1. destruct H1 as [Hl H0].
    apply Nat.leb_le in Hb. apply negb_true_iff in Hl. rewrite Hl.
    rewrite length_app.
    destruct (length p <? Z.to_nat b)%nat eqn:C; [discriminate|].
    apply Nat.ltb_ge in C.
    replace (length p + length r <? Z.to_nat b)%nat with false
      by (symmetry; apply Nat.ltb_ge; lia).
    intro H. injection H as <- <- <-. f_equal. apply skipn_front. lia.
  Qed.

  (** **Whatever the bits, the lookup gives what the specification
      reads.** *)
  Theorem table_decodes bits : agrees ty codes t n bits.
  Proof.
    destruct (Nat.lt_ge_cases (length bits) n) as [Lt|Ge].
    - apply agreesb_agrees. rewrite forallb_forall in Hless. apply Hless.
      apply in_flat_map. exists (length bits). split.
      + apply in_seq. lia.
      + now apply all_bits_all.
    - rewrite <- (firstn_skipn n bits).
      set (p := firstn n bits). set (r := skipn n bits).
      assert (L : length p = n) by (unfold p; rewrite length_firstn; lia).
      rewrite forallb_forall in Hfull.
      pose proof (Hfull p (all_bits_all _ _ L)) as R. unfold reads in R.
      destruct (read_symbol codes p) as [[s rest]| |] eqn:E; try discriminate.
      apply agreesb_agrees in R. unfold agrees in R. rewrite E in R.
      destruct R as [e [Lk M]].
      unfold agrees. rewrite (read_symbol_more p r s rest L E).
      exists e. split; [|exact M].
      rewrite (look_more p r e _ rest L Lk). f_equal.
      rewrite !length_app. 
      assert (length rest <= length p)%nat.
      { unfold read_symbol in E.
        destruct (find (code_starts p) codes) as [[s0 [c|]]|]; try discriminate.
        - injection E as _ <-. rewrite length_skipn. lia.
        - destruct (existsb (begins_a_code p) codes); discriminate. }
      lia.
  Qed.
End Short_codes.

(** ** zlib's two fixed tables *)

Theorem lenfix_decodes bits :
  agrees LENS fixed_litlen_table (map Some lenfix) 9 bits.
Proof.
  apply table_decodes; vm_compute; reflexivity.
Qed.

Theorem distfix_decodes bits :
  agrees DISTS fixed_dist_table (map Some distfix) 5 bits.
Proof.
  apply table_decodes; vm_compute; reflexivity.
Qed.
