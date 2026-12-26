(** * The same decoder, fast enough to run

    The decoder of [Items.v] and [Timing.v], written out as a program,
    is slow: quadratic in the length of its input and in the length of
    its data.  Two things make it so.

    - [read_number], the Milestone 2 reader of a number, measures all the
      bits that are left each time it reads.
    - The data is a list with the newest byte at its end, so each byte is
      added by going through all the data.

    [item_f] is the same reader of an item with both changed: a reader of
    a number that looks only at the bits it needs, and the data kept
    newest first, with its count beside it.

    [call_f_same]: a call of the fast decoder gives exactly what a call
    of the decoder of [Timing.v] gives, as the fast decoder keeps it.
    So what is proven and tried of that one holds of this one.

    The head of a dynamic block is still read by the readers of
    Milestone 2, once for each such block. *)
From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing.
Import ListNotations.

(** The place, the data newest first, and how many bytes of it there
    are. *)
Definition fstate : Type := place * (list Z * Z).

(** The byte [distance] back, where the data is newest first. *)
Definition back (rout : list Z) (distance : nat) : Z :=
  match distance with
  | 0 => 0%Z
  | S d => nth d rout 0%Z
  end.

Fixpoint copy_r (rout : list Z) (distance count : nat) : list Z :=
  match count with
  | 0 => rout
  | S c => copy_r (back rout distance :: rout) distance c
  end.

Definition ended_f (s : fstate) : bool := ended (fst s, []).

(** A reader of a number that looks only at the bits it needs.
    [read_number] measures all the bits that are left. *)
Definition read_number_f (width : nat) (bits : list bool)
  : result (nat * list bool) :=
  let first := firstn width bits in
  if length first <? width then Short
  else Ok (value_of first, skipn width bits).

Definition read_table_f (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits : list bool) : result (Z * list bool) :=
  match find (fun row => row_code row =? symbol) table with
  | None => Bad
  | Some (_, width, first, last) =>
      let* (extra, bits1) := read_number_f width bits in
      let value := (first + Z.of_nat extra)%Z in
      if (value <=? last)%Z then Ok (value, bits1) else Bad
  end.

Definition item_f (how : checks) (s : fstate) (bits : list bool)
  : result (fstate * list bool) :=
  let '(p, (rout, n)) := s in
  match p with
  | Block =>
      match bits with
      | [] => Short
      | last :: bits1 =>
          let* (btype, bits2) := read_number_f 2 bits1 in
          match btype with
          | 0 => Ok ((Lengths last, (rout, n)), bits2)
          | 1 => Ok ((Symbols last fixed_litlen_table fixed_dist_table,
                      (rout, n)), bits2)
          | 2 => Ok ((Tables last, (rout, n)), bits2)
          | _ => Bad
          end
      end
  | Lengths last =>
      let aligned := skipn (length bits mod 8) bits in
      let* (len, bits1) := read_number_f 16 aligned in
      let* (nlen, bits2) := read_number_f 16 bits1 in
      if nlen =? 2 ^ 16 - 1 - len
      then Ok ((data_next last len, (rout, n)), bits2)
      else Bad
  | Data last todo =>
      match todo with
      | 0 => Bad
      | S todo' =>
          let* (b, bits1) := read_number_f 8 bits in
          Ok ((data_next last todo', (Z.of_nat b :: rout, (n + 1)%Z)), bits1)
      end
  | Tables last =>
      match item_z how (p, []) bits with
      | Ok ((p', _), bits') => Ok ((p', (rout, n)), bits')
      | Short => Short
      | Bad => Bad
      end
  | Symbols last litlen dist =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256
      then Ok ((Symbols last litlen dist, (Z.of_nat s :: rout, (n + 1)%Z)),
               bits1)
      else if s =? 256 then Ok ((after last, (rout, n)), bits1)
      else
        let* (len, bits2) := read_table_f (length_rows how) s bits1 in
        let* (d, bits3) := read_symbol dist bits2 in
        let* (distance, bits4) := read_table_f distance_table d bits3 in
        if (distance <=? n)%Z
        then Ok ((Symbols last litlen dist,
                  (copy_r rout (Z.to_nat distance) (Z.to_nat len),
                   (n + Z.of_nat (Z.to_nat len))%Z)), bits4)
        else Bad
  | End => Bad
  end.

Definition zlib_call_f (s : fstate) (held : list bool) (piece : list Z)
  : option (stop * fstate * list bool) :=
  Resume.call ended_f (item_f zlib_checks) s held (bits_of_bytes piece).

Definition start_f : fstate := (Block, ([], 0%Z)).

(** ** The fast decoder computes what the other computes *)

(** A state of [Timing.v], as the fast decoder keeps it. *)
Definition kept_fast (s : state) : fstate :=
  (fst s, (rev (snd s), Z.of_nat (length (snd s)))).

Lemma read_number_f_same width bits :
  read_number_f width bits = read_number width bits.
Proof.
  unfold read_number_f, read_number. cbv zeta. rewrite length_firstn.
  destruct (Nat.ltb_spec (length bits) width) as [L|L].
  - rewrite Nat.min_r by lia.
    destruct (Nat.ltb_spec (length bits) width) as [_|X];
      [reflexivity | exfalso; lia].
  - rewrite Nat.min_l by lia. now rewrite Nat.ltb_irrefl.
Qed.

Lemma read_table_f_same table symbol bits :
  read_table_f table symbol bits = read_table table symbol bits.
Proof.
  unfold read_table_f, read_table.
  destruct (find _ table) as [[[[c w] f] l]|]; [|reflexivity].
  now rewrite read_number_f_same.
Qed.

Lemma back_rev out distance :
  distance <= length out ->
  back (rev out) distance = nth (length out - distance) out 0%Z.
Proof.
  intro L. destruct distance as [|d]; cbn [back].
  - rewrite Nat.sub_0_r. symmetry. now apply nth_overflow.
  - now rewrite rev_nth by lia.
Qed.

Lemma copy_r_rev : forall count out distance,
  distance <= length out ->
  copy_r (rev out) distance count = rev (copy out distance count).
Proof.
  induction count as [|c IH]; intros out distance L; cbn [copy_r copy];
    [reflexivity|].
  rewrite back_rev by exact L.
  rewrite <- (IH (out ++ [nth (length out - distance) out 0%Z]) distance)
    by (rewrite length_app; cbn [length]; lia).
  now rewrite rev_unit.
Qed.

Lemma copy_length : forall count out distance,
  length (copy out distance count) = length out + count.
Proof.
  induction count as [|c IH]; intros out distance; cbn [copy]; [lia|].
  rewrite IH, length_app. cbn [length]. lia.
Qed.

(** One item. *)
Lemma item_f_same how s bits :
  item_f how (kept_fast s) bits
  = match item_z how s bits with
    | Ok (s', bits') => Ok (kept_fast s', bits')
    | Short => Short
    | Bad => Bad
    end.
Proof.
  destruct s as [p out]. unfold kept_fast. cbn [fst snd].
  assert (One : forall b : Z,
            (b :: rev out, (Z.of_nat (length out) + 1)%Z)
            = (rev (out ++ [b]), Z.of_nat (length (out ++ [b])))).
  { intro b. rewrite rev_unit, length_app. cbn [length]. f_equal. lia. }
  destruct p as [|last|last todo|last|last litlen dist|];
    cbn [item_f item_z item].
  - destruct bits as [|b bits1]; [reflexivity|].
    rewrite read_number_f_same.
    destruct (read_number 2 bits1) as [[btype bits2]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    destruct btype as [|[|[|btype]]]; reflexivity.
  - cbv zeta. rewrite read_number_f_same.
    destruct (read_number 16 _) as [[len bits1]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    rewrite read_number_f_same.
    destruct (read_number 16 bits1) as [[nlen bits2]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    destruct (nlen =? 2 ^ 16 - 1 - len); reflexivity.
  - destruct todo as [|todo']; [reflexivity|].
    rewrite read_number_f_same.
    destruct (read_number 8 bits) as [[b bits1]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    now rewrite One.
  - destruct (read_dynamic_codes_z how bits) as [[codes middle]| |];
      reflexivity.
  - destruct (read_symbol litlen bits) as [[s bits1]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    destruct (s <? 256); [now rewrite One|].
    destruct (s =? 256); [reflexivity|].
    rewrite read_table_f_same.
    destruct (read_table (length_rows how) s bits1) as [[len bits2]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (read_symbol dist bits2) as [[d bits3]| |]; cbn [bind];
      [|reflexivity|reflexivity].
    rewrite read_table_f_same.
    destruct (read_table distance_table d bits3) as [[distance bits4]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (Z.leb_spec distance (Z.of_nat (length out))) as [L|L];
      [|reflexivity].
    unfold kept_fast. cbn [fst snd].
    rewrite copy_r_rev by lia. rewrite copy_length, Nat2Z.inj_add.
    reflexivity.
  - reflexivity.
Qed.

Lemma ended_f_same s : ended_f (kept_fast s) = ended s.
Proof. destruct s as [p out]. reflexivity. Qed.

(** What a call gives, as the fast decoder keeps it. *)
Definition answer_fast (a : stop * state * list bool)
  : stop * fstate * list bool :=
  let '(h, s, rest) := a in (h, kept_fast s, rest).

Lemma go_f_same how : forall fuel s bits,
  Resume.go ended_f (item_f how) fuel (kept_fast s) bits
  = option_map answer_fast (Resume.go ended (item_z how) fuel s bits).
Proof.
  induction fuel as [|f IH]; intros s bits; cbn [Resume.go];
    rewrite ended_f_same, item_f_same;
    (destruct (ended s); [reflexivity|]);
    destruct (item_z how s bits) as [[s1 bits1]| |]; try reflexivity.
  apply IH.
Qed.

(** One call of the fast decoder gives what one call of the decoder of
    [Timing.v] gives, as the fast decoder keeps it.  So the same holds
    of any number of calls, each from the state the one before left. *)
Theorem call_f_same how s held piece :
  Resume.call ended_f (item_f how) (kept_fast s) held piece
  = option_map answer_fast (Resume.call ended (item_z how) s held piece).
Proof. unfold Resume.call. apply go_f_same. Qed.

Lemma start_f_same : start_f = kept_fast (Block, []).
Proof. reflexivity. Qed.
