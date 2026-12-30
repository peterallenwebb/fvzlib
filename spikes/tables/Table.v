(** A model of zlib's [inflate_table]: the function that builds a
    decoding table from a list of code lengths.

    It follows inftrees.c line by line, so that it can be tested
    against zlib's function entry by entry.  Nothing is proven here of
    zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool Arith.
Import ListNotations.
Open Scope Z_scope.

Inductive codetype : Type := CODES | LENS | DISTS.

(** An entry: op, bits, val. *)
Definition entry : Type := (Z * Z * Z)%type.

Definition lbase : list Z :=
  [3; 4; 5; 6; 7; 8; 9; 10; 11; 13; 15; 17; 19; 23; 27; 31;
   35; 43; 51; 59; 67; 83; 99; 115; 131; 163; 195; 227; 258; 0; 0].
Definition lext : list Z :=
  [16; 16; 16; 16; 16; 16; 16; 16; 17; 17; 17; 17; 18; 18; 18; 18;
   19; 19; 19; 19; 20; 20; 20; 20; 21; 21; 21; 21; 16; 71; 77].
Definition dbase : list Z :=
  [1; 2; 3; 4; 5; 7; 9; 13; 17; 25; 33; 49; 65; 97; 129; 193;
   257; 385; 513; 769; 1025; 1537; 2049; 3073; 4097; 6145;
   8193; 12289; 16385; 24577; 0; 0].
Definition dext : list Z :=
  [16; 16; 16; 16; 17; 17; 18; 18; 19; 19; 20; 20; 21; 21; 22; 22;
   23; 23; 24; 24; 25; 25; 26; 26; 27; 27;
   28; 28; 29; 29; 64; 64].

Definition MAXBITS : nat := 15.
Definition ENOUGH_LENS : Z := 852.
Definition ENOUGH_DISTS : Z := 592.

(** [match], and the two tables, by the type of code. *)
Definition match_of (ty : codetype) : nat :=
  match ty with CODES => 20 | LENS => 257 | DISTS => 0 end%nat.
Definition base_of (ty : codetype) : list Z :=
  match ty with CODES => [] | LENS => lbase | DISTS => dbase end.
Definition extra_of (ty : codetype) : list Z :=
  match ty with CODES => [] | LENS => lext | DISTS => dext end.

(** The entry made for the symbol [w] with [bits] bits in this table:
    "create table entry". *)
Definition entry_for (ty : codetype) (w : nat) (bits : Z) : entry :=
  if (w + 1 <? match_of ty)%nat then (0, bits, Z.of_nat w)
  else if (match_of ty <=? w)%nat then
    (nth (w - match_of ty) (extra_of ty) 0, bits,
     nth (w - match_of ty) (base_of ty) 0)
  else (96, bits, 0).

(** count[len]: the number of codes of each length, 0 to 15. *)
Definition counts (lens : list nat) : list nat :=
  map (fun l => count_occ Nat.eq_dec lens l) (seq 0 (S MAXBITS)).

(** max: the largest length from 15 down to 1 that some code has, or 0. *)
Fixpoint max_from (count : list nat) (l : nat) : nat :=
  match l with
  | O => O
  | S l' => if (nth l count 0 =? 0)%nat then max_from count l' else l
  end.

(** min: the smallest length from [l] up that some code has and that is
    less than [max], or [max]. *)
Fixpoint min_from (count : list nat) (max l fuel : nat) : nat :=
  match fuel with
  | O => max
  | S fuel' =>
      if (max <=? l)%nat then max
      else if (nth l count 0 =? 0)%nat then min_from count max (S l) fuel'
      else l
  end.

(** left: "check for an over-subscribed or incomplete set of lengths".
    [None] when it goes below nought. *)
Fixpoint left_from (count : list nat) (l n : nat) (left : Z) : option Z :=
  match n with
  | O => Some left
  | S n' =>
      let left' := 2 * left - Z.of_nat (nth l count 0%nat) in
      if left' <? 0 then None else left_from count (S l) n' left'
  end.

(** work: the symbols sorted by length, in symbol order within a
    length. *)
Definition sorted (lens : list nat) : list nat :=
  flat_map (fun l => filter (fun s => (nth s lens 0 =? l)%nat)
                       (seq 0 (length lens)))
           (seq 1 MAXBITS).

(** A table as it is filled: a place that was never written is [None]. *)
Definition table : Type := list (option entry).

Fixpoint set_at {A : Type} (i : nat) (v : A) (l : list A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: t, O => v :: t
  | h :: t, S i' => h :: set_at i' v t
  end.

(** "replicate for those indices with low len bits equal to huff":
    [n] places from [at_], [incr] apart. *)
Fixpoint fill (n : nat) (at_ incr : Z) (here : entry) (t : table) : table :=
  match n with
  | O => t
  | S n' => fill n' (at_ + incr) incr here
              (set_at (Z.to_nat at_) (Some here) t)
  end.

(** "backwards increment the len-bit code huff". *)
Fixpoint back_increment (len : nat) (huff : Z) : Z :=
  match len with
  | O => 0
  | S j => if Z.testbit huff (Z.of_nat j) then back_increment j huff
           else Z.land huff (2 ^ Z.of_nat j - 1) + 2 ^ Z.of_nat j
  end.

(** "determine length of next table". *)
Fixpoint grow (fuel : nat) (count : list nat) (max drop curr : nat)
    (left : Z) : nat :=
  match fuel with
  | O => curr
  | S fuel' =>
      if (curr + drop <? max)%nat then
        let left' := left - Z.of_nat (nth (curr + drop) count 0%nat) in
        if left' <=? 0 then curr
        else grow fuel' count max drop (S curr) (2 * left')
      else curr
  end.

Record state : Type := {
  huff : Z; sym : nat; len : nat; next : Z; curr : nat; drop : nat;
  low : Z; used : Z; count : list nat; tbl : table }.

Inductive built : Type :=
| Built (t : table) (root : nat)
| Invalid          (* -1 *)
| Not_enough       (* +1 *)
| Stuck.           (* the model's loop ran out: not a result of zlib's *)

Definition too_much (ty : codetype) (used : Z) : bool :=
  match ty with
  | CODES => false
  | LENS => ENOUGH_LENS <? used
  | DISTS => ENOUGH_DISTS <? used
  end.

(** "process all codes and make table entries", and what follows the
    loop. *)
Fixpoint make (fuel : nat) (ty : codetype) (lens work : list nat)
    (root max : nat) (s : state) : built :=
  match fuel with
  | O => Stuck
  | S fuel' =>
      let here := entry_for ty (nth (sym s) work 0%nat)
                    (Z.of_nat (len s - drop s)) in
      let incr := 2 ^ Z.of_nat (len s - drop s) in
      let t1 := fill (2 ^ (curr s - (len s - drop s)))
                  (next s + Z.shiftr (huff s) (Z.of_nat (drop s))) incr here
                  (tbl s) in
      let huff1 := back_increment (len s) (huff s) in
      let sym1 := S (sym s) in
      let c := (nth (len s) (count s) 0 - 1)%nat in
      let count1 := set_at (len s) c (count s) in
      let go (len1 : nat) : built :=
        if (root <? len1)%nat
           && negb (Z.land huff1 (2 ^ Z.of_nat root - 1) =? low s)
        then
          let drop1 := if (drop s =? 0)%nat then root else drop s in
          let next1 := next s + 2 ^ Z.of_nat (curr s) in
          let curr1 := grow MAXBITS count1 max drop1 (len1 - drop1)
                         (2 ^ Z.of_nat (len1 - drop1)) in
          let used1 := used s + 2 ^ Z.of_nat curr1 in
          if too_much ty used1 then Not_enough
          else
            let low1 := Z.land huff1 (2 ^ Z.of_nat root - 1) in
            let t2 := set_at (Z.to_nat low1)
                        (Some (Z.of_nat curr1, Z.of_nat root, next1))
                        (t1 ++ repeat None (2 ^ curr1)) in
            make fuel' ty lens work root max
              {| huff := huff1; sym := sym1; len := len1; next := next1;
                 curr := curr1; drop := drop1; low := low1; used := used1;
                 count := count1; tbl := t2 |}
        else
          make fuel' ty lens work root max
            {| huff := huff1; sym := sym1; len := len1; next := next s;
               curr := curr s; drop := drop s; low := low s; used := used s;
               count := count1; tbl := t1 |}
      in
      if (c =? 0)%nat then
        if (len s =? max)%nat then
          (* the loop is left; "fill in remaining table entry if code is
             incomplete" *)
          Built (if huff1 =? 0 then t1
                 else set_at (Z.to_nat (next s + huff1))
                        (Some (64, Z.of_nat (len s - drop s), 0)) t1)
                root
        else go (nth (nth sym1 work 0%nat) lens 0%nat)
      else go (len s)
  end.

(** [inflate_table]: the type of code, the lengths, and the root bits
    asked for. *)
Definition inflate_table (ty : codetype) (lens : list nat) (bits : nat)
  : built :=
  let count := counts lens in
  let max := max_from count MAXBITS in
  if (max =? 0)%nat then Built [Some (64, 1, 0); Some (64, 1, 0)] 1
  else
    let root0 := Nat.min bits max in
    let min := min_from count max 1 MAXBITS in
    let root := Nat.max root0 min in
    match left_from count 1 MAXBITS 1 with
    | None => Invalid
    | Some lft =>
        if (0 <? lft) && (match ty with CODES => true | _ => false end
                           || negb (max =? 1)%nat)
        then Invalid
        else if too_much ty (2 ^ Z.of_nat root) then Not_enough
        else
          let work := sorted lens in
          make (S (length work)) ty lens work root max
            {| huff := 0; sym := 0; len := min; next := 0; curr := root;
               drop := 0; low := -1; used := 2 ^ Z.of_nat root;
               count := count; tbl := repeat None (2 ^ root) |}
    end.

(** ** Looking a code up, as inflate.c does

    The bits are in the order of the stream.  [BITS(n)] is the number
    the first [n] bits make, the first bit the lowest; where there are
    fewer than [n] the bits that are missing count as nought, as they
    do in zlib's bit buffer. *)
Fixpoint number_of (n : nat) (bits : list bool) : Z :=
  match n, bits with
  | O, _ => 0
  | S _, [] => 0
  | S n', b :: bits' => (if b then 1 else 0) + 2 * number_of n' bits'
  end.

Inductive looked : Type :=
| Found (e : entry) (taken : nat) (rest : list bool)
| More                       (* zlib pulls another byte *)
| Unwritten.                 (* an entry no one wrote, or none there *)

Definition look (t : table) (root : nat) (bits : list bool) : looked :=
  match nth (Z.to_nat (number_of root bits)) t None with
  | None => Unwritten
  | Some (op, b, val) =>
      if (length bits <? Z.to_nat b)%nat then More
      else if negb (op =? 0) && (Z.land op 240 =? 0) then
        let i := val + Z.shiftr (number_of (Z.to_nat (b + op)) bits) b in
        match nth (Z.to_nat i) t None with
        | None => Unwritten
        | Some (op2, b2, val2) =>
            if (length bits <? Z.to_nat (b + b2))%nat then More
            else Found (op2, b2, val2) (Z.to_nat (b + b2))
                   (skipn (Z.to_nat (b + b2)) bits)
        end
      else Found (op, b, val) (Z.to_nat b) (skipn (Z.to_nat b) bits)
  end.
