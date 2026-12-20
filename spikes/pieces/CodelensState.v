Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State Largest.

(** * What the largest case reads of the state

    Besides what [loop_at] holds: how many code lengths have been read,
    how many there are to read, the table that decodes them, and the
    lengths read so far. *)
Definition lengths_at (shs : share) (state : val) (got nlen ndist : Z)
    (tbl : val) (lenbits : Z) (lens : list Z) (sht : share) (n : Z)
    (table : list (reptype (Tstruct __1195 noattr))) : mpred :=
  (field_at shs tstate [StructField _have] (Vint (Int.repr got)) state *
   field_at shs tstate [StructField _nlen] (Vint (Int.repr nlen)) state *
   field_at shs tstate [StructField _ndist] (Vint (Int.repr ndist)) state *
   field_at shs tstate [StructField _lencode] tbl state *
   field_at shs tstate [StructField _lenbits] (Vint (Int.repr lenbits)) state *
   field_at shs tstate [StructField _lens] (map Vint (map Int.repr lens)) state *
   data_at sht (tarray (Tstruct __1195 noattr) n) table tbl)%logic.

(* A number that fits in a field is stored as it is. *)
Lemma zero_ext_8 x : 0 <= x < 256 -> Int.zero_ext 8 (Int.repr x) = Int.repr x.
Proof.
  intros. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (two_p 8) with 256. lia.
Qed.
Lemma zero_ext_16 x :
  0 <= x < 65536 -> Int.zero_ext 16 (Int.repr x) = Int.repr x.
Proof.
  intros. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (two_p 16) with 65536. lia.
Qed.

(* The low bits of the buffer are a place in the table. *)
Lemma low_bits_place hold lenbits :
  0 <= hold <= Int64.max_unsigned -> 0 <= lenbits < 32 ->
  0 <= Z.land hold (Z.ones lenbits) <= Int.max_unsigned.
Proof.
  intros. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound hold (2 ^ lenbits) ltac:(lia)).
  assert (2 ^ lenbits <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
  rep_lia.
Qed.

(* Put the entry of the table in place of its name.  VST writes the
   entry with other implicit arguments than the hypothesis has, so
   [rewrite] does not find it. *)
Ltac the_entry :=
  match goal with
  | ENTRY : Znth ?idx ?table = ?e |- context [@Znth ?T ?d ?idx ?table] =>
      replace (@Znth T d idx table) with e by (symmetry; exact ENTRY)
  end.

(* Read one field of the entry.  [LOW] says that the low bits of the
   buffer are the entry's place.  The read has three conditions: the
   place is in the table, the field holds a number of its type, and the
   shift that makes the place is by fewer bits than a word has. *)
Ltac read_field LOW :=
  forward;
  [ entailer!; rewrite LOW, Int.unsigned_repr by rep_lia; lia
  | entailer!; rewrite LOW, Int.unsigned_repr by rep_lia;
    the_entry; simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia
  | solve [side]
  | ].
