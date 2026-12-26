(** * What the decoder holds between two calls

    A stored block starts with five bytes.  The first is its header:
    bit 0 says whether the block is the last, bits 1 and 2 are 0, and
    the other five bits are passed over.  Then come a length of 16 bits
    and its complement, each least significant byte first.  A caller may
    give [inflate] those five bytes in any pieces.

    [between] says what the stream and its state hold when the bytes
    [done] of the five have been read, and no call is running.  It is a
    function of the bytes read so far, and of nothing else: not of the
    buffer they were read from, and not of how they were cut. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes.
Require Import inflate_clight.

(** ** Numbers *)

(* The number that bytes spell, least significant first. *)
Fixpoint le_value (l : list Z) : Z :=
  match l with
  | [] => 0
  | b :: r => b + 256 * le_value r
  end.

Definition is_byte (b : Z) : Prop := 0 <= b < 256.

(* Of the four bytes after the header: the length, and its complement. *)
Definition len_of (l : list Z) : Z := Znth 0 l + 256 * Znth 1 l.
Definition nlen_of (l : list Z) : Z := Znth 2 l + 256 * Znth 3 l.

(* The five bytes are those of a stored block that holds something:
   the two lengths agree, and the length is not 0. *)
Definition lengths_ok (l : list Z) : Prop :=
  len_of (tl l) + nlen_of (tl l) = 65535 /\ 0 < len_of (tl l).

(** ** The state, by the bytes read *)

(* The mode: TYPE before the header, COPY after all five, and STORED
   between. *)
Definition mode_after (done : list Z) : Z :=
  if Z.eqb (Zlength done) 0 then 16191
  else if Z.eqb (Zlength done) 5 then 16195 else 16193.
(* Whether the block is the last: bit 0 of the header, once it is read. *)
Definition last_after (done : list Z) : Z :=
  if Z.eqb (Zlength done) 0 then 0 else Z.land (Znth 0 done) 1.
(* The bit buffer: the bytes of the lengths read so far.  It is empty
   before the header, just after it, and when all five are read. *)
Definition hold_after (done : list Z) : Z :=
  if Z.eqb (Zlength done) 0 then 0
  else if Z.eqb (Zlength done) 5 then 0 else le_value (tl done).
Definition bits_after (done : list Z) : Z :=
  if Z.eqb (Zlength done) 0 then 0
  else if Z.eqb (Zlength done) 5 then 0 else 8 * (Zlength done - 1).

Definition between (shs : share) (strm state zalloc zfree : val)
    (wrap total : Z) (done : list Z) : mpred :=
  (field_at shs tstream [StructField _state] state strm *
  field_at shs tstream [StructField _zalloc] zalloc strm *
  field_at shs tstream [StructField _zfree] zfree strm *
  field_at shs tstate [StructField _strm] strm state *
  field_at shs tstate [StructField _mode]
    (Vint (Int.repr (mode_after done))) state *
  field_at shs tstate [StructField _last]
    (Vint (Int.repr (last_after done))) state *
  field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state *
  field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state *
  field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state *
  field_at shs tstate [StructField _hold]
    (Vlong (Int64.repr (hold_after done))) state *
  field_at shs tstate [StructField _bits]
    (Vint (Int.repr (bits_after done))) state *
  (if Z.eqb (Zlength done) 5
   then field_at shs tstate [StructField _length]
          (Vint (Int.repr (len_of (tl done)))) state
   else field_at_ shs tstate [StructField _length] state) *
  func_ptr' any_alloc zalloc * func_ptr' any_free zfree)%logic.

(** ** Facts about the numbers *)

Lemma le_value_app l b :
  le_value (l ++ [b]) = le_value l + b * 2 ^ (8 * Zlength l).
Proof.
  induction l as [ | a l IH ]; simpl.
  - change (Zlength (@nil Z)) with 0. simpl. lia.
  - rewrite IH. rewrite Zlength_cons.
    replace (8 * Z.succ (Zlength l)) with (8 + 8 * Zlength l) by lia.
    rewrite Z.pow_add_r by (pose proof (Zlength_nonneg l); lia).
    change (2 ^ 8) with 256. lia.
Qed.

Lemma le_value_bound l :
  Forall is_byte l -> 0 <= le_value l < 2 ^ (8 * Zlength l).
Proof.
  induction 1 as [ | b l B _ IH ]; simpl.
  - change (Zlength (@nil Z)) with 0. simpl. lia.
  - rewrite Zlength_cons.
    replace (8 * Z.succ (Zlength l)) with (8 + 8 * Zlength l) by lia.
    rewrite Z.pow_add_r by (pose proof (Zlength_nonneg l); lia).
    change (2 ^ 8) with 256. unfold is_byte in B. nia.
Qed.

(* The bytes after the first, of a list that has a first. *)
Lemma tl_app_one (a : list Z) x : 1 <= Zlength a -> tl (a ++ [x]) = tl a ++ [x].
Proof.
  destruct a; [ rewrite Zlength_nil; lia | reflexivity ].
Qed.
Lemma Zlength_tl (a : list Z) : 1 <= Zlength a -> Zlength (tl a) = Zlength a - 1.
Proof.
  destruct a; [ rewrite Zlength_nil; lia | ].
  rewrite Zlength_cons. simpl. lia.
Qed.
Lemma bytes_tl l : Forall is_byte l -> Forall is_byte (tl l).
Proof. destruct 1; simpl; [ constructor | assumption ]. Qed.

(* One more byte of [new] is pulled into the buffer, after the header. *)
Lemma le_value_next done new j :
  0 <= j < Zlength new -> 1 <= Zlength done + j ->
  le_value (tl (done ++ sublist 0 (j + 1) new))
  = le_value (tl (done ++ sublist 0 j new))
    + Z.shiftl (Znth j new) (8 * (Zlength done + j - 1)).
Proof.
  intros J K.
  pose proof (Zlength_nonneg done).
  assert (Zlength (done ++ sublist 0 j new) = Zlength done + j) as L
    by (rewrite Zlength_app, Zlength_sublist by lia; lia).
  rewrite (sublist_split 0 j (j + 1)) by lia.
  rewrite (sublist_len_1 j) by lia.
  rewrite app_assoc, tl_app_one by lia.
  rewrite le_value_app, Zlength_tl, L by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  reflexivity.
Qed.

(* The header is the first byte, wherever the cut is. *)
Lemma first_new (done new : list Z) :
  Zlength done = 0 -> Znth 0 (done ++ new) = Znth 0 new.
Proof.
  intros D. apply Zlength_nil_inv in D. subst. reflexivity.
Qed.
Lemma first_done (done new : list Z) :
  0 < Zlength done -> Znth 0 (done ++ new) = Znth 0 done.
Proof. intros. apply app_Znth1. lia. Qed.

(* The mode is one of zlib's. *)
Lemma mode_in_range done : 16180 <= mode_after done <= 16211.
Proof.
  unfold mode_after.
  destruct (Zlength done =? 0); [ lia | ].
  destruct (Zlength done =? 5); lia.
Qed.

Lemma le_value_four l : Zlength l = 4 ->
  le_value l
  = Znth 0 l + 256 * Znth 1 l + 65536 * Znth 2 l + 16777216 * Znth 3 l.
Proof.
  intros L.
  destruct l as [ | a [ | b [ | c [ | d [ | e r ] ] ] ] ];
    try (rewrite ?Zlength_cons, ?Zlength_nil in L;
         pose proof (Zlength_nonneg r); lia);
    try (rewrite ?Zlength_cons, ?Zlength_nil in L; lia).
  simpl le_value.
  change (Znth 0 [a; b; c; d]) with a. change (Znth 1 [a; b; c; d]) with b.
  change (Znth 2 [a; b; c; d]) with c. change (Znth 3 [a; b; c; d]) with d.
  lia.
Qed.

Lemma bytes_app done new :
  Forall is_byte done -> Forall is_byte new -> Forall is_byte (done ++ new).
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma byte_at l j : Forall is_byte l -> 0 <= j < Zlength l ->
  0 <= Znth j l < 256.
Proof. intros F J. rewrite Forall_Znth in F. apply (F j J). Qed.

Lemma bytes_sublist l i j : Forall is_byte l -> Forall is_byte (sublist i j l).
Proof. intros. apply Forall_sublist. assumption. Qed.

(* The bytes read fit the buffer with room to spare. *)
Lemma le_value_small l : Forall is_byte l -> Zlength l <= 4 ->
  0 <= le_value l < 4294967296.
Proof.
  intros F L. pose proof (le_value_bound l F) as B.
  pose proof (Zlength_nonneg l).
  assert (2 ^ (8 * Zlength l) <= 2 ^ 32)
    by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 32) with 4294967296 in *. lia.
Qed.

(* A whole number of bytes has no bits beyond a byte. *)
Lemma land_8k k : 0 <= k -> Z.land (8 * k) 7 = 0.
Proof.
  intros. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
