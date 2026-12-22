(** * A structure as its bytes, with some fields carved out

    The state of [inflate] is 7176 bytes.  On 2026-12-22 VST had not
    ended after 50 minutes when asked to take a variable of that type
    apart into all its fields, and each assignment to a field of the
    whole took it half a minute.  The contract for [inflate] names nine
    of the fields.  Here the state is its bytes, and only those nine are
    fields: [state_as_pieces].  The stream is treated alike, with the
    ten fields the contract names: [stream_as_pieces].

    [state_fold] and [stream_fold] go back: whatever the named fields
    hold, the pieces are the structure with nothing said of its
    contents, which is what a function gives back when it returns.

    The numbers are where the fields lie on this target.  A wrong one
    fails the proof of its lemma. *)
Require Import VST.floyd.proofauto.
Require Import Contracts.
Require Import inflate_clight.

(** The bytes of [p] from [lo] up to [hi]. *)
Definition chunk (p : val) (lo hi : Z) : mpred :=
  memory_block Tsh (hi - lo) (offset_val lo p).

Lemma chunk_split b i lo mid hi :
  0 <= lo <= mid -> mid <= hi -> Ptrofs.unsigned i + hi < Ptrofs.modulus ->
  chunk (Vptr b i) lo hi = (chunk (Vptr b i) lo mid * chunk (Vptr b i) mid hi)%logic.
Proof.
  intros L M H. unfold chunk, offset_val.
  pose proof (Ptrofs.unsigned_range i) as R.
  assert (A : forall k, 0 <= k <= hi ->
            Ptrofs.add i (Ptrofs.repr k) = Ptrofs.repr (Ptrofs.unsigned i + k)).
  { intros k K. rewrite Ptrofs.add_unsigned.
    rewrite (Ptrofs.unsigned_repr k) by (unfold Ptrofs.max_unsigned; lia).
    reflexivity. }
  rewrite (A lo) by lia. rewrite (A mid) by lia.
  replace (hi - lo) with ((mid - lo) + (hi - mid)) by lia.
  replace (Ptrofs.unsigned i + mid)
    with (Ptrofs.unsigned i + lo + (mid - lo)) by lia.
  apply memory_block_split; lia.
Qed.

Definition fits (N : Z) (p : val) : Prop :=
  match p with
  | Vptr _ i => Ptrofs.unsigned i + N < Ptrofs.modulus
  | _ => False
  end.

Lemma chunk_split_p p N lo mid hi :
  fits N p -> 0 <= lo <= mid -> mid <= hi <= N ->
  chunk p lo hi = (chunk p lo mid * chunk p mid hi)%logic.
Proof.
  intros F L M. destruct p; try contradiction. simpl in F.
  apply chunk_split; lia.
Qed.

Lemma whole_chunk p t :
  field_compatible t [] p ->
  memory_block Tsh (sizeof t) p = chunk p 0 (sizeof t) /\ fits (sizeof t) p.
Proof.
  intros (P & _ & S & _). destruct p; try contradiction. split.
  - unfold chunk. rewrite Z.sub_0_r. rewrite offset_val_zero_Vptr. reflexivity.
  - exact S.
Qed.

(** A chunk that is a field. *)
Ltac field_chunk :=
  intros; unfold chunk;
  rewrite field_at__memory_block;
  rewrite field_address_offset by auto with field_compatible;
  apply f_equal2;
  [ vm_compute; reflexivity
  | match goal with |- offset_val _ ?q = _ =>
      apply (f_equal (fun k => offset_val k q)); vm_compute; reflexivity
    end ].

Section STATE.
Variable p : val.
Hypothesis FC : field_compatible tstate [] p.

Local Notation fld f := (field_at_ Tsh tstate [StructField f] p).

Lemma st_strm : chunk p 0 8 = fld _strm. Proof. field_chunk. Qed.
Lemma st_mode : chunk p 8 12 = fld _mode. Proof. field_chunk. Qed.
Lemma st_last : chunk p 12 16 = fld _last. Proof. field_chunk. Qed.
Lemma st_wrap : chunk p 16 20 = fld _wrap. Proof. field_chunk. Qed.
Lemma st_total : chunk p 48 56 = fld _total. Proof. field_chunk. Qed.
Lemma st_wsize : chunk p 72 76 = fld _wsize. Proof. field_chunk. Qed.
Lemma st_hold : chunk p 96 104 = fld _hold. Proof. field_chunk. Qed.
Lemma st_bits : chunk p 104 108 = fld _bits. Proof. field_chunk. Qed.
Lemma st_length : chunk p 108 112 = fld _length. Proof. field_chunk. Qed.

Definition state_pieces : mpred :=
  (fld _strm * (fld _mode * (fld _last * (fld _wrap * (chunk p 20 48 *
  (fld _total * (chunk p 56 72 * (fld _wsize * (chunk p 76 96 *
  (fld _hold * (fld _bits * (fld _length * chunk p 112 7176))))))))))))%logic.

Lemma state_as_pieces : data_at_ Tsh tstate p = state_pieces.
Proof.
  rewrite <- (memory_block_data_at_ Tsh tstate p FC).
  destruct (whole_chunk p tstate FC) as (E & F).
  rewrite E. change (sizeof tstate) with 7176 in *.
  unfold state_pieces.
  rewrite <- st_strm, <- st_mode, <- st_last, <- st_wrap, <- st_total,
          <- st_wsize, <- st_hold, <- st_bits, <- st_length.
  rewrite (chunk_split_p p 7176 0 8 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 8 12 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 12 16 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 16 20 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 20 48 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 48 56 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 56 72 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 72 76 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 76 96 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 96 104 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 104 108 7176) by (assumption || lia).
  rewrite (chunk_split_p p 7176 108 112 7176) by (assumption || lia).
  reflexivity.
Qed.
End STATE.

Section STREAM.
Variable p : val.
Hypothesis FC : field_compatible tstream [] p.

Local Notation fld f := (field_at_ Tsh tstream [StructField f] p).

Lemma sm_next_in : chunk p 0 8 = fld _next_in. Proof. field_chunk. Qed.
Lemma sm_avail_in : chunk p 8 12 = fld _avail_in. Proof. field_chunk. Qed.
Lemma sm_total_in : chunk p 16 24 = fld _total_in. Proof. field_chunk. Qed.
Lemma sm_next_out : chunk p 24 32 = fld _next_out. Proof. field_chunk. Qed.
Lemma sm_avail_out : chunk p 32 36 = fld _avail_out. Proof. field_chunk. Qed.
Lemma sm_total_out : chunk p 40 48 = fld _total_out. Proof. field_chunk. Qed.
Lemma sm_state : chunk p 56 64 = fld _state. Proof. field_chunk. Qed.
Lemma sm_zalloc : chunk p 64 72 = fld _zalloc. Proof. field_chunk. Qed.
Lemma sm_zfree : chunk p 72 80 = fld _zfree. Proof. field_chunk. Qed.
Lemma sm_data_type : chunk p 88 92 = fld _data_type. Proof. field_chunk. Qed.

Definition stream_pieces : mpred :=
  (fld _next_in * (fld _avail_in * (chunk p 12 16 * (fld _total_in *
  (fld _next_out * (fld _avail_out * (chunk p 36 40 * (fld _total_out *
  (chunk p 48 56 * (fld _state * (fld _zalloc * (fld _zfree *
  (chunk p 80 88 * (fld _data_type * chunk p 92 112))))))))))))))%logic.

Lemma stream_as_pieces : data_at_ Tsh tstream p = stream_pieces.
Proof.
  rewrite <- (memory_block_data_at_ Tsh tstream p FC).
  destruct (whole_chunk p tstream FC) as (E & F).
  rewrite E. change (sizeof tstream) with 112 in *.
  unfold stream_pieces.
  rewrite <- sm_next_in, <- sm_avail_in, <- sm_total_in, <- sm_next_out,
          <- sm_avail_out, <- sm_total_out, <- sm_state, <- sm_zalloc,
          <- sm_zfree, <- sm_data_type.
  rewrite (chunk_split_p p 112 0 8 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 8 12 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 12 16 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 16 24 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 24 32 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 32 36 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 36 40 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 40 48 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 48 56 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 56 64 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 64 72 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 72 80 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 80 88 112) by (assumption || lia).
  rewrite (chunk_split_p p 112 88 92 112) by (assumption || lia).
  reflexivity.
Qed.
End STREAM.

(** ** Back to a whole structure

    Whatever the named fields hold, the pieces are the structure with
    nothing said of its contents. *)
Lemma compatible_whole t gf p :
  field_compatible t [gf] p -> field_compatible t [] p.
Proof. intros (A & B & C & D & _). repeat split; auto. Qed.

Lemma state_fold p a1 a2 a3 a4 a5 a6 a7 a8 a9 :
  field_at Tsh tstate [StructField _strm] a1 p *
  field_at Tsh tstate [StructField _mode] a2 p *
  field_at Tsh tstate [StructField _last] a3 p *
  field_at Tsh tstate [StructField _wrap] a4 p *
  chunk p 20 48 *
  field_at Tsh tstate [StructField _total] a5 p *
  chunk p 56 72 *
  field_at Tsh tstate [StructField _wsize] a6 p *
  chunk p 76 96 *
  field_at Tsh tstate [StructField _hold] a7 p *
  field_at Tsh tstate [StructField _bits] a8 p *
  field_at Tsh tstate [StructField _length] a9 p *
  chunk p 112 7176
  |-- data_at_ Tsh tstate p.
Proof.
  assert_PROP (field_compatible tstate [StructField _strm] p) as F1 by entailer!.
  apply compatible_whole in F1.
  rewrite (state_as_pieces p F1). unfold state_pieces. cancel.
Qed.

Lemma stream_fold p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 :
  field_at Tsh tstream [StructField _next_in] a1 p *
  field_at Tsh tstream [StructField _avail_in] a2 p *
  chunk p 12 16 *
  field_at Tsh tstream [StructField _total_in] a3 p *
  field_at Tsh tstream [StructField _next_out] a4 p *
  field_at Tsh tstream [StructField _avail_out] a5 p *
  chunk p 36 40 *
  field_at Tsh tstream [StructField _total_out] a6 p *
  chunk p 48 56 *
  field_at Tsh tstream [StructField _state] a7 p *
  field_at Tsh tstream [StructField _zalloc] a8 p *
  field_at Tsh tstream [StructField _zfree] a9 p *
  chunk p 80 88 *
  field_at Tsh tstream [StructField _data_type] a10 p *
  chunk p 92 112
  |-- data_at_ Tsh tstream p.
Proof.
  assert_PROP (field_compatible tstream [StructField _next_in] p) as F1 by entailer!.
  apply compatible_whole in F1.
  rewrite (stream_as_pieces p F1). unfold stream_pieces. cancel.
Qed.
