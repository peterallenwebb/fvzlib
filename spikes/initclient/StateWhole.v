(** * The state of [inflate] is its fields and its gaps

    [state_whole]: a block of as many bytes as the state has, placed
    where a state may be, is the 37 fields of the state, each holding
    anything, and the three gaps.  That is [state_rest] with no field
    named.

    [state_take]: and so it is the fields in any list, each holding
    anything, and [state_rest] of that list.

    The numbers are where the fields lie on this target.  A wrong one
    fails the proof of its lemma. *)
Require Import VST.floyd.proofauto.
Require Import Contracts.
Require Import inflate_clight.
Require Import InitContracts.

(** The bytes of [p] from [lo] up to [hi]. *)
Definition chunk (sh : share) (p : val) (lo hi : Z) : mpred :=
  memory_block sh (hi - lo) (offset_val lo p).

Lemma chunk_split sh b i lo mid hi :
  0 <= lo <= mid -> mid <= hi -> Ptrofs.unsigned i + hi < Ptrofs.modulus ->
  chunk sh (Vptr b i) lo hi
  = (chunk sh (Vptr b i) lo mid * chunk sh (Vptr b i) mid hi)%logic.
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

Lemma chunk_split_p sh p N lo mid hi :
  fits N p -> 0 <= lo <= mid -> mid <= hi <= N ->
  chunk sh p lo hi = (chunk sh p lo mid * chunk sh p mid hi)%logic.
Proof.
  intros F L M. destruct p; try contradiction. simpl in F.
  apply chunk_split; lia.
Qed.

Lemma whole_chunk sh p t :
  field_compatible t [] p ->
  memory_block sh (sizeof t) p = chunk sh p 0 (sizeof t) /\ fits (sizeof t) p.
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
Variables (sh : share) (p : val).
Hypothesis FC : field_compatible tstate [] p.

Local Notation fld f := (field_at_ sh tstate [StructField f] p).

Lemma at_strm : chunk sh p 0 8 = fld _strm. Proof. field_chunk. Qed.
Lemma at_mode : chunk sh p 8 12 = fld _mode. Proof. field_chunk. Qed.
Lemma at_last : chunk sh p 12 16 = fld _last. Proof. field_chunk. Qed.
Lemma at_wrap : chunk sh p 16 20 = fld _wrap. Proof. field_chunk. Qed.
Lemma at_reqwrap : chunk sh p 20 24 = fld _reqwrap. Proof. field_chunk. Qed.
Lemma at_havedict : chunk sh p 24 28 = fld _havedict. Proof. field_chunk. Qed.
Lemma at_flags : chunk sh p 28 32 = fld _flags. Proof. field_chunk. Qed.
Lemma at_dmax : chunk sh p 32 36 = fld _dmax. Proof. field_chunk. Qed.
Lemma at_check : chunk sh p 40 48 = fld _check. Proof. field_chunk. Qed.
Lemma at_total : chunk sh p 48 56 = fld _total. Proof. field_chunk. Qed.
Lemma at_head : chunk sh p 56 64 = fld _head. Proof. field_chunk. Qed.
Lemma at_reqbits : chunk sh p 64 68 = fld _reqbits. Proof. field_chunk. Qed.
Lemma at_wbits : chunk sh p 68 72 = fld _wbits. Proof. field_chunk. Qed.
Lemma at_wsize : chunk sh p 72 76 = fld _wsize. Proof. field_chunk. Qed.
Lemma at_whave : chunk sh p 76 80 = fld _whave. Proof. field_chunk. Qed.
Lemma at_wnext : chunk sh p 80 84 = fld _wnext. Proof. field_chunk. Qed.
Lemma at_window : chunk sh p 88 96 = fld _window. Proof. field_chunk. Qed.
Lemma at_hold : chunk sh p 96 104 = fld _hold. Proof. field_chunk. Qed.
Lemma at_bits : chunk sh p 104 108 = fld _bits. Proof. field_chunk. Qed.
Lemma at_length : chunk sh p 108 112 = fld _length. Proof. field_chunk. Qed.
Lemma at_offset : chunk sh p 112 116 = fld _offset. Proof. field_chunk. Qed.
Lemma at_extra : chunk sh p 116 120 = fld _extra. Proof. field_chunk. Qed.
Lemma at_lencode : chunk sh p 120 128 = fld _lencode. Proof. field_chunk. Qed.
Lemma at_distcode : chunk sh p 128 136 = fld _distcode. Proof. field_chunk. Qed.
Lemma at_lenbits : chunk sh p 136 140 = fld _lenbits. Proof. field_chunk. Qed.
Lemma at_distbits : chunk sh p 140 144 = fld _distbits. Proof. field_chunk. Qed.
Lemma at_ncode : chunk sh p 144 148 = fld _ncode. Proof. field_chunk. Qed.
Lemma at_nlen : chunk sh p 148 152 = fld _nlen. Proof. field_chunk. Qed.
Lemma at_ndist : chunk sh p 152 156 = fld _ndist. Proof. field_chunk. Qed.
Lemma at_have : chunk sh p 156 160 = fld _have. Proof. field_chunk. Qed.
Lemma at_next : chunk sh p 160 168 = fld _next. Proof. field_chunk. Qed.
Lemma at_lens : chunk sh p 168 808 = fld _lens. Proof. field_chunk. Qed.
Lemma at_work : chunk sh p 808 1384 = fld _work. Proof. field_chunk. Qed.
Lemma at_codes : chunk sh p 1384 7160 = fld _codes. Proof. field_chunk. Qed.
Lemma at_sane : chunk sh p 7160 7164 = fld _sane. Proof. field_chunk. Qed.
Lemma at_back : chunk sh p 7164 7168 = fld _back. Proof. field_chunk. Qed.
Lemma at_was : chunk sh p 7168 7172 = fld _was. Proof. field_chunk. Qed.

Lemma state_whole : memory_block sh (sizeof tstate) p = state_rest [] sh p.
Proof.
  destruct (whole_chunk sh p tstate FC) as (E & F).
  rewrite E. change (sizeof tstate) with 7176 in *.
  unfold state_rest, state_padding, state_gaps. rewrite state_fields_are.
  cbn [filter existsb negb map fold_right fst snd].
  change (memory_block sh (40 - 36) (offset_val 36 p)) with (chunk sh p 36 40).
  change (memory_block sh (88 - 84) (offset_val 84 p)) with (chunk sh p 84 88).
  change (memory_block sh (7176 - 7172) (offset_val 7172 p))
    with (chunk sh p 7172 7176).
  rewrite <- at_strm,
          <- at_mode,
          <- at_last,
          <- at_wrap,
          <- at_reqwrap,
          <- at_havedict,
          <- at_flags,
          <- at_dmax,
          <- at_check,
          <- at_total,
          <- at_head,
          <- at_reqbits,
          <- at_wbits,
          <- at_wsize,
          <- at_whave,
          <- at_wnext,
          <- at_window,
          <- at_hold,
          <- at_bits,
          <- at_length,
          <- at_offset,
          <- at_extra,
          <- at_lencode,
          <- at_distcode,
          <- at_lenbits,
          <- at_distbits,
          <- at_ncode,
          <- at_nlen,
          <- at_ndist,
          <- at_have,
          <- at_next,
          <- at_lens,
          <- at_work,
          <- at_codes,
          <- at_sane,
          <- at_back,
          <- at_was.
  rewrite (chunk_split_p sh p 7176 0 8 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 8 12 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 12 16 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 16 20 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 20 24 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 24 28 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 28 32 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 32 36 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 36 40 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 40 48 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 48 56 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 56 64 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 64 68 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 68 72 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 72 76 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 76 80 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 80 84 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 84 88 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 88 96 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 96 104 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 104 108 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 108 112 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 112 116 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 116 120 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 120 128 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 128 136 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 136 140 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 140 144 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 144 148 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 148 152 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 152 156 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 156 160 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 160 168 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 168 808 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 808 1384 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 1384 7160 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 7160 7164 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 7164 7168 7176) by (assumption || lia).
  rewrite (chunk_split_p sh p 7176 7168 7172 7176) by (assumption || lia).
  apply pred_ext; cancel.
Qed.
End STATE.

(** ** Any list of fields taken out *)

Lemma fold_partition {A} (f : A -> mpred) (b : A -> bool) (R : mpred) l :
  fold_right sepcon R (map f l)
  = (fold_right sepcon emp (map f (filter b l))
     * fold_right sepcon R (map f (filter (fun x => negb (b x)) l)))%logic.
Proof.
  induction l as [| a l IH]; simpl.
  - rewrite emp_sepcon. reflexivity.
  - destruct (b a); simpl; rewrite IH.
    + rewrite sepcon_assoc. reflexivity.
    + rewrite <- !sepcon_assoc.
      rewrite (sepcon_comm (f a)). reflexivity.
Qed.

(** The fields in [named], each holding anything. *)
Definition state_fields_ (named : list ident) (sh : share) (p : val) : mpred :=
  fold_right sepcon emp
    (map (fun i => field_at_ sh tstate [StructField i] p)
         (filter (fun i => existsb (Pos.eqb i) named) state_fields)).

Lemma state_take named sh p :
  state_rest [] sh p = (state_fields_ named sh p * state_rest named sh p)%logic.
Proof.
  unfold state_rest, state_fields_.
  rewrite <- (fold_partition _ (fun i => existsb (Pos.eqb i) named)).
  rewrite state_fields_are. reflexivity.
Qed.

(** A block that an allocator gave, of the size of a state, is a state
    of which nothing is said. *)
Lemma block_is_state sh p :
  malloc_compatible (sizeof tstate) p ->
  memory_block sh (sizeof tstate) p = state_rest [] sh p.
Proof.
  intro MC. apply state_whole.
  apply malloc_compatible_field_compatible; auto.
Qed.
(** A structure of which one field is in place is in place. *)
Lemma compatible_whole t gf p :
  field_compatible t [gf] p -> field_compatible t [] p.
Proof. intros (A & B & C & D & _). repeat split; auto. Qed.

(** Where the tables of codes are, as the pointer moved on. *)
Lemma codes_of_offset state :
  field_compatible tstate [] state -> codes_of state = offset_val 1384 state.
Proof.
  intro FC. unfold codes_of.
  rewrite field_address_offset by auto with field_compatible.
  reflexivity.
Qed.
(** The fields that [inflateInit2_] sets, written out. *)
Lemma made_fields_are sh p :
  state_fields_ made_fields sh p
  = (field_at_ sh tstate [StructField _strm] p *
   (field_at_ sh tstate [StructField _mode] p *
   (field_at_ sh tstate [StructField _last] p *
   (field_at_ sh tstate [StructField _wrap] p *
   (field_at_ sh tstate [StructField _reqwrap] p *
   (field_at_ sh tstate [StructField _havedict] p *
   (field_at_ sh tstate [StructField _flags] p *
   (field_at_ sh tstate [StructField _dmax] p *
   (field_at_ sh tstate [StructField _total] p *
   (field_at_ sh tstate [StructField _head] p *
   (field_at_ sh tstate [StructField _reqbits] p *
   (field_at_ sh tstate [StructField _wbits] p *
   (field_at_ sh tstate [StructField _wsize] p *
   (field_at_ sh tstate [StructField _whave] p *
   (field_at_ sh tstate [StructField _wnext] p *
   (field_at_ sh tstate [StructField _window] p *
   (field_at_ sh tstate [StructField _hold] p *
   (field_at_ sh tstate [StructField _bits] p *
   (field_at_ sh tstate [StructField _length] p *
   (field_at_ sh tstate [StructField _lencode] p *
   (field_at_ sh tstate [StructField _distcode] p *
   (field_at_ sh tstate [StructField _next] p *
   (field_at_ sh tstate [StructField _sane] p *
   (field_at_ sh tstate [StructField _back] p * emp))))))))))))))))))))))))%logic.
Proof. unfold state_fields_. rewrite state_fields_are. reflexivity. Qed.

(** And the three that [inflateEnd] reads. *)
Lemma end_fields_are sh p :
  state_fields_ [_strm; _mode; _window] sh p
  = (field_at_ sh tstate [StructField _strm] p *
     (field_at_ sh tstate [StructField _mode] p *
      (field_at_ sh tstate [StructField _window] p * emp)))%logic.
Proof. unfold state_fields_. rewrite state_fields_are. reflexivity. Qed.
