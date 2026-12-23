(** * The state before it is given back, and the stream as its fields

    [end_rest_is]: what [inflateEnd] is given of the state beside the
    three fields it reads is the other 21 fields that init set, each
    holding anything, and what was left when init took its fields out.

    [stream_as_fields]: the stream, a structure of 112 bytes, is its 14
    fields and three gaps.  The numbers are those of this target, and a
    wrong one fails the proof of its lemma. *)
Require Import VST.floyd.proofauto.
Require Import Contracts.
Require Import inflate_clight.
Require Import InitContracts StateWhole.

(* The fields init set, but for the three [inflateEnd] reads. *)
Definition other_made : list ident :=
  [_last; _wrap; _reqwrap; _havedict; _flags; _dmax; _total; _head; _reqbits; _wbits; _wsize; _whave; _wnext; _hold; _bits; _length; _lencode; _distcode; _next; _sane; _back].

Lemma other_made_is :
  filter (fun i => existsb (Pos.eqb i) made_fields)
    (filter (fun i => negb (existsb (Pos.eqb i) [_strm; _mode; _window]))
       state_fields)
  = other_made.
Proof. rewrite state_fields_are. vm_compute. reflexivity. Qed.

Lemma unmade_is :
  filter (fun i => negb (existsb (Pos.eqb i) made_fields))
    (filter (fun i => negb (existsb (Pos.eqb i) [_strm; _mode; _window]))
       state_fields)
  = filter (fun i => negb (existsb (Pos.eqb i) made_fields)) state_fields.
Proof. rewrite state_fields_are. vm_compute. reflexivity. Qed.

Lemma end_rest_is sh p :
  state_rest [_strm; _mode; _window] sh p
  = ((field_at_ sh tstate [StructField _last] p *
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
    (field_at_ sh tstate [StructField _hold] p *
    (field_at_ sh tstate [StructField _bits] p *
    (field_at_ sh tstate [StructField _length] p *
    (field_at_ sh tstate [StructField _lencode] p *
    (field_at_ sh tstate [StructField _distcode] p *
    (field_at_ sh tstate [StructField _next] p *
    (field_at_ sh tstate [StructField _sane] p *
    (field_at_ sh tstate [StructField _back] p * emp))))))))))))))))))))) *
     state_rest made_fields sh p)%logic.
Proof.
  unfold state_rest.
  rewrite (fold_partition _ (fun i => existsb (Pos.eqb i) made_fields)).
  rewrite other_made_is, unmade_is.
  reflexivity.
Qed.

Section STREAM.
Variables (sh : share) (p : val).
Hypothesis FC : field_compatible tstream [] p.

Local Notation sfld f := (field_at_ sh tstream [StructField f] p).

Lemma sat_next_in : chunk sh p 0 8 = sfld _next_in. Proof. field_chunk. Qed.
Lemma sat_avail_in : chunk sh p 8 12 = sfld _avail_in. Proof. field_chunk. Qed.
Lemma sat_total_in : chunk sh p 16 24 = sfld _total_in. Proof. field_chunk. Qed.
Lemma sat_next_out : chunk sh p 24 32 = sfld _next_out. Proof. field_chunk. Qed.
Lemma sat_avail_out : chunk sh p 32 36 = sfld _avail_out. Proof. field_chunk. Qed.
Lemma sat_total_out : chunk sh p 40 48 = sfld _total_out. Proof. field_chunk. Qed.
Lemma sat_msg : chunk sh p 48 56 = sfld _msg. Proof. field_chunk. Qed.
Lemma sat_state : chunk sh p 56 64 = sfld _state. Proof. field_chunk. Qed.
Lemma sat_zalloc : chunk sh p 64 72 = sfld _zalloc. Proof. field_chunk. Qed.
Lemma sat_zfree : chunk sh p 72 80 = sfld _zfree. Proof. field_chunk. Qed.
Lemma sat_opaque : chunk sh p 80 88 = sfld _opaque. Proof. field_chunk. Qed.
Lemma sat_data_type : chunk sh p 88 92 = sfld _data_type. Proof. field_chunk. Qed.
Lemma sat_adler : chunk sh p 96 104 = sfld _adler. Proof. field_chunk. Qed.
Lemma sat_reserved : chunk sh p 104 112 = sfld _reserved. Proof. field_chunk. Qed.

Definition stream_fields : mpred :=
  (sfld _next_in *
   (sfld _avail_in *
   (sfld _total_in *
   (sfld _next_out *
   (sfld _avail_out *
   (sfld _total_out *
   (sfld _msg *
   (sfld _state *
   (sfld _zalloc *
   (sfld _zfree *
   (sfld _opaque *
   (sfld _data_type *
   (sfld _adler *
   (sfld _reserved *
   (chunk sh p 12 16 *
   (chunk sh p 36 40 *
   (chunk sh p 92 96)))))))))))))))))%logic.

Lemma stream_as_fields : data_at_ sh tstream p = stream_fields.
Proof.
  rewrite <- (memory_block_data_at_ sh tstream p FC).
  destruct (whole_chunk sh p tstream FC) as (E & F).
  rewrite E. change (sizeof tstream) with 112 in *.
  unfold stream_fields.
  rewrite <- sat_next_in,
          <- sat_avail_in,
          <- sat_total_in,
          <- sat_next_out,
          <- sat_avail_out,
          <- sat_total_out,
          <- sat_msg,
          <- sat_state,
          <- sat_zalloc,
          <- sat_zfree,
          <- sat_opaque,
          <- sat_data_type,
          <- sat_adler,
          <- sat_reserved.
  rewrite (chunk_split_p sh p 112 0 8 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 8 12 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 12 16 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 16 24 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 24 32 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 32 36 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 36 40 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 40 48 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 48 56 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 56 64 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 64 72 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 72 80 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 80 88 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 88 92 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 92 96 112) by (assumption || lia).
  rewrite (chunk_split_p sh p 112 96 104 112) by (assumption || lia).
  apply pred_ext; cancel.
Qed.
End STREAM.
