(** * The contract for both branches of [inflateInit2_], keeping four
      fields on -4

    This is the contract zlib's [inflateInit2_] is proven against, in
    [ZInitAny.v].

    When [inflateInit2_] answers -4 it has not touched the stream's
    [state], [total_in], [total_out] and [data_type] (inflate.c, lines
    205 to 207: it returns as soon as the allocator answers null).
    The contract of [spikes/initclient], the one of [ZClient.v] and
    the one of [ZBoth.v] all say the caller still holds the four fields
    then, and none says what they hold.  That is issue B2-1 of the
    review of the spikes' contracts.  The owner decided on 2026-12-24
    that the contract keeps them.

    This is the contract of [ZBoth.v] with that said: the four fields
    hold on -4 what they held on entry.

    [both_from_keep]: the contract of [ZBoth.v] follows from it, for a
    caller that knows nothing of the four fields.  So the three
    contracts that follow from that one follow from this one too. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts.
Require Import AllocAPI.
Require Import ZClient ZBoth.

Section TWO_ALLOCATORS.
Variable D : allocator.
Variable A : allocator.

Notation in_force := (ZBoth.in_force D A).
Notation given := (ZBoth.given A).

Definition inflateInit2_keep_spec : ident * funspec :=
 DECLARE _inflateInit2_
  WITH strm : val, shs : share, gv : globals, w : Z, nin : val,
       version : val, shv : share, rest : list byte, shl : share,
       fa : val, ff : val, opaque : val, k : Z,
       st0 : val, ti0 : val, to0 : val, dt0 : val
  PRE [ tptr tstream, tint, tptr tschar, tint ]
    PROP (writable_share shs; readable_share shv; readable_share shl;
          8 <= w <= 15; is_pointer_or_null opaque;
          fa = nullval <-> ff = nullval)
    PARAMS (strm; Vint (Int.repr (- w)); version;
            Vint (Int.repr (sizeof tstream)))
    GLOBALS (gv)
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         opaque_given shs fa opaque strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at shs tstream [StructField _state] st0 strm;
         field_at shs tstream [StructField _total_in] ti0 strm;
         field_at shs tstream [StructField _total_out] to0 strm;
         field_at shs tstream [StructField _data_type] dt0 strm;
         given fa ff;
         mgr (in_force fa) gv k)
  POST [ tint ]
    EX r : Z, EX state : val,
    PROP (r = 0 \/ r = -4)
    RETURN (Vint (Int.repr r))
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc]
           (or_default fa (gv _zcalloc)) strm;
         field_at shs tstream [StructField _zfree]
           (or_default ff (gv _zcfree)) strm;
         field_at shs tstream [StructField _opaque]
           (if eq_dec fa nullval then nullval else opaque) strm;
         field_at shs tstream [StructField _msg] nullval strm;
         func_ptr' (alloc_funspec (in_force fa)) (or_default fa (gv _zcalloc));
         func_ptr' (free_funspec (in_force fa)) (or_default ff (gv _zcfree));
         if Z.eq_dec r 0
         then (field_at shs tstream [StructField _state] state strm *
               field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm *
               state_made strm w state *
               tok (in_force fa) gv state (sizeof tstate) *
               mgr (in_force fa) gv (k + 1))%logic
         else (!! refuses (in_force fa) k (sizeof tstate) &&
               (field_at shs tstream [StructField _state] st0 strm *
                field_at shs tstream [StructField _total_in] ti0 strm *
                field_at shs tstream [StructField _total_out] to0 strm *
                field_at shs tstream [StructField _data_type] dt0 strm *
                mgr (in_force fa) gv k))%logic).

Lemma both_from_keep :
  funspec_sub (snd inflateInit2_keep_spec) (snd (inflateInit2_both_spec D A)).
Proof.
  do_funspec_sub.
  destruct w as ((((((((((((strm & shs) & gv) & w) & nin) & version) & shv)
    & rest) & shl) & fa) & ff) & opaque) & k).
  Exists (strm, shs, gv, w, nin, version, shv, rest, shl, fa, ff, opaque, k,
          Vundef, Vundef, Vundef, Vundef) emp.
  simpl. unfold field_at_.
  try change (default_val (nested_field_type tstream [StructField _state])) with Vundef.
  try change (default_val (nested_field_type tstream [StructField _total_in])) with Vundef.
  try change (default_val (nested_field_type tstream [StructField _total_out])) with Vundef.
  try change (default_val (nested_field_type tstream [StructField _data_type])) with Vundef.
  entailer!.
  intros. Intros.
  match goal with |- context [state_made _ _ ?s] =>
    match goal with |- context [Z.eq_dec ?r 0] => Exists r s end end.
  destruct (Z.eq_dec _ 0); entailer!.
Qed.

End TWO_ALLOCATORS.
