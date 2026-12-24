(** * The program the proofs are about, and two contracts for a caller
      that gives its own allocator

    - [split_prog] is the client with [inflate] replaced by
      [f_inflate_split], the function the contracts are about.  It is
      what the two transformations give for the client: computed.
    - [alloc_ptr_any] and [free_ptr_any]: a function of any allocator
      may be held as one of which nothing is known.  Proven.
    - [inflateInit2_given_spec]: a contract for [inflateInit2_] when
      the caller has put its own two functions in the stream.  **No
      proof of zlib's function is against it.**  It follows from the
      contract the function is proven against
      ([ZBoth.given_from_both], [ZBothKeep.both_from_keep]).  This
      client does not give its own functions.
    - [inflateEnd_given_spec]: the contract for [inflateEnd] with a
      state an allocator of the interface gave, and no window.  It is
      proven of zlib's function, for any allocator, in [ZEndAny.v].

    The other contracts of zlib's functions are those of
    [spikes/initclient], unchanged. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Reach.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require prog_clight.
Require ZWhole.
Require Import InitContracts.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import AllocAPI.

(** ** The program

    The client with [inflate] replaced by [f_inflate_split], the
    function the contracts are about. *)
Ltac swap_inflate l :=
  lazymatch l with
  | (?id, Gfun (Internal prog_clight.f_inflate)) :: ?rest =>
      constr:((id, Gfun (Internal f_inflate_split)) :: rest)
  | ?d :: ?rest => let r := swap_inflate rest in constr:(d :: r)
  end.

Definition split_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold prog_clight.global_definitions
                 in prog_clight.global_definitions in
        let r := swap_inflate l in exact r).

Definition split_prog : Clight.program :=
  Clightdefs.mkprogram prog_clight.composites split_definitions
    prog_clight.public_idents prog_clight._main Logic.I.

(** It is what the removal of jumps and then the split of copies give
    for the client.  Computed. *)
Example split_prog_is_both : ZWhole.both = Some split_prog.
Proof. vm_compute. reflexivity. Qed.

(** ** A function of any allocator may be held as one of which nothing
       is known.  Proven.

    The contracts of [inflate], [inflateStateCheck] and the three reset
    functions ask only that the two fields of the stream hold functions,
    by [any_alloc] and [any_free], whose contracts can never be used to
    call them.  These two results say that the functions of any
    allocator of the interface can be held so.  So those five contracts
    need no change. *)
Lemma alloc_any (A : allocator) : funspec_sub (alloc_funspec A) any_alloc.
Proof. unfold alloc_funspec, any_alloc. do_funspec_sub. Qed.

Lemma free_any (A : allocator) : funspec_sub (free_funspec A) any_free.
Proof. unfold free_funspec, any_free. do_funspec_sub. Qed.

Lemma alloc_ptr_any (A : allocator) v :
  func_ptr' (alloc_funspec A) v |-- func_ptr' any_alloc v.
Proof. apply func_ptr'_mono. apply alloc_any. Qed.

Lemma free_ptr_any (A : allocator) v :
  func_ptr' (free_funspec A) v |-- func_ptr' any_free v.
Proof. apply func_ptr'_mono. apply free_any. Qed.

Section ANY_ALLOCATOR.
Variable A : allocator.

(** ** [inflateInit2_], for a raw stream, with the caller's two
       functions in the stream

    The contract of [spikes/initclient] but for four things.

    - **The stream holds the caller's two functions on entry,** [fa]
      and [ff], and [opaque] is what the caller put there.  The present
      contract asks that the two fields be null, and zlib then puts
      [zcalloc] and [zcfree] there.  Here zlib leaves all three as they
      were.
    - **[fa] is called by the contract of the interface.**
    - **The number of blocks out goes in and comes out.**  It is [k]
      on entry.  With [Z_OK] it is [k + 1], and the caller holds the
      allocator's token of the state.  With [Z_MEM_ERROR] it is [k].
    - **With [Z_MEM_ERROR] the allocator was one that may refuse** a
      request of the state's size with [k] blocks out. *)
Definition inflateInit2_given_spec : ident * funspec :=
 DECLARE _inflateInit2_
  WITH strm : val, shs : share, gv : globals, w : Z, nin : val,
       version : val, shv : share, rest : list byte, shl : share,
       fa : val, ff : val, opaque : val, k : Z
  PRE [ tptr tstream, tint, tptr tschar, tint ]
    PROP (writable_share shs; readable_share shv; readable_share shl;
          8 <= w <= 15; is_pointer_or_null opaque)
    PARAMS (strm; Vint (Int.repr (- w)); version;
            Vint (Int.repr (sizeof tstream)))
    GLOBALS (gv)
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _state] strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _data_type] strm;
         func_ptr' (alloc_funspec A) fa; func_ptr' (free_funspec A) ff;
         mgr A gv k)
  POST [ tint ]
    EX r : Z, EX state : val,
    PROP (r = 0 \/ r = -4)
    RETURN (Vint (Int.repr r))
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at shs tstream [StructField _msg] nullval strm;
         func_ptr' (alloc_funspec A) fa; func_ptr' (free_funspec A) ff;
         if Z.eq_dec r 0
         then (field_at shs tstream [StructField _state] state strm *
               field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm *
               state_made strm w state *
               tok A gv state (sizeof tstate) *
               mgr A gv (k + 1))%logic
         else (!! refuses A k (sizeof tstate) &&
               (field_at_ shs tstream [StructField _state] strm *
                field_at_ shs tstream [StructField _total_in] strm *
                field_at_ shs tstream [StructField _total_out] strm *
                field_at_ shs tstream [StructField _data_type] strm *
                mgr A gv k))%logic).

(** ** [inflateEnd], for a state the caller's allocator gave,
       with no window

    The contract of [spikes/initclient] but for three things.

    - **The stream's function to free memory is the caller's,** [ff],
      called by the contract of the interface.  The present contract
      asks that it be [zcfree].
    - **The token of the state is the allocator's.**
    - **The number of blocks out goes in at [k] and comes out at
      [k - 1].** *)
Definition inflateEnd_given_spec : ident * funspec :=
 DECLARE _inflateEnd
  WITH strm : val, shs : share, gv : globals, state : val, fa : val,
       ff : val, opaque : val, nin : val, mode : Z, k : Z
  PRE [ tptr tstream ]
    PROP (writable_share shs; 16180 <= mode <= 16211;
          is_pointer_or_null opaque)
    PARAMS (strm)
    GLOBALS (gv)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at shs tstream [StructField _state] state strm;
         field_at Ews tstate [StructField _strm] strm state;
         field_at Ews tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at Ews tstate [StructField _window] nullval state;
         state_rest [_strm; _mode; _window] Ews state;
         tok A gv state (sizeof tstate);
         func_ptr' any_alloc fa; func_ptr' (free_funspec A) ff;
         mgr A gv k)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at shs tstream [StructField _state] nullval strm;
         func_ptr' any_alloc fa; func_ptr' (free_funspec A) ff;
         mgr A gv (k - 1)).

End ANY_ALLOCATOR.
