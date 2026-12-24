(** * WRONG, on purpose: the client that does not call [inflateEnd]

    [leak.c] is the client without its call of [inflateEnd].  The
    contracts are the client's, unchanged.  The proof of [main] is the
    client's, word for word, up to the call it no longer makes.

    It then has to call [report], whose contract asks for the pool with
    no block out.  The pool has one out: zlib's state.  VST's step for
    the call leaves that to be proven: from what [main] holds, the pool
    with one block out among it, the pool with none out.  The tactics
    that settle what a call leaves both fail on it.

    That two tactics fail does not show that no proof exists.
    [PoolCount.none_out_none_held] is the reason none does: whoever
    holds a block of the pool with its token does not hold the pool at
    count 0, and [main] holds zlib's state with its token.

    `make leak` builds this, in a directory of its own.  It is not
    part of `make`. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require VST.veric.slice.
Require Import InitContracts StateWhole ClientState.
Require InitClient.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts PoolStart.
Require Import ZClient ZBoth ZBothKeep ZInitAny RStatement.

Notation Vz := Base.Vprog (only parsing).

Goal semax_body Vz Gr prog_clight.f_main main_spec.
Proof.
  start_function.
  sep_apply (PoolStart.pool_start (gv prog_clight._pool)).
  assert_PROP (headptr (gv prog_clight._pool)) as Hh by entailer!.
  sep_apply (PoolStart.mem_mgr_init gv Hh).
  change (Tstruct prog_clight._z_stream_s noattr) with tstream.
  assert_PROP (field_compatible tstream [] v_strm) as FCs by entailer!.
  assert_PROP (isptr v_out) as Po by entailer!.
  rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields. Intros.
  (* zlib's version string, held twice: once as the caller's argument and
     once as the library's own *)
  destruct (VST.veric.slice.split_readable_share Ers readable_Ers)
    as (sh1 & sh2 & R1 & R2 & J12).
  gather_SEP (data_at Ers _ _ (gv prog_clight.___stringlit_1)).
  replace_SEP 0 ((cstring sh1 (Byte.repr 49 :: map Byte.repr [46; 52]) (gv ___stringlit_1)
                  * cstring sh2 zlib_version (gv ___stringlit_1))%logic).
  { go_lower. unfold cstring, zlib_version.
    assert (NZ : ~ In Byte.zero (map Byte.repr [49; 46; 52])).
    { simpl. intros [E | [E | [E | []]]];
        apply (f_equal Byte.unsigned) in E; vm_compute in E; discriminate E. }
    change (Byte.repr 49 :: map Byte.repr [46; 52])
      with (map Byte.repr [49; 46; 52]).
    rewrite <- (data_at_share_join sh1 sh2 Ers _ _ _ J12).
    apply sepcon_derives;
      (apply andp_right; [ apply prop_right; exact NZ | apply derives_refl ]). }
  Intros.
  (* the seven bytes of the stream, the three fields init reads, and the
     input *)
  do 7 forward.
  do 3 forward.
  do 2 forward.
  forward_call (v_strm, Tsh, gv, 15, v_in, gv ___stringlit_1, sh1,
                map Byte.repr [46; 52], sh2, nullval, nullval, nullval, 0,
                Vundef, Vundef, Vundef, Vundef).
  { unfold given, in_force, opaque_given. rewrite !if_true by reflexivity.
    unfold field_at_.
    change (default_val (nested_field_type tstream [StructField _state])) with Vundef.
    change (default_val (nested_field_type tstream [StructField _total_in])) with Vundef.
    change (default_val (nested_field_type tstream [StructField _total_out])) with Vundef.
    change (default_val (nested_field_type tstream [StructField _data_type])) with Vundef.
    cancel. }
  Intros vret. destruct vret as (r, state). simpl fst in *. simpl snd in *.
  unfold in_force, or_default. rewrite !if_true by reflexivity.
  forward_if.
  - (* no memory: the answer is reported, with no bytes *)
    assert (r = -4) as -> by (destruct H as [E | E]; [ contradiction | exact E ]).
    rewrite if_false by lia. Intros.
    match goal with R : refuses _ _ _ |- _ => rename R into May end.
    forward_call (Tsh, -4, @nil Z, 0, v_out, gv).
    { rewrite (data_at_zero_array_eq Tsh tuchar _ v_out) by (reflexivity || assumption).
      cancel. }
    { right. split; [ reflexivity | split; [ reflexivity | exact May ] ]. }
    forward.
    Exists (-4).
    sep_apply (func_ptr'_emp (alloc_funspec pool) (gv _zcalloc)).
    sep_apply (func_ptr'_emp (free_funspec pool) (gv _zcfree)).
    change (Tstruct prog_clight._z_stream_s noattr) with tstream.
    rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields.
    entailer!.
  - (* a state was made *)
    subst r. rewrite if_true by reflexivity. Intros.
    assert_PROP (~ may_refuse) as Fit.
    { sep_apply (PoolStart.pool_gave gv 0 state (sizeof tstate)). entailer!. }
    unfold state_made. Intros.
    do 2 forward.
    match goal with
    | |- context [data_at Tsh (tarray tuchar 7) ?l v_in] =>
        replace l with (map Vint (map Int.repr (stream_of [(1, [72; 105])])))
          by reflexivity
    end.
    (* the function to allocate is held as one of which nothing is
       known; the one to free is held that way too, and with its
       contract, for [inflateEnd] *)
    sep_apply (alloc_ptr_any pool (gv _zcalloc)).
    sep_apply (free_ptr_both pool (gv _zcfree)).
    Intros.
    forward_call (v_strm, Tsh, Ews, state, gv _zcalloc, gv _zcfree, v_in, Tsh,
                  [(1, [72; 105])], 7, 2, v_out, Tsh, 2, 0, 0, 0, 16180).
    { exact (proj1 one_block). }
    (* [inflateEnd] is not called.  One block of the pool is out, and
       [report] asks for none. *)
    match goal with
    | |- context [data_at Tsh (tarray tuchar 2) ?l v_out] =>
        change l with (map Vint (map Int.repr [72; 105]))
    end.
    forward_call (Tsh, 1, [72; 105], 2, v_out, gv).
    (* What the call leaves first: the pool with none out, from what
       [main] holds. *)
    1: match goal with
       | |- _ |-- mgr pool gv 0 * _ => idtac
       end.
    Fail solve [cancel].
    Fail solve [entailer!].
Abort.
