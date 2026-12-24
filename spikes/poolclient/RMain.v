(** * The [main] of the client, proven

    Against [main_spec]: it returns what it reported, and ends with no
    block of the pool out.

    It is the proof of [spikes/initclient/MainProof.v] with these
    changes.

    - **The pool** is the program's own four variables when [main]
      starts: [mem_mgr_init].
    - **[next_in] and [avail_in] are set before [inflateInit2]** is
      called, as [zlib.h] asks.
    - **The three calls of zlib** are by the contracts with the
      interface, for the pool, with the count of blocks out.
    - **On -4** [main] calls [report] with that answer and no bytes.
      What the contract of [inflateInit2_] says then is that the pool
      may refuse.
    - **On 0** the pool gave the state, so it is not one that may
      refuse: [pool_gave].  After [inflateEnd] no block is out, and
      [main] calls [report] with 1 and the two bytes. *)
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

Lemma body_main : semax_body Vz Gr prog_clight.f_main main_spec.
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
    forward_call (v_strm, Tsh, gv, state, gv _zcalloc, gv _zcfree, nullval,
                  offset_val 7 v_in, 16208, 0 + 1).
    { (* the other fields init set, whatever they hold now, and what
         was left, are the rest of the state *)
      rewrite end_rest_is. cancel. }
    change (0 + 1 - 1) with 0.
    match goal with
    | |- context [data_at Tsh (tarray tuchar 2) ?l v_out] =>
        change l with (map Vint (map Int.repr [72; 105]))
    end.
    forward_call (Tsh, 1, [72; 105], 2, v_out, gv).
    { left. split; [ reflexivity | split; [ reflexivity | exact Fit ] ]. }
    forward.
    Exists 1.
    sep_apply (func_ptr'_emp any_alloc (gv _zcalloc)).
    sep_apply (func_ptr'_emp any_free (gv _zcfree)).
    sep_apply (func_ptr'_emp (free_funspec pool) (gv _zcfree)).
    change (Tstruct prog_clight._z_stream_s noattr) with tstream.
    rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields.
    entailer!.
Qed.
