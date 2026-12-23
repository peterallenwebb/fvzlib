(** * The [main] of the client, proven

    It returns 1, which is [Z_STREAM_END], or -4, which is
    [Z_MEM_ERROR], when [zcalloc] gave no memory.

    - **The stream** is a variable of [main].  It is taken as its 14
      fields: [stream_as_fields].
    - **zlib's version string** is one global of the program.
      [inflateInit2_] is given it twice, as the caller's argument and
      as the library's own, each with half of what [main] owns of it.
    - **The three calls** are by the contracts: [inflateInit2_],
      [inflate] from the mode HEAD, and [inflateEnd].
    - **Before [inflateEnd]** the fields that init set and [inflate]
      changed are, whatever they hold, the rest of the state:
      [end_rest_is]. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require client_clight Whole.
Require VST.veric.slice.
Require Import InitContracts StateWhole Ptrs InitClient ClientState.

Section TOKEN.
Variable token : val -> Z -> mpred.

Lemma body_main :
  semax_body Vprog (Ginit token) client_clight.f_main main_spec.
Proof.
  start_function.
  change (Tstruct client_clight._z_stream_s noattr) with tstream.
  assert_PROP (field_compatible tstream [] v_strm) as FCs by entailer!.
  rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields. Intros.
  (* zlib's version string, held twice: once as the caller's argument and
     once as the library's own *)
  destruct (VST.veric.slice.split_readable_share Ers readable_Ers)
    as (sh1 & sh2 & R1 & R2 & J12).
  gather_SEP (data_at Ers _ _ (gv client_clight.___stringlit_1)).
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
  (* the seven bytes of the stream, and the three fields init reads *)
  do 7 forward.
  do 3 forward.
  forward_call (v_strm, Tsh, gv, 15, Vundef, gv ___stringlit_1, sh1,
                map Byte.repr [46; 52], sh2).
  Intros vret. destruct vret as (r, state). simpl fst in *. simpl snd in *.
  forward_if.
  - (* no memory *)
    assert (r = -4) as -> by (destruct H as [E | E]; [ contradiction | exact E ]).
    rewrite if_false by lia. Intros.
    forward.
    Exists (-4).
    change (Tstruct client_clight._z_stream_s noattr) with tstream.
    rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields.
    entailer!.
  - (* a state was made *)
    subst r. rewrite if_true by reflexivity. Intros.
    unfold state_made. Intros.
    do 4 forward.
    match goal with
    | |- context [data_at Tsh (tarray tuchar 7) ?l v_in] =>
        replace l with (map Vint (map Int.repr (stream_of [(1, [72; 105])])))
          by reflexivity
    end.
    forward_call (v_strm, Tsh, Ews, state, gv _zcalloc, gv _zcfree, v_in, Tsh,
                  [(1, [72; 105])], 7, 2, v_out, Tsh, 2, 0, 0, 0, 16180).
    { exact (proj1 one_block). }
    forward_call (v_strm, Tsh, gv, state, gv _zcalloc, nullval,
                  offset_val 7 v_in, 16208).
    { (* the other fields init set, whatever they hold now, and what
         was left, are the rest of the state *)
      rewrite end_rest_is. cancel. }
    forward.
    Exists 1.
    change (Tstruct client_clight._z_stream_s noattr) with tstream.
    rewrite (stream_as_fields Tsh v_strm FCs). unfold stream_fields.
    entailer!.
Qed.
End TOKEN.
