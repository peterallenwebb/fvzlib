(** * [inflateEnd], proven

    Against the contract drafted for it in [InitContracts.v]: a state
    that zlib's own function made, with no window.

    - The state check asks for the stream's function to free as one of
      which nothing is known, and the call of [zcfree] needs the
      contract it has.  The pointer is held both ways, and the weaker
      one is dropped before the call: VST would otherwise call by it.
    - The call of [zcfree] is given the block whole: the three fields
      the function read and the rest of the state are the block that
      [zcalloc] gave, by [state_whole] and [state_take]. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts StateWhole Ptrs InitClient ClientState.

Section TOKEN.
Variable token : val -> Z -> mpred.

Lemma body_inflateEnd :
  semax_body Vprog (Ginit token) f_inflateEnd (inflateEnd_spec token).
Proof.
  start_function.
  make_func_ptr _zcfree. make_func_ptr _zcfree.
  gather_SEP (func_ptr' _ (gv _zcfree)).
  replace_SEP 0 (func_ptr' any_free (gv _zcfree)).
  { go_lower. apply (zcfree_ptr_any token). }
  assert_PROP (field_compatible tstate [StructField _strm] state) as FC
    by entailer!.
  apply compatible_whole in FC.
  forward_call (strm, shs, Ews, state, zalloc, gv _zcfree, nin, mode).
  branch; [ exfalso; first [ discriminate | congruence | contradiction ] |].
  forward. forward.
  forward.
  branch; [ exfalso; discriminate |].
  repeat apply seq_assoc1.
  forward. forward. forward.
  (* the pointer is called by the contract it has, not as one of which
     nothing is known *)
  gather_SEP (func_ptr' any_free (gv _zcfree)).
  replace_SEP 0 (emp : mpred).
  { go_lower. apply func_ptr'_emp. }
  forward_call (opaque, state, sizeof tstate).
  { (* the three fields and the rest are the block that was given *)
    rewrite (state_whole Ews state FC),
            (state_take [_strm; _mode; _window] Ews state), end_fields_are.
    cancel. }
  forward.
  gather_SEP (func_ptr' _ (gv _zcfree)).
  replace_SEP 0 (emp : mpred).
  { go_lower. apply func_ptr'_emp. }
  forward.
  change nullval with (Vlong (Int64.repr 0)).
  cancel.
Qed.
End TOKEN.
