(** * [inflateEnd], proven for any allocator

    Against [inflateEnd_given_spec]: a state the allocator gave, with
    no window.  The proof knows nothing of the allocator but the
    interface of [AllocAPI.v].

    It is the proof of [spikes/initclient/EndProof.v] with the call
    that frees changed: it is through the stream's own pointer, by the
    interface's contract, and takes the count of blocks out.

    - The state check asks for the stream's function to free as one of
      which nothing is known, and the call needs the contract it has.
      The pointer is held both ways, and the weaker one is dropped
      before the call: VST would otherwise call by it.
    - The call is given the block whole: the three fields the function
      read and the rest of the state are the block that was given, by
      [state_whole] and [state_take]. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts StateWhole.
Require Import AllocAPI.
Require Import ZClient ZInitAny.

Section ANY_ALLOCATOR.
Variable A : allocator.

Definition Gend_any : funspecs :=
  [inflateStateCheck_shares_spec; inflateEnd_given_spec A].

Lemma body_end_any :
  semax_body Vprog Gend_any f_inflateEnd (inflateEnd_given_spec A).
Proof.
  start_function.
  sep_apply (free_ptr_both A ff).
  Intros.
  assert_PROP (field_compatible tstate [StructField _strm] state) as FC
    by entailer!.
  apply compatible_whole in FC.
  forward_call (strm, shs, Ews, state, fa, ff, nin, mode).
  branch; [ exfalso; first [ discriminate | congruence | contradiction ] |].
  forward. forward.
  forward.
  branch; [ exfalso; discriminate |].
  repeat apply seq_assoc1.
  forward. forward. forward.
  (* the pointer is called by the contract it has, not as one of which
     nothing is known *)
  sep_apply (func_ptr'_emp any_free ff).
  forward_call (opaque, state, sizeof tstate, k, gv).
  { (* the three fields and the rest are the block that was given *)
    rewrite (state_whole Ews state FC),
            (state_take [_strm; _mode; _window] Ews state), end_fields_are.
    cancel. }
  forward.
  forward.
  change nullval with (Vlong (Int64.repr 0)).
  cancel.
Qed.

End ANY_ALLOCATOR.
