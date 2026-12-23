(** * The older contract of [inflate] is a case of the one proven here

    [spikes/storedblocks] states a contract for [inflate] on a stream of
    stored blocks, [inflate_stored_blocks_spec], and [spikes/pieces]
    proves it.  It asks for one share over the stream and the state, and
    for the mode [TYPE].

    The contract proven in this spike, [inflate_raw_stored_spec], takes
    two shares and the mode [HEAD] or [TYPE].  [old_from_new]: the older
    contract follows from it, in VST's sense: whatever may be called by
    the older contract may be called by this one, and gets what the
    older one promises.

    This is about the two contracts.  The older proof is not replaced by
    it: that proof is for a list of contracts in which
    [inflateStateCheck] has one share. *)
Require Import VST.floyd.proofauto.
Require StoredBlocks.
Require InitContracts.

Lemma old_from_new :
  funspec_sub (snd InitContracts.inflate_raw_stored_spec)
              (snd StoredBlocks.inflate_stored_blocks_spec).
Proof.
  do_funspec_sub.
  destruct w as (((((((((((((((strm & shs) & state) & zalloc) & zfree) & inp)
    & shi) & bs) & nin) & nout) & outp) & sho) & m) & tin) & tout) & total).
  Exists (strm, shs, shs, state, zalloc, zfree, inp, shi, bs, nin, nout, outp,
          sho, m, tin, tout, total, 16191) emp.
  simpl. entailer!.
  intros. entailer!.
Qed.
