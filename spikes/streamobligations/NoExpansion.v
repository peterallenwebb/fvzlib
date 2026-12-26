(** * Nothing is written from nothing, without the bound

    The collaborator's, from the review of the branch of 2026-12-26, as
    it was given.

    [no_output_from_nothing] of [WrongDecoders.v] rests on the bound of
    1,032 bytes written for each byte used, which is not established.
    For calls that have used no byte at all the bound is not needed.  A
    stream of no data exists, of each kind, so by obligation 2 what has
    been written begins no data: it is nothing.  And so a call of
    [uncompress2] on bytes, on a stream that lives and was set up, that
    reports no byte used, wrote none.

    The bound is still needed for the general statement, on any
    input. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateZlib ZlibStream.
Require Import InflateStream InflateLoop Uncompress2 Uncompress2Calls
               UncompressPattern CaseFacts Cases.
Import ListNotations.

Lemma empty_output_stream k : exists src, whole k src [].
Proof.
  destruct k.
  - exists [120;156;3;0;0;0;0;1]%Z.
    apply decoded_is_whole; [bytes | vm_compute; reflexivity].
  - exists [3;0]%Z.
    apply decoded_is_whole; [bytes | vm_compute; reflexivity].
Qed.

Theorem empty_input_history k h e :
  never_done k h e ->
  all_used (h ++ [e]) = [] -> all_written (h ++ [e]) = [].
Proof.
  intros H Empty. obl H.
  destruct (empty_output_stream k) as [src Hs].
  rewrite Empty in O2.
  destruct (O2 src [] Hs) as [rest Eq].
  symmetry in Eq. now apply app_eq_nil in Eq as [H _].
Qed.

Theorem no_output_from_nothing_for_lives source room0 l result dest dest_len :
  all_bytes source ->
  state_granted l = true -> lives Zlib_wrapped l ->
  uncompress2_calls source room0 l result dest dest_len 0 -> dest_len = 0.
Proof.
  intros Hb Hg Hl Hc. unfold lives in Hl. unfold uncompress2_calls in Hc.
  rewrite Hg in Hl, Hc. destruct Hl as (_ & Hm & _).
  destruct Hc as (h & e & Eq & Hp & _ & _ & Hin & Hout & _).
  pose proof (pattern_steps _ _ _ _ Hb Hp Hm h e [] Eq) as [H _].
  rewrite Eq in Hin, Hout. symmetry in Hin. apply length_zero_iff_nil in Hin.
  rewrite (empty_input_history _ _ _ H Hin) in Hout. exact Hout.
Qed.
