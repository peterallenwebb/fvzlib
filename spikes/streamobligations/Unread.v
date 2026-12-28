(** * What a call leaves unread: obligation 24, and what follows from it

    A DRAFT.  Proofs, not trusted text.

    Obligation 24 of [InflateStream.v] says that a call which goes on,
    and has not used all it was given, has read as far as a byte that it
    must write.  What follows is here in a plainer form, which a caller
    is likely to want.  The collaborator proved it in the review of
    2026-12-26, of a rule that the review calls the minimum rule.

    - [not_all_written]: at such a call, every stream that begins with
      what has been used has more data than has been written.

    From it [UncompressPattern.v] has [buffer_error_needs_more]: when
    the loop of [uncompr.c] answers "buffer error", every stream that
    begins with the bytes it used has more data than there was room
    for.  That is a clause of the second relation since 2026-12-27.

    It does not say the converse, and it says nothing where no stream
    begins with what has been used. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
Require Import InflateStream InflateLoop.
Import ListNotations.

(** The minimum rule, from obligation 24. *)
Lemma settled_is_more (k : kind) (I O : list Z) :
  next_settled k I O ->
  forall more data, whole k (I ++ more) data -> length O < length data.
Proof.
  intros S more data W. apply nth_error_Some.
  destruct S as [[b H] | H].
  - rewrite (H _ _ W). discriminate.
  - destruct (H _ _ W) as [b [_ Eq]]. rewrite Eq. discriminate.
Qed.

Theorem not_all_written (k : kind) (h : list event) (e : event) :
  never_done k h e ->
  ret (snd e) = Z_OK \/ ret (snd e) = Z_BUF_ERROR ->
  used (snd e) < length (given (fst e)) ->
  forall more data, whole k (all_used (h ++ [e]) ++ more) data ->
    length (all_written (h ++ [e])) < length data.
Proof.
  intros N R L. obl N. exact (settled_is_more _ _ _ (O24 R L)).
Qed.
