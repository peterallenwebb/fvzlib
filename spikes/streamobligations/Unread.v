(** * What a call leaves unread: obligation 24, and what follows from it

    A DRAFT.  Proofs, not trusted text.

    Obligation 24 of [InflateStream.v] says that a call which goes on,
    and has not used all it was given, has read as far as a byte that it
    must write.  Two things follow, and a caller is likely to want them
    in this plainer form.  The collaborator proved both in the review of
    2026-12-26, of a rule that the review calls the minimum rule.

    - [not_all_written]: at such a call, every stream that begins with
      what has been used has more data than has been written.
    - [buffer_error_needs_more]: when the loop of [uncompr.c] answers
      "buffer error", every stream that begins with the bytes it used
      has more data than there was room for.  So "buffer error" is
      never said of bytes that could yet be a stream that fits.

    Neither says the converse, and neither says anything where no
    stream begins with what has been used. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
From fvzlib.api Require Uncompress UncompressFacts.
Require Import InflateStream InflateLoop CaseFacts Uncompress2
  Uncompress2Calls UncompressPattern.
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

(** The loop of [uncompr.c]: "buffer error" needs more room, whatever
    comes after the bytes used. *)
Theorem buffer_error_needs_more (source : list Z) (cap : nat)
    (h : list event) (e : event) :
  all_bytes source -> meets Zlib_wrapped (h ++ [e]) ->
  pattern source cap (h ++ [e]) -> ret (snd e) <> Z_OK ->
  result_of source (h ++ [e]) (ret (snd e)) = Uncompress.Z_BUF_ERROR ->
  forall more data,
    zlib_1_4_stream
      (firstn (length (all_used (h ++ [e]))) source ++ more) data ->
    cap < length data.
Proof.
  intros Hb Hm Hp Hs B more data W.
  destruct (run_cases source cap h e Hb Hm Hp Hs) as
    [[_ R] | [[_ R] | [[_ [_ R]] | [[R [L _]] | [_ R]]]]];
    try (rewrite R in B; discriminate).
  rewrite (run_I_first _ _ _ _ Hp) in W.
  rewrite <- (run_buf_full source cap h e Hb Hm Hp R L).
  assert (Hn := run_never source cap h e Hb Hm Hp).
  refine (not_all_written _ _ _ Hn (or_intror R) _ _ _ W).
  obl Hn.
  destruct (Hp h e [] eq_refl) as (G & _ & F & _).
  rewrite F in O9. destruct (proj2 O9 R) as [U _].
  rewrite U, G, length_skipn.
  rewrite all_used_snoc in L. unfold taken in L.
  rewrite U, length_app in L. cbn in L.
  assert (Hle := run_I_length source cap h e Hb Hp).
  rewrite all_used_snoc, length_app in Hle. lia.
Qed.

(** The same of a call of [uncompress2]. *)
Theorem calls_buffer_error_needs_more (source : list Z) (cap : nat)
    (l : life) (result : Z) (dest : list Z) (dl sl : nat) :
  all_bytes source -> lives Zlib_wrapped l ->
  uncompress2_calls source cap l result dest dl sl ->
  result = Uncompress.Z_BUF_ERROR ->
  forall more data,
    zlib_1_4_stream (firstn sl source ++ more) data -> cap < length data.
Proof.
  intros Hb Hl Hc R. unfold lives in Hl. unfold uncompress2_calls in Hc.
  destruct (state_granted l).
  - destruct Hl as (_ & Hm & _).
    destruct Hc as (h & e & E & Hp & Stop & -> & -> & -> & _).
    rewrite E in *.
    exact (buffer_error_needs_more source cap h e Hb Hm Hp Stop R).
  - destruct Hc as (Hr & _). rewrite Hr in R. discriminate R.
Qed.
