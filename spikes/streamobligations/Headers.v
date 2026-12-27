(** * A header that names a dictionary, given in pieces

    Proven from the obligations, with no decoder in hand.

    A caller gives the six bytes of a header that names a dictionary in
    any pieces, to calls with any room and any flush value.  The call
    that has the sixth byte in hand returns [Z_NEED_DICT] with the
    identifier, having used the six bytes and no more, and nothing has
    been written.

    It needs obligation 20.  Without it a call with only part of the
    header in hand might refuse, and obligation 18 would not be reached:
    the collaborator's review of 2026-12-26 gave such a run, which is
    [refuses_part_of_header] of [WrongDecoders.v].  The review asked for
    this theorem. *)

From Stdlib Require Import ZArith List Lia.
From fvzlib.format Require Import Bytes ZlibStream.
Require Import InflateStream InflateLoop.
Import ListNotations.

(** All the bytes the calls were given. *)
Definition all_given (h : list event) : list Z :=
  flat_map (fun e => given (fst e)) h.

Lemma all_given_snoc (h : list event) (e : event) :
  all_given (h ++ [e]) = all_given h ++ given (fst e).
Proof. unfold all_given. rewrite flat_map_app. simpl. now rewrite app_nil_r. Qed.

Lemma dictionary_front (full : list Z) (id : Z) :
  names_dictionary (firstn 6 full) id ->
  exists cmf flg tail, full = cmf :: flg :: tail /\ zlib_header cmf flg true.
Proof.
  intros (cmf & flg & dictid & rest & Heq & Hh & _).
  exists cmf, flg, (dictid ++ rest ++ skipn 6 full). split; [|exact Hh].
  rewrite <- (firstn_skipn 6 full) at 1. rewrite Heq. simpl.
  now rewrite <- app_assoc.
Qed.

(** Fewer than six of the bytes that begin with such a header are part
    of a header. *)
Lemma front_is_part (full front more : list Z) (id : Z) :
  names_dictionary (firstn 6 full) id -> full = front ++ more ->
  length front < 6 -> part_of_header front.
Proof.
  intros Hd Heq Hlen.
  destruct (dictionary_front _ _ Hd) as (cmf & flg & tail & Hfull & Hh).
  destruct front as [|a [|b front']]; [left; simpl; lia | left; simpl; lia |].
  right. split; [exact Hlen|]. exists a, b, front'. split; [reflexivity|].
  rewrite Hfull in Heq. simpl in Heq. injection Heq as -> -> _. exact Hh.
Qed.

(** While fewer than six bytes have been given, every call has used all
    it was given, and none has ended the stream. *)
Lemma part_of_header_calls (t : list event) (full : list Z) (id : Z) :
  steps Zlib_wrapped t -> names_dictionary (firstn 6 full) id ->
  forall h rest more, t = h ++ rest -> full = all_given h ++ more ->
    length (all_given h) < 6 ->
    all_used h = all_given h /\
    forall e', In e' h -> ~ final (ret (snd e')).
Proof.
  intros Hs Hd. induction h as [|x h IH] using rev_ind;
    intros rest more Ht Hfull Hlen.
  - split; [reflexivity | intros e' []].
  - rewrite all_given_snoc in Hfull, Hlen. rewrite length_app in Hlen.
    rewrite <- app_assoc in Ht, Hfull. simpl in Ht.
    destruct (IH (x :: rest) (given (fst x) ++ more) Ht Hfull ltac:(lia))
      as (Hu & Hnf).
    destruct (Hs h x rest Ht) as (_ & Ha).
    destruct (Ha Hnf) as (_ & _ & H20 & _).
    destruct (proj1 (H20 eq_refl)) as (Hused & _ & _ & Hret).
    { rewrite Hu. apply (front_is_part full _ more id Hd);
        [now rewrite <- app_assoc | rewrite length_app; lia]. }
    split.
    + rewrite all_used_snoc, all_given_snoc, Hu. f_equal.
      unfold taken. rewrite Hused. apply firstn_all.
    + intros e' Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | [<- | []]]; [now apply Hnf|].
      unfold final, Z_OK, Z_BUF_ERROR, Z_STREAM_END, Z_DATA_ERROR,
        Z_MEM_ERROR, Z_NEED_DICT in *.
      lia.
Qed.

(** The call that has the sixth byte in hand names the dictionary. *)
Theorem dictionary_in_pieces (t h : list event) (e : event)
    (rest : list event) (id : Z) :
  steps Zlib_wrapped t -> t = h ++ e :: rest ->
  names_dictionary (firstn 6 (all_given (h ++ [e]))) id ->
  length (all_given h) < 6 ->
  ret (snd e) = Z_NEED_DICT /\ adler (snd e) = id /\
  length (all_used (h ++ [e])) = 6 /\ all_written (h ++ [e]) = [] /\
  asked (snd e) = false.
Proof.
  intros Hs Ht Hd Hlen.
  destruct (part_of_header_calls t _ id Hs Hd h (e :: rest) (given (fst e))
              Ht (all_given_snoc h e) Hlen) as (Hu & Hnf).
  destruct (Hs h e rest Ht) as (_ & Ha).
  destruct (Ha Hnf) as (H18 & _).
  rewrite all_given_snoc, <- Hu in Hd.
  destruct (H18 eq_refl id Hd) as (Hr & HI & HO & Hask & Had).
  repeat split; assumption.
Qed.
