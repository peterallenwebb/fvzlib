(** * Data that may not be kept back, with a dictionary: the rules, and the three runs refused

    A DRAFT, as [Delivered.v] of [spikes/streamobligations] is, whose
    two rules these are: 25, the data of the whole blocks in the bytes
    used is written, or the call filled its room; and 26, the same of
    the bytes used of a stored block that is not whole.

    Until 2026-12-28 no text had them.  [KeptBackPlain.v],
    [DKeptBack.v] and [DKeptBackRaw.v] each hold a run that keeps data
    back and meets every other rule: with no dictionary, with a
    dictionary of a zlib stream, and with a dictionary of a raw stream.
    The collaborator's review of that day proposed the rules and proved
    that rule 25 refuses all three.  The owner decided that they are to
    be obligations.  Here they are said where the two drafts for a
    dictionary say a stream stands, and the three refusals are proven.
    The refusals are the review's proofs.

    Before a dictionary is taken, and where none is, the rules are
    [delivers] of [Delivered.v].  It was corrected on the night of
    2026-12-28: it now says nothing of the bytes after a header that
    asks for a dictionary, which are its identifier and not Deflate.
    As first written it was false of zlib there.

    The function written out from Rocq is proven to meet the two
    rules: [DDelivers.v], and where no dictionary is given
    [WholeDelivers.v] of [spikes/wholecall].  They are tried against
    zlib, by [held.py]. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts.
From fvzlib.format Require Import ZlibStream ZlibDecodeFacts.
Require InflateStream Delivered.
Require KeptBackPlain DKeptBack DKeptBackRaw.
Require Import DObligations DRawObligations.
Import ListNotations.
Import InflateStream Delivered.

(** ** The rules where a stream with a dictionary stands *)

(** Both rules of one call that goes on, with [h] written before the
    data, [U0] used before the call and [W0] written before it. *)
Definition both (h U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  goes_on a ->
  delivered h (U0 ++ taken (c, a)) (W0 ++ written a) c a /\
  stored_delivered h (U0 ++ taken (c, a)) (W0 ++ written a) c a.

(** A zlib stream.  After its dictionary is taken, the bytes used are
    the Deflate data's, and the dictionary is what was written before
    it. *)
Definition delivered_at (p : phase) (d : did) : Prop :=
  match p, d with
  | Asked _ (Some h), Inflated c a => both h [] [] c a
  | Going h U W, Inflated c a => both h U W c a
  | _, _ => True
  end.

(** [ddelivers t]: of all that was done to one zlib stream.  Before
    any dictionary is taken, the calls are a run of [InflateStream.v],
    and [delivers] is said of them.  As in [dmeets], what is promised
    of a thing done is promised if it and the things done before it
    were given bytes. *)
Definition ddelivers (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     delivered_at (stands h) d) /\
  (forall h rest, t = h ++ rest -> none_taken (stands h) ->
     delivers Zlib_wrapped (calls_of h)).

(** A raw stream, after the dictionary given at its start. *)
Definition rdelivered_at (p : rphase) (d : did) : Prop :=
  match p, d with
  | RGoing h U W, Inflated c a => both h U W c a
  | _, _ => True
  end.

Definition rdelivers (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     rdelivered_at (rstands h) d) /\
  (forall h rest, t = h ++ rest -> plain (rstands h) ->
     delivers Raw (calls_of h)).

(** ** The three runs, refused

    Each run's first call has used a whole block, of six bytes of data,
    and has written none of it with room for 64. *)
Definition first_tail (H U : list Z) : list bool :=
  match decode_block_body zlib_checks 1 (skipn 3 (bits_of_bytes U)) H with
  | Ok (_, rest) => rest
  | _ => []
  end.

Ltac first_fixed h u d :=
  change (through_block (false :: number_bits 2 1 ++ skipn 3 (bits_of_bytes u))
            h (h ++ d) (first_tail h u));
  apply cut_here;
  eapply decode_block_body_ok; [exact zlib_checks_follow|vm_compute; reflexivity].

(** With no dictionary. *)
Definition plain_body : list Z := skipn 2 KeptBackPlain.flushed.
Definition six : list Z := repeat 97%Z 6.

Example plain_cut :
  through_block (bits_of_bytes plain_body) [] ([] ++ six)
    (first_tail [] plain_body).
Proof. first_fixed (@nil Z) plain_body six. Qed.

(** The run's header asks for no dictionary: so what follows it is
    Deflate, and [delivers] speaks of it. *)
Lemma plain_header : zlib_header 120 156 false.
Proof.
  apply header_ok_iff; [unfold is_byte; lia | unfold is_byte; lia|].
  split; vm_compute; reflexivity.
Qed.

Theorem the_plain_run_is_refused :
  ~ delivers Zlib_wrapped [KeptBackPlain.holds_back; KeptBackPlain.stalls].
Proof.
  intro Dl.
  destruct (Dl [] (fst KeptBackPlain.holds_back) (snd KeptBackPlain.holds_back)
              [KeptBackPlain.stalls] plain_body eq_refl
              ltac:(intros e' [<-|[]]; cbn; repeat constructor;
                    unfold is_byte; lia)
              (or_introl eq_refl)
              (ex_intro _ 120%Z (ex_intro _ 156%Z (conj plain_header eq_refl))))
    as [E _].
  destruct (E _ _ plain_cut) as [_ [L|L]]; cbn in L; lia.
Qed.

(** With a dictionary of a zlib stream. *)
Example wrapped_cut :
  through_block (bits_of_bytes DKeptBack.part1) DKeptBack.abcdef
    (DKeptBack.abcdef ++ DKeptBack.defabc)
    (first_tail DKeptBack.abcdef DKeptBack.part1).
Proof. first_fixed DKeptBack.abcdef DKeptBack.part1 DKeptBack.defabc. Qed.

Theorem the_zlib_run_is_refused rest :
  ~ ddelivers (DKeptBack.pre ++ DKeptBack.holds :: rest).
Proof.
  intros [Dl _]. specialize (Dl DKeptBack.pre DKeptBack.holds rest eq_refl).
  assert (B : forall d', In d' (DKeptBack.pre ++ [DKeptBack.holds]) ->
                         given_bytes d').
  { intros d' [<-|[<-|[<-|[]]]]; cbn; repeat constructor; unfold is_byte; lia. }
  specialize (Dl B).
  rewrite DKeptBack.pre_stands in Dl.
  destruct (Dl (or_introl eq_refl)) as [E _].
  destruct (E _ _ wrapped_cut) as [_ [L|L]]; cbn in L; lia.
Qed.

(** With a dictionary of a raw stream. *)
Example raw_cut :
  through_block (bits_of_bytes DKeptBackRaw.rpart1) DKeptBackRaw.xyz
    (DKeptBackRaw.xyz ++ DKeptBackRaw.xyzxyz)
    (first_tail DKeptBackRaw.xyz DKeptBackRaw.rpart1).
Proof. first_fixed DKeptBackRaw.xyz DKeptBackRaw.rpart1 DKeptBackRaw.xyzxyz. Qed.

Theorem the_raw_run_is_refused rest :
  ~ rdelivers (DKeptBackRaw.rpre ++ DKeptBackRaw.rholds :: rest).
Proof.
  intros [Dl _]. specialize (Dl DKeptBackRaw.rpre DKeptBackRaw.rholds rest eq_refl).
  assert (B : forall d', In d' (DKeptBackRaw.rpre ++ [DKeptBackRaw.rholds]) ->
                         given_bytes d').
  { intros d' [<-|[<-|[]]]; cbn; repeat constructor; unfold is_byte; lia. }
  specialize (Dl B).
  rewrite DKeptBackRaw.rpre_stands in Dl.
  destruct (Dl (or_introl eq_refl)) as [E _].
  destruct (E _ _ raw_cut) as [_ [L|L]]; cbn in L; lia.
Qed.

(** ** What zlib does at those calls is let by

    The function's own answer to the same first call, which is zlib's
    on test: all six bytes written.  Rule 25 holds of it for the block
    that is shown above to be whole. *)
Example zlib's_answer_writes_the_block :
  length DKeptBack.defabc <= length (written DKeptBack.a1) /\
  length DKeptBackRaw.xyzxyz <= length (written DKeptBackRaw.ra1).
Proof. split; vm_compute; lia. Qed.
