(** The model of inflate_table refuses a list of lengths for literals
    and lengths, or for distances, exactly when the specification's
    record of zlib's check of a distance code refuses it
    ([zlib_checks] in spec/format/DeflateZlibFacts.v). *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Table Agrees Final One Total.
Import ListNotations.
Open Scope nat_scope.

Theorem refuses_as_zlib_checks ty lens bits :
  ty <> CODES ->
  Forall (fun l => l <= 15) lens ->
  (inflate_table ty lens bits = Invalid
   <-> check_distance_code zlib_checks lens = false).
Proof.
  intros Ty F. pose proof (model_answers ty lens bits F) as K.
  change (check_distance_code zlib_checks lens)
    with (fullb 15 lens || single_codeb lens || no_codesb lens).
  destruct (inflate_table ty lens bits) as [t r| | |].
  - split; [discriminate|]. intro H. exfalso.
    apply orb_false_iff in H. destruct H as [H Hn].
    apply orb_false_iff in H. destruct H as [Hf Hs].
    destruct K as [[Fu _]|[[S _]|[Z _]]].
    + rewrite (fullb_complete 15 lens Fu) in Hf. discriminate.
    + rewrite (single_codeb_complete lens S) in Hs. discriminate.
    + rewrite (no_codesb_complete lens Z) in Hn. discriminate.
  - split; [|reflexivity]. intros _.
    destruct K as (NF & NZ & [C|NS]); [contradiction|].
    destruct (fullb 15 lens) eqn:Ef; [exfalso; apply NF; now apply fullb_ok|].
    destruct (single_codeb lens) eqn:Es;
      [exfalso; apply NS; now apply single_codeb_ok|].
    destruct (no_codesb lens) eqn:En;
      [exfalso; apply NZ; now apply no_codesb_ok|].
    reflexivity.
  - split; [discriminate|]. destruct K as [Fu _].
    rewrite (fullb_complete 15 lens Fu). discriminate.
  - contradiction.
Qed.
