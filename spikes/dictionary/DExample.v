(** * A small stream after a dictionary

    For the runs of [DObligationsRuns.v].  The dictionary is [abcdef].
    The ten bytes are what follows the header of a zlib stream made with
    it by zlib's [deflate]: one block with fixed codes that copies
    [def] and then [abc] from the dictionary, and the Adler-32 of
    [defabc].

    That the bytes are such a stream, by the draft relation
    [body_after], is had from the function: it reads them to the end,
    and [the_body_after_a_dictionary] of [DStream.v] says that what it
    reads to the end is a stream. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode Adler32 Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Require Import Whole WholeFacts.
Require Import DWhole DHistory DData DStream.
Import ListNotations.

Definition example_dict : list Z := [97; 98; 99; 100; 101; 102]%Z.
Definition example_body : list Z := [3; 162; 196; 164; 100; 0; 8; 57; 2; 86]%Z.
Definition example_data : list Z := [100; 101; 102; 97; 98; 99]%Z.

Theorem example_is_a_body : body_after example_dict example_body example_data.
Proof.
  assert (E : exists c' rm,
            dwrapped_call
              (ZBody, (seed shaped_start_f example_dict, length example_dict))
              example_body 64
            = Some (ZDone, (ZEnd, c'), 10, rm) /\ ddata c' = example_data).
  { vm_compute. eexists. eexists. split; reflexivity. }
  destruct E as [c' [rm [E Ed]]]. rewrite <- Ed.
  apply the_body_after_a_dictionary.
  - eapply w_call; [exact E|]. apply w_none.
  - unfold example_body. repeat constructor; lia.
Qed.

(** Its first six bytes are the Deflate data. *)
Theorem example_is_data :
  deflate_after zlib_1_4 example_dict (firstn 6 example_body) example_data.
Proof.
  destruct example_is_a_body as [compressed [trailer [E [A [_ [Lt _]]]]]].
  assert (Lc : length compressed = 6).
  { pose proof (f_equal (@length Z) E) as L. rewrite length_app, Lt in L.
    cbn in L. lia. }
  assert (X : compressed = firstn 6 example_body).
  { rewrite E, firstn_app, Lc, Nat.sub_diag, firstn_O, app_nil_r.
    symmetry. apply firstn_all2. lia. }
  rewrite <- X. exact A.
Qed.

(** Another stream after the same dictionary: a block with fixed codes
    that holds nothing, and the Adler-32 of no data.  It stands for no
    data.  For the run of [DObligationsRuns.v] that leaves input unread
    with nothing settled. *)
Definition empty_body : list Z := [3; 0; 0; 0; 0; 1]%Z.

Theorem empty_is_a_body : body_after example_dict empty_body [].
Proof.
  assert (E : exists c' rm,
            dwrapped_call
              (ZBody, (seed shaped_start_f example_dict, length example_dict))
              empty_body 64
            = Some (ZDone, (ZEnd, c'), 6, rm) /\ ddata c' = []).
  { vm_compute. eexists. eexists. split; reflexivity. }
  destruct E as [c' [rm [E Ed]]]. rewrite <- Ed.
  apply the_body_after_a_dictionary.
  - eapply w_call; [exact E|]. apply w_none.
  - unfold empty_body. repeat constructor; lia.
Qed.
