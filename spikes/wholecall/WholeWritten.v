(** * What is written begins the data

    For obligation 2 of the draft obligations: whatever the calls of a
    zlib stream have written begins the data of every stream that
    begins with the bytes they have taken.

    It is said first of the Deflate data alone, of a state of the
    function of [Call.v]; then of the zlib stream around it, place by
    place. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream
  ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallTook CallRefuse CallAny CallSettles WholeFacts.
Import ListNotations.

(** With [T] taken, [O] begins the data of every Deflate stream that
    begins with [T], as the Milestone 2 decoder decodes it. *)
Definition begun (how : checks) (T O : list Z) : Prop :=
  forall more d u,
    inflate_as how (T ++ more) = Decoded d u -> exists rest, d = O ++ rest.

(** The same of a zlib stream. *)
Definition zbegun (how : checks) (T O : list Z) : Prop :=
  forall more d u,
    decode_zlib_as how (T ++ more) = Zlib_decoded d u ->
    exists rest, d = O ++ rest.

Section Begun.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.

  (** What a state has written begins the data: what it has read lies
      on the way to the end of any stream that begins with the bytes
      taken ([on_the_way] of [CallSettles.v]), and reading on only adds
      to the data. *)
  Theorem took_begun c T : took2 how c T -> begun how T (data_s c).
  Proof.
    destruct c as [[k held] failed]. intros [[_ [_ Tk]] Dm] more d u D.
    cbn [data_s].
    destruct (passed_far k) eqn:Far.
    - exfalso. exact (Dm eq_refl more d u D).
    - destruct (Tk eq_refl) as [R _].
      destruct (on_the_way how rd Hfollows Hun _ _ _ _ _ _ R D)
        as [rest0 R2].
      destruct (reads_extends how _ _ _ _ R2) as [tail Et].
      cbn [snd] in Et. unfold all_data in Et.
      exists (pending k ++ tail). now rewrite Et, app_assoc.
  Qed.
End Begun.

Lemma zlib_decoded_bytes how bytes d u :
  decode_zlib_as how bytes = Zlib_decoded d u ->
  forallb is_byteb bytes = true.
Proof.
  unfold decode_zlib_as. destruct (forallb is_byteb bytes); [reflexivity|].
  discriminate.
Qed.

(** A Deflate stream of no data: one block, of the fixed codes, with
    the end-of-block code alone. *)
Example a_stream_of_nothing : inflate_as zlib_checks [3; 0]%Z = Decoded [] 2.
Proof. vm_compute. reflexivity. Qed.

Local Abbreviation slow := (call_slow zlib_checks as_zlib true).

(** **Of the calls of a zlib stream.**  Where they have not refused:
    after a refusal no stream begins with what was taken
    ([refused_bytes_start_no_zlib_stream] of [CallRefuse.v]). *)
Theorem calls_begun (w : wrapped (C := shaped)) T :
  calls_take slow data_s (ZHead [], shaped_start) [] w T ->
  fst w <> ZBad ->
  zbegun zlib_checks T (data_s (snd w)).
Proof.
  intros Calls NB.
  assert (P0 : at_place data_s zlib_checks (took2 zlib_checks)
                 (ZHead [], shaped_start) [])
    by (unfold at_place; cbn [fst snd]; split; [reflexivity|];
        split; [cbn; lia | exact (took2_start zlib_checks)]).
  pose proof (calls_keep_place slow data_s zlib_checks (took2 zlib_checks)
                (took2_kept zlib_checks zlib_1_4 zlib_checks_follow
                   zlib_checks_cover zlib_unambiguous as_zlib true)
                (took2_end zlib_checks zlib_1_4 zlib_checks_follow
                   zlib_checks_cover zlib_unambiguous as_zlib true)
                _ _ _ _ Calls P0) as P.
  pose proof (calls_quiet zlib_checks as_zlib true _ _ _ _ Calls eq_refl)
    as Q.
  destruct w as [p c]. unfold at_place in P. unfold quiet in Q.
  cbn [fst snd] in *. intros more d u D.
  destruct p as [got|got|id| |got| |].
  - rewrite Q. now exists d.
  - rewrite Q. now exists d.
  - rewrite Q. now exists d.
  - destruct P as [cmf [flg [Tb [-> [_ [_ Tk]]]]]].
    cbn [app] in D.
    destruct (zlib_decoded_body _ _ _ _ _ _ D) as [u' D'].
    exact (took_begun zlib_checks zlib_1_4 zlib_checks_follow
             zlib_unambiguous c Tb Tk more d u' D').
  - destruct P as [cmf [flg [Tb [-> [_ [_ [_ En]]]]]]].
    cbn [app] in D. rewrite <- app_assoc in D.
    destruct (zlib_decoded_body _ _ _ _ _ _ D) as [u' D'].
    rewrite (En (got ++ more) (decoded_bytes _ _ _ _ D')) in D'.
    injection D' as <- _. exists []. now rewrite app_nil_r.
  - rewrite (P more (zlib_decoded_bytes _ _ _ _ D)) in D.
    injection D as <- _. exists []. now rewrite app_nil_r.
  - now contradiction NB.
Qed.
