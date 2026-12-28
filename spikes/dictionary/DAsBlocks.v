(** * What is proven of a stream carries to a stream with a dictionary

    [DStored.v]: a stored block of the dictionary brings the decoder to
    the place where a dictionary puts it, and the function's own
    account of the bytes it has taken ([took2]) holds there.  So what
    steps 4 and 6 prove from that account holds of the function for the
    data started with a dictionary: of the stream with no dictionary
    that begins with that block.

    This file says each in the words of the draft relation
    [deflate_after]: a Deflate stream with the dictionary before it. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete DeflateCodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  CallEnds ZCall ZCallOne CallTook CallRefuse TotalCalls.
Require Import Whole WholeFacts WholeWritten WholeEnd WholeRaw.
Require WholeMeets.
Require Import DWhole DHistory DData.
Require InflateStream CaseFacts.
Require Import DStored.
Require WholeExact.
Require CallSettles.
Import ListNotations.

(** ** The block, by the trusted text *)

Lemma number_bits_16 n :
  number_bits 16 n = number_bits 8 (n mod 256) ++ number_bits 8 (n / 256).
Proof.
  unfold number_bits.
  change (seq 0 16) with (seq 0 8 ++ map (fun i => i + 8) (seq 0 8)).
  rewrite map_app, map_map. f_equal.
  - apply map_ext_in. intros i Hi. apply in_seq in Hi.
    change 256 with (2 ^ 8). symmetry. apply Nat.mod_pow2_bits_low. lia.
  - apply map_ext. intro i. change 256 with (2 ^ 8). symmetry.
    apply Nat.div_pow2_bits.
Qed.

Lemma two_bytes_bits (a b : nat) :
  bits_of_bytes [Z.of_nat a; Z.of_nat b] = number_bits 8 a ++ number_bits 8 b.
Proof.
  unfold bits_of_bytes. cbn [flat_map]. unfold bits_of_byte.
  now rewrite !Nat2Z.id, app_nil_r.
Qed.

Lemma stored_bits d tail :
  length d < 256 * 256 ->
  bits_of_bytes (stored d) ++ tail
  = false :: number_bits 2 0
    ++ (repeat false 5 ++ number_bits 16 (length d)
        ++ number_bits 16 (2 ^ 16 - 1 - length d)
        ++ bits_of_bytes d ++ tail).
Proof.
  intro Len. remember (length d) as n eqn:Hn.
  assert (M : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
  assert (Q : n / 256 < 256) by (apply Nat.Div0.div_lt_upper_bound; exact Len).
  pose proof (Nat.div_mod_eq n 256) as DM.
  assert (E : stored d
              = [0%Z] ++ [Z.of_nat (n mod 256); Z.of_nat (n / 256)]
                ++ [Z.of_nat (255 - n mod 256); Z.of_nat (255 - n / 256)]
                ++ d)
    by (unfold stored; rewrite <- Hn; reflexivity).
  rewrite E, !bits_of_bytes_app, !two_bytes_bits, <- !app_assoc.
  rewrite (number_bits_16 n), (number_bits_16 (2 ^ 16 - 1 - n)).
  change (2 ^ 16) with (256 * 256).
  replace ((256 * 256 - 1 - n) mod 256) with (255 - n mod 256)
    by (apply Nat.mod_unique with (q := 255 - n / 256); lia).
  replace ((256 * 256 - 1 - n) / 256) with (255 - n / 256)
    by (apply Nat.div_unique with (r := 255 - n mod 256); lia).
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma stored_bytes d :
  all_bytes d -> length d < 256 * 256 -> all_bytes (stored d).
Proof.
  intros AB Len. unfold stored. cbv zeta.
  pose proof (Nat.mod_upper_bound (length d) 256 ltac:(lia)) as M.
  assert (Q : length d / 256 < 256)
    by (apply Nat.Div0.div_lt_upper_bound; exact Len).
  repeat (apply Forall_cons; [unfold is_byte; lia|]). exact AB.
Qed.

(** A series of blocks that follows a stored block of [d], with [d]
    after the data before it, is a series of blocks from that stored
    block on. *)
Lemma blocks_after_stored out d tail final rest :
  all_bytes d -> length d < 256 * 256 -> Nat.divide 8 (length tail) ->
  blocks zlib_1_4 tail (out ++ d) final rest ->
  blocks zlib_1_4 (bits_of_bytes (stored d) ++ tail) out final rest.
Proof.
  intros AB Len Dv Bl. rewrite (stored_bits d _ Len).
  apply (block_then_more zlib_1_4 0 _ out (out ++ d) tail); [|exact Bl].
  apply (stored_body zlib_1_4 _ d out tail).
  apply stored_block; [cbn; lia | exact Dv | exact AB |].
  change (2 ^ 16) with (256 * 256). exact Len.
Qed.

Lemma blocks_after_blocks tail final rest : forall fuel d out,
  all_bytes d -> length d <= fuel -> Nat.divide 8 (length tail) ->
  blocks zlib_1_4 tail (out ++ d) final rest ->
  blocks zlib_1_4 (bits_of_bytes (blocks_of fuel d) ++ tail) out final rest.
Proof.
  induction fuel as [|f IH]; intros d out AB Len Dv Bl.
  - destruct d; [|cbn in Len; lia]. cbn. now rewrite app_nil_r in Bl.
  - destruct d as [|x d'].
    { cbn. now rewrite app_nil_r in Bl. }
    cbn [blocks_of]. set (dd := x :: d') in *.
    destruct (bytes_split 255 dd AB) as [Ah At].
    rewrite bits_of_bytes_app, <- app_assoc.
    apply blocks_after_stored; [exact Ah | | |].
    + pose proof (firstn_le_length 255 dd). lia.
    + rewrite length_app, bits_of_bytes_length.
      apply Nat.divide_add_r; [now exists (length (blocks_of f (skipn 255 dd))); lia | exact Dv].
    + apply IH; [exact At | | exact Dv |].
      * rewrite length_skipn. unfold dd in *. cbn [length] in *. lia.
      * now rewrite <- app_assoc, firstn_skipn.
Qed.

Lemma blocks_of_bytes : forall fuel d,
  all_bytes d -> all_bytes (blocks_of fuel d).
Proof.
  induction fuel as [|f IH]; intros d AB; [constructor|].
  destruct d as [|x d']; [constructor|].
  cbn [blocks_of]. set (dd := x :: d') in *.
  destruct (bytes_split 255 dd AB) as [Ah At].
  apply Forall_app. split; [|exact (IH _ At)].
  apply stored_bytes; [exact Ah|].
  pose proof (firstn_le_length 255 dd). lia.
Qed.

(** **A Deflate stream with [d] before it, with the blocks of [d] put in
    front, is a Deflate stream with nothing before it, of [d] and then
    the data.**  By the trusted relation for a series of blocks. *)
Theorem after_as_block d bytes data :
  all_bytes d ->
  deflate_after zlib_1_4 d bytes data ->
  zlib_deflate (as_blocks d ++ bytes) (d ++ data).
Proof.
  intros AB [Bb [rest [Bl Lr]]]. split.
  - apply Forall_app. split; [exact (blocks_of_bytes _ d AB) | exact Bb].
  - exists rest. split; [|exact Lr].
    rewrite bits_of_bytes_app.
    apply blocks_after_blocks; [exact AB | apply Nat.le_refl | | exact Bl].
    exists (length bytes). rewrite bits_of_bytes_length. lia.
Qed.

(** The same, as the decoder of Milestone 2 decodes it. *)
Lemma after_decoded d bytes data :
  all_bytes d ->
  deflate_after zlib_1_4 d bytes data ->
  inflate_as zlib_checks (as_blocks d ++ bytes)
  = Decoded (d ++ data) (length (as_blocks d ++ bytes)).
Proof.
  intros AB A.
  pose proof (CaseFacts.whole_is_decoded InflateStream.Raw _ _
                (after_as_block d bytes data AB A)) as W.
  cbn [CaseFacts.decode] in W. unfold zlib_inflate in W.
  destruct (inflate_as zlib_checks (as_blocks d ++ bytes)) as [x n| |];
    [|discriminate|discriminate].
  now injection W as -> ->.
Qed.

(** With bytes after the stream, the decoder gives the same data. *)
Lemma after_decoded_more d bytes data more :
  all_bytes d -> all_bytes more ->
  deflate_after zlib_1_4 d bytes data ->
  inflate_as zlib_checks ((as_blocks d ++ bytes) ++ more)
  = Decoded (d ++ data) (length (as_blocks d ++ bytes)).
Proof.
  intros AB Am A.
  pose proof (after_as_block d bytes data AB A) as Z.
  assert (Ab : all_bytes ((as_blocks d ++ bytes) ++ more)).
  { apply Forall_app. split; [exact (proj1 Z) | exact Am]. }
  pose proof (proj1 (CaseFacts.whole_decode InflateStream.Raw _
                       (length (as_blocks d ++ bytes)) (d ++ data) Ab)) as W.
  assert (P : length (as_blocks d ++ bytes)
              <= length ((as_blocks d ++ bytes) ++ more)
              /\ InflateStream.whole InflateStream.Raw
                   (firstn (length (as_blocks d ++ bytes))
                      ((as_blocks d ++ bytes) ++ more)) (d ++ data)).
  { split; [rewrite !length_app; lia|].
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    exact Z. }
  specialize (W P). cbn [CaseFacts.decode] in W. unfold zlib_inflate in W.
  destruct (inflate_as zlib_checks ((as_blocks d ++ bytes) ++ more))
    as [x n| |]; [|discriminate|discriminate].
  now injection W as -> ->.
Qed.

(** ** Where the calls after a dictionary leave the function *)

Lemma slow_calls_before P c T c' T' :
  slow_calls zlib_checks as_zlib true c T c' T' ->
  slow_calls zlib_checks as_zlib true c (P ++ T) c' (P ++ T').
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH];
    [constructor|].
  eapply slow_call; [exact H|]. now rewrite <- app_assoc.
Qed.

Lemma slow_calls_at c T c' T' :
  slow_calls zlib_checks as_zlib true c T c' T' -> at_raw c T -> at_raw c' T'.
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH];
    intro A; [exact A|].
  exact (IH (proj1 (at_raw_call _ _ _ _ _ _ _ _ A H))).
Qed.

(** The calls after a dictionary [d] have taken [T].  Then the function
    stands where the function with no dictionary stands when it has
    taken the block of [d] and then [T]; and it holds [d] and then what
    it has written. *)
Lemma after_dictionary d cd T :
  all_bytes d ->
  dcalls (seed shaped_start_f d, length d) [] cd T ->
  exists c,
    cd = (shaped_fast c, length d) /\ at_raw c (as_blocks d ++ T) /\
    data_s c = d ++ ddata cd.
Proof.
  intros AB H.
  destruct (dcalls_slow _ _ _ _ H (shaped_with d) (length d)
              ltac:(now rewrite seed_start)) as [c [-> Cs]].
  exists c. split; [reflexivity|].
  pose proof (slow_calls_before (as_blocks d) _ _ _ _ Cs) as Cs'.
  split.
  - apply (slow_calls_at _ _ _ _ Cs'). left. rewrite app_nil_r.
    exact (took_blocks d AB).
  - destruct (slow_calls_extend _ _ _ _ Cs) as [more E].
    unfold ddata. cbn [fst snd]. rewrite data_f_same, E.
    change (data_s (shaped_with d)) with d.
    now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

(** ** The four things, of the function for the data with a dictionary *)

Section Dictionary.
  Variable d : list Z.
  Hypothesis d_bytes : all_bytes d.

  (** What is written is right, as the decoder of Milestone 2 has
      it: if the blocks of the dictionary, the bytes taken and some
      more decode to the dictionary and then [data], what the function
      has written begins [data]. *)
  Lemma written_begins_decoded cd T more data u :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    inflate_as zlib_checks ((as_blocks d ++ T) ++ more)
    = Decoded (d ++ data) u ->
    exists rest, data = ddata cd ++ rest.
  Proof.
    intros H Dc.
    destruct (after_dictionary d cd T d_bytes H) as [c [_ [At Ed]]].
    destruct At as [Tk|[_ Dm]]; [|exfalso; exact (Dm _ _ _ Dc)].
    destruct (took_begun zlib_checks zlib_1_4 zlib_checks_follow
                zlib_unambiguous c _ Tk _ _ _ Dc) as [rest E].
    rewrite Ed, <- app_assoc in E. apply app_inv_head in E.
    now exists rest.
  Qed.

  (** **What is written is right.**  If a Deflate stream with the
      dictionary before it begins with the bytes taken, what the
      function has written begins its data. *)
  Theorem written_begins cd T more data :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    deflate_after zlib_1_4 d (T ++ more) data ->
    exists rest, data = ddata cd ++ rest.
  Proof.
    intros H A.
    pose proof (after_decoded d _ _ d_bytes A) as Dc.
    rewrite app_assoc in Dc.
    exact (written_begins_decoded cd T more data _ H Dc).
  Qed.

  (** **A refusal is of a wrong stream.**  When a call refuses, no
      Deflate stream with the dictionary before it begins with the
      bytes taken. *)
  Theorem refusal_is_sound cd T given room cd' taken room' more data :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    dcall cd given room = Some (RRefused, cd', taken, room') ->
    ~ deflate_after zlib_1_4 d ((T ++ firstn taken given) ++ more) data.
  Proof.
    intros H C A.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At _]]].
    destruct (dcall_slow _ _ _ _ _ _ _ _ C) as [c1 [_ Cs]].
    destruct (at_raw_call _ _ _ _ _ _ _ _ At Cs) as [_ [R _]].
    destruct (R eq_refl) as [_ Dm].
    pose proof (after_decoded d _ _ d_bytes A) as Dc.
    replace (as_blocks d ++ (T ++ firstn taken given) ++ more)
      with (((as_blocks d ++ T) ++ firstn taken given) ++ more) in Dc
      by (now rewrite <- !app_assoc).
    exact (Dm _ _ _ Dc).
  Qed.

  (** A refusal, as the decoder of Milestone 2 has it: with the
      blocks of the dictionary in front, nothing that begins with the
      bytes taken decodes. *)
  Lemma refusal_decoded cd T given room cd' taken room' more x u :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    dcall cd given room = Some (RRefused, cd', taken, room') ->
    inflate_as zlib_checks
      (((as_blocks d ++ T) ++ firstn taken given) ++ more) <> Decoded x u.
  Proof.
    intros H C Dc.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At _]]].
    destruct (dcall_slow _ _ _ _ _ _ _ _ C) as [c1 [_ Cs]].
    destruct (at_raw_call _ _ _ _ _ _ _ _ At Cs) as [_ [R _]].
    destruct (R eq_refl) as [_ Dm].
    exact (Dm _ _ _ Dc).
  Qed.

  (** **A stream that is one comes to its end.**  Given the rest of a
      Deflate stream with the dictionary before it, and room for the
      rest of its data, one call ends the stream with all its data
      written. *)
  Theorem comes_to_end cd T rest data room :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    deflate_after zlib_1_4 d (T ++ rest) data ->
    length data <= length (ddata cd) + room ->
    exists cd' taken room',
      dcall cd rest room = Some (RDone, cd', taken, room') /\
      ddata cd' = data /\ taken = length rest.
  Proof.
    intros H A Rm.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At Ed]]].
    pose proof (after_decoded d _ _ d_bytes A) as Dc.
    rewrite app_assoc in Dc.
    destruct At as [Tk|[_ Dm]]; [|exfalso; exact (Dm _ _ _ Dc)].
    destruct (shaped_to_end zlib_checks zlib_1_4 zlib_checks_follow
                zlib_checks_cover zlib_unambiguous true c _ rest room _ _
                Tk Dc ltac:(rewrite Ed, !length_app; lia))
      as [c' [taken [room' [C [E [U Le]]]]]].
    exists (shaped_fast c', length d), taken, room'.
    split; [|split].
    - unfold dcall. cbn [fst snd]. rewrite call_fast_same, C. reflexivity.
    - unfold ddata. cbn [fst snd]. rewrite data_f_same, E.
      now rewrite skipn_app, skipn_all, Nat.sub_diag.
    - rewrite !length_app in U. lia.
  Qed.

  (** The same, with bytes after the stream: they are left. *)
  Theorem comes_to_end_more cd T rest extra data room :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    deflate_after zlib_1_4 d (T ++ rest) data -> all_bytes extra ->
    length data <= length (ddata cd) + room ->
    exists cd' room',
      dcall cd (rest ++ extra) room = Some (RDone, cd', length rest, room') /\
      ddata cd' = data.
  Proof.
    intros H A Ae Rm.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At Ed]]].
    pose proof (after_decoded_more d _ _ extra d_bytes Ae A) as Dc.
    replace ((as_blocks d ++ T ++ rest) ++ extra)
      with ((as_blocks d ++ T) ++ rest ++ extra) in Dc
      by (now rewrite <- !app_assoc).
    destruct At as [Tk|[_ Dm]]; [|exfalso; exact (Dm _ _ _ Dc)].
    destruct (shaped_to_end zlib_checks zlib_1_4 zlib_checks_follow
                zlib_checks_cover zlib_unambiguous true c _ (rest ++ extra)
                room _ _ Tk Dc ltac:(rewrite Ed, !length_app; lia))
      as [c' [taken [room' [C [E [U Le]]]]]].
    assert (Et : taken = length rest) by (rewrite !length_app in U; lia).
    subst taken.
    exists (shaped_fast c', length d), room'. split.
    - unfold dcall. cbn [fst snd]. rewrite call_fast_same, C. reflexivity.
    - unfold ddata. cbn [fst snd]. rewrite data_f_same, E.
      now rewrite skipn_app, skipn_all, Nat.sub_diag.
  Qed.

  (** The function takes no byte past the end of a stream. *)
  Lemma taken_within cd T more x u :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    inflate_as zlib_checks ((as_blocks d ++ T) ++ more) = Decoded x u ->
    length (as_blocks d) + length T <= u.
  Proof.
    intros H Dc.
    destruct (after_dictionary d cd T d_bytes H) as [c [_ [At _]]].
    destruct At as [Tk|[_ Dm]]; [|exfalso; exact (Dm _ _ _ Dc)].
    pose proof (WholeExact.took_no_more zlib_checks zlib_1_4
                  zlib_checks_follow zlib_checks_cover zlib_unambiguous
                  c _ more x u Tk Dc) as L.
    now rewrite length_app in L.
  Qed.

  (** **Output that waits is written.**  When all of a Deflate stream
      with the dictionary before it has been taken, and not all its
      data is written, a call with room writes something.  As
      obligation 13 of the text without a dictionary. *)
  Theorem writes_on cd T given room data stop cd' taken room' :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    deflate_after zlib_1_4 d T data -> all_bytes given ->
    ddata cd <> data -> 0 < room ->
    dcall cd given room = Some (stop, cd', taken, room') ->
    ddata cd' <> ddata cd.
  Proof.
    intros H A Bg Nw Pos C.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At Ed]]].
    pose proof (after_decoded_more d _ _ given d_bytes Bg A) as Dc.
    destruct At as [Tk|[_ Dm]]; [|exfalso; exact (Dm _ _ _ Dc)].
    assert (Far : not_far c).
    { pose proof (proj2 Tk) as Dm. clear - Dm Dc.
      destruct c as [[k held] failed]. cbn [not_far].
      destruct (passed_far k) eqn:F; [|reflexivity].
      exfalso. exact (Dm eq_refl given _ _ Dc). }
    destruct (shaped_on_way zlib_checks zlib_1_4 zlib_checks_follow
                zlib_unambiguous as_zlib true c _ given room _ _
                (proj1 Tk) Far Dc Pos)
      as [st [c1 [tk [rm [Ec [St [_ [Gr _]]]]]]]].
    assert (Hb : forallb is_byteb ((as_blocks d ++ T) ++ given) = true).
    { unfold inflate_as in Dc.
      destruct (forallb is_byteb ((as_blocks d ++ T) ++ given));
        [reflexivity | discriminate]. }
    unfold dcall in C. cbn [fst snd] in C. rewrite call_fast_same, Ec in C.
    injection C as <- <- <- <-.
    pose proof (f_equal (@length Z) Ed) as Le. rewrite length_app in Le.
    unfold ddata in *. cbn [fst snd] in *. rewrite !data_f_same.
    rewrite data_f_same in Nw.
    intro X. destruct St as [->| ->].
    - pose proof (took2_end zlib_checks zlib_1_4 zlib_checks_follow
                    zlib_checks_cover zlib_unambiguous as_zlib true _ _ _ _
                    _ _ _ Tk Ec) as En.
      specialize (En (skipn tk given)).
      rewrite <- app_assoc, firstn_skipn in En. specialize (En Hb).
      rewrite Dc in En. injection En as E1 _.
      apply Nw. rewrite <- X, <- E1.
      now rewrite skipn_app, skipn_all, Nat.sub_diag.
    - specialize (Gr eq_refl).
      apply (f_equal (@length Z)) in X. rewrite !length_skipn in X. lia.
  Qed.

  (** **A call that stops for want of room has settled the next
      byte,** as the decoder of Milestone 2 decodes the dictionary's
      blocks and then the bytes taken.  From obligation 24 as
      [spikes/shortread] proves it of the function with no dictionary. *)
  Theorem settles_on cd T given room cd' taken room' :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    dcall cd given room = Some (RFull, cd', taken, room') ->
    CallSettles.settled zlib_checks
      ((as_blocks d ++ T) ++ firstn taken given) (d ++ ddata cd').
  Proof.
    intros H C.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At Ed]]].
    unfold dcall in C. cbn [fst snd] in C. rewrite call_fast_same in C.
    destruct (call_slow zlib_checks as_zlib true c given room)
      as [[[[s1 c1] t1] rm1]|] eqn:E; [|discriminate C].
    cbn [option_map answer_shaped_fast] in C. inversion C; subst.
    destruct (call_extends _ _ _ _ _ _ _ _ _ _ E) as [m1 E1].
    assert (X : d ++ ddata (shaped_fast c1, length d) = data_s c1).
    { unfold ddata in *. cbn [fst snd] in *.
      rewrite data_f_same, E1, Ed, <- app_assoc.
      now rewrite skipn_app, skipn_all, Nat.sub_diag. }
    rewrite X.
    destruct At as [Tk|[_ Dm]].
    - exact (CallSettles.full_settles zlib_checks zlib_1_4 zlib_checks_follow
               zlib_checks_cover zlib_unambiguous true _ _ _ _ _ _ _ Tk E).
    - left. exists 0%Z. intros more dd u Dc. exfalso.
      rewrite <- app_assoc in Dc. exact (Dm _ _ _ Dc).
  Qed.

  (** **Every call answers.** *)
  Theorem always_answers cd T given room :
    dcalls (seed shaped_start_f d, length d) [] cd T ->
    dcall cd given room <> None.
  Proof.
    intros H.
    destruct (after_dictionary d cd T d_bytes H) as [c [-> [At _]]].
    unfold dcall. cbn [fst snd]. rewrite call_fast_same.
    destruct At as [Tk|[F _]].
    - destruct c as [[k held] failed]. destruct Tk as [[_ [Fk _]] _].
      pose proof (raw_total (k, held, failed) given room Fk) as N.
      destruct (call_slow zlib_checks as_zlib true (k, held, failed) given room)
        as [[[[s c1] t] r1]|]; [discriminate | now contradiction N].
    - pose proof (failed_call c given room F) as E.
      unfold WholeMeets.slow in E. rewrite E. discriminate.
  Qed.
End Dictionary.
