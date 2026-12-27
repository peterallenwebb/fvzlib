(** * The function with room comes to the end of a stream

    [RoomEnd.v] proves that what the function of [Room.v] writes is
    right.  It does not prove that the function gets anywhere.  This
    file does, for input given whole.

    Take input that the decoder with zlib's timing reads to the end of a
    stream, to the data [final].  Give all of it to the first call, and
    give every call room for at least one byte.  Then:

    - no call waits for input, refuses, or fails to answer;
    - a call that does not end the stream uses all its room;
    - so the stream is ended within as many calls as [final] has bytes,
      and one;
    - and at the end the data written is [final], with none kept back.

    This holds for any setting of the three switches of [Room.v]. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd.
Import ListNotations.

Section Progress.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  (** From the place [p] with the data [data], the bits [bits] are read
      to the end of a stream, whose data is [final]. *)
  Definition to_end (p : place) (data : list Z) (bits : list bool)
      (final : list Z) : Prop :=
    good (p, data) /\
    exists rest, reads_z how (p, data) bits (End, final) rest.

  Lemma to_end_at_end p data bits final :
    to_end p data bits final -> ended (p, data) = true -> data = final.
  Proof.
    intros [_ [rest R]] E. inversion R; subst; [reflexivity | congruence].
  Qed.

  Lemma to_end_step p data bits final :
    to_end p data bits final -> ended (p, data) = false ->
    exists p1 data1 bits1,
      item_z how (p, data) bits = Ok ((p1, data1), bits1) /\
      length bits1 < length bits /\
      to_end p1 data1 bits1 final.
  Proof.
    intros [G [rest R]] E. inversion R; subst.
    - cbn in E. discriminate.
    - match goal with
      | I : item_z how _ _ = Ok (?s1, ?b1), R' : Resume.reads _ _ ?s1 _ _ _
        |- _ =>
          destruct s1 as [p1 data1]; exists p1, data1, b1;
          pose proof (item_z_ok _ _ _ _ I) as I';
          split; [exact I|]; split;
          [exact (item_shorter how rd Hfollows _ _ _ _ G I')
          |split; [exact (item_good how rd Hfollows Hun _ _ _ _ G I')
                  |exists rest; exact R']]
      end.
  Qed.

  Lemma to_end_within p data bits final :
    to_end p data bits final -> length data <= length final.
  Proof.
    intros [_ [rest R]]. apply reads_z_reads in R.
    destruct (reads_extends _ _ _ _ _ R) as [more E]. cbn [snd] in E.
    rewrite E, length_app. lia.
  Qed.

  (** One call, on the way to the end, with fuel enough. *)
  Lemma go_room_to_end : forall fuel p out pend bits room final,
    length bits < fuel ->
    to_end p (out ++ pend) bits final ->
    exists stop' p' out' pend' bits' room',
      go_room how r fuel p out pend false bits room
      = Some (stop', (p', out', pend', false), bits', room') /\
      (stop' = RDone \/ (stop' = RFull /\ room' = 0)) /\
      (stop' = RDone -> out' = final /\ pend' = []) /\
      to_end p' (out' ++ pend') bits' final /\
      length out' + room' = length out + room.
  Proof.
    induction fuel as [|f IH]; intros p out pend bits room final Hf T; [lia|].
    cbn [go_room]; cbv zeta.
    pose proof (Nat.le_min_l room (length pend)) as Kr.
    pose proof (Nat.le_min_r room (length pend)) as Kp.
    assert (Kfull : Nat.min room (length pend) < length pend ->
                    room - Nat.min room (length pend) = 0) by lia.
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk.
    pose proof (firstn_skipn k pend) as FS.
    assert (L1 : length (out ++ firstn k pend) = length out + k).
    { rewrite length_app, length_firstn. lia. }
    pose proof (length_skipn k pend) as LS.
    destruct (skipn k pend) as [|x pend1] eqn:Sk.
    2:{ exists RFull, p, (out ++ firstn k pend), (x :: pend1), bits, (room - k).
        split; [reflexivity|].
        split; [right; split; [reflexivity|]; apply Kfull; cbn in LS; lia|].
        split; [discriminate|].
        split; [rewrite <- app_assoc, FS; exact T | rewrite L1; lia]. }
    rewrite app_nil_r in FS. rewrite FS in L1 |- *. cbv beta iota.
    destruct (ended (p, out ++ pend)) eqn:E.
    { exists RDone, p, (out ++ pend), [], bits, (room - k).
      split; [reflexivity|]. split; [now left|].
      split; [intros _; split; [exact (to_end_at_end _ _ _ _ T E) | reflexivity]|].
      split; [rewrite app_nil_r; exact T | rewrite L1; lia]. }
    destruct ((negb (reads_on r) || (stored_waits r && is_data p))
              && (room - k =? 0)) eqn:C.
    { exists RFull, p, (out ++ pend), [], bits, (room - k).
      split; [reflexivity|].
      split; [right; split; [reflexivity|]; apply andb_prop in C;
              destruct C as [_ C]; now apply Nat.eqb_eq in C|].
      split; [discriminate|].
      split; [rewrite app_nil_r; exact T | rewrite L1; lia]. }
    destruct (to_end_step _ _ _ _ T E) as [p1 [data1 [bits1 [I [Sh T1]]]]].
    rewrite I. cbv beta iota.
    destruct (item_z_extends _ _ _ _ _ _ _ I) as [more Em].
    assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) data1 = data1).
    { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
      reflexivity. }
    rewrite <- Eo in T1.
    destruct (IH p1 (out ++ pend) (skipn (length (out ++ pend)) data1) bits1
                (room - k) final ltac:(lia) T1)
      as [stop' [p' [out' [pend' [bits' [room' [G [St [Dn [T' Len]]]]]]]]]].
    exists stop', p', out', pend', bits', room'.
    split; [exact G|]. split; [exact St|]. split; [exact Dn|].
    split; [exact T'|]. rewrite L1 in Len. lia.
  Qed.

  (** A call, with the bytes [piece] given to it. *)
  Lemma call_to_end s held piece room final :
    passed_far s = false ->
    to_end (place_of s) (all_data s) (held ++ bits_of_bytes piece) final ->
    exists stop' s' rest room',
      room_call how r s held piece room = Some (stop', s', rest, room') /\
      (stop' = RDone \/ (stop' = RFull /\ room' = 0)) /\
      (stop' = RDone -> written s' = final /\ pending s' = []) /\
      passed_far s' = false /\
      to_end (place_of s') (all_data s') rest final /\
      length (written s') + room' = length (written s) + room.
  Proof.
    destruct s as [[[p out] pend] far].
    unfold passed_far, place_of, all_data, written, pending. cbn [fst snd].
    intros -> T. unfold room_call.
    destruct (go_room_to_end (S (length (held ++ bits_of_bytes piece))) p out
                pend (held ++ bits_of_bytes piece) room final ltac:(lia) T)
      as [stop' [p' [out' [pend' [bits' [room' [G [St [Dn [T' Len]]]]]]]]]].
    exists stop', (p', out', pend', false), bits', room'. cbn [fst snd].
    split; [exact G|]. split; [exact St|]. split; [exact Dn|].
    split; [reflexivity|]. split; [exact T' | exact Len].
  Qed.

  Definition no_input (rooms : list nat) : list (list Z * nat) :=
    map (fun room => ([], room)) rooms.

  (** Calls with no new input, each with room: the stream is ended
      within as many of them as there are bytes still to write, and
      one. *)
  Lemma drains : forall rooms s held final,
    passed_far s = false ->
    to_end (place_of s) (all_data s) held final ->
    Forall (fun room => 0 < room) rooms ->
    length final - length (written s) < length rooms ->
    exists n s' rest,
      0 < n /\ n <= S (length final - length (written s)) /\
      n <= length rooms /\
      room_calls how r s held (no_input (firstn n rooms)) RDone s' rest /\
      written s' = final /\ pending s' = [].
  Proof.
    induction rooms as [|room rooms IH]; intros s held final F T Pos Enough;
      [cbn in Enough; lia|].
    inversion Pos as [|? ? Proom Prooms]; subst.
    assert (T0 : to_end (place_of s) (all_data s)
                   (held ++ bits_of_bytes []) final).
    { change (bits_of_bytes []) with (@nil bool). rewrite app_nil_r. exact T. }
    destruct (call_to_end s held [] room final F T0)
      as [stop1 [s1 [rest1 [room1 [C [St [Dn [F1 [T1 Len]]]]]]]]].
    destruct St as [-> | [-> ->]].
    - destruct (Dn eq_refl) as [W P].
      exists 1, s1, rest1. cbn [firstn no_input map length].
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [eapply room_last; exact C | split; assumption].
    - pose proof (to_end_within _ _ _ _ T1) as In.
      unfold all_data in In. rewrite length_app in In.
      cbn [length] in Enough.
      destruct (IH s1 rest1 final F1 T1 Prooms ltac:(lia))
        as [n [s' [rest [N0 [N1 [N2 [Calls [W P]]]]]]]].
      exists (S n), s', rest. cbn [firstn no_input map length].
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [|split; assumption].
      eapply room_more; [|exact C | exact Calls].
      destruct n; [lia|]. destruct rooms; [cbn in N2; lia | discriminate].
  Qed.

  (** ** The stream is brought to its end

      All the bytes to the first call, and room for at least one byte at
      every call.  Within as many calls after the first as the data has
      bytes, a call says the stream has ended, and the data written is
      the stream's. *)
  Theorem room_comes_to_end bytes room rooms final rest0 :
    reads_z how (Block, []) (bits_of_bytes bytes) (End, final) rest0 ->
    Forall (fun room => 0 < room) (room :: rooms) ->
    length final <= length rooms ->
    exists n s' rest,
      n <= length final /\
      room_calls how r room_start []
        ((bytes, room) :: no_input (firstn n rooms)) RDone s' rest /\
      written s' = final /\ pending s' = [].
  Proof.
    intros R Pos Enough.
    inversion Pos as [|? ? Proom Prooms]; subst.
    assert (T : to_end (place_of room_start) (all_data room_start)
                  ([] ++ bits_of_bytes bytes) final).
    { split; [exact Logic.I | exists rest0; exact R]. }
    destruct (call_to_end room_start [] bytes room final eq_refl T)
      as [stop1 [s1 [rest1 [room1 [C [St [Dn [F1 [T1 Len]]]]]]]]].
    destruct St as [-> | [-> ->]].
    - destruct (Dn eq_refl) as [W P].
      exists 0, s1, rest1. cbn [firstn no_input map].
      split; [lia|]. split; [eapply room_last; exact C | split; assumption].
    - pose proof (to_end_within _ _ _ _ T1) as In.
      unfold all_data in In. rewrite length_app in In.
      cbn [written room_start fst snd length] in Len.
      destruct (drains rooms s1 rest1 final F1 T1 Prooms ltac:(lia))
        as [n [s' [rest [N0 [N1 [N2 [Calls [W P]]]]]]]].
      exists n, s', rest.
      split; [lia|]. split; [|split; assumption].
      eapply room_more; [|exact C | exact Calls].
      destruct n; [lia|]. destruct rooms; [cbn in N2; lia | discriminate].
  Qed.
End Progress.

(** ** A stream of Milestone 2 is read to its end with zlib's timing

    The theorem above asks that the decoder with zlib's timing reads the
    input to the end of a stream.  [Timing.v] proves only the other way
    about: what that decoder reads, the decoder of [Items.v] reads.
    Here is what was missing, for input that comes to an end.

    The two differ in two places.  In neither does it matter on a stream
    that ends:

    - where a length repeats the previous one, the two read the same
      bits whenever there is a previous one;
    - a literal and length code with no code for the end of the block is
      one whose block never ends. *)

Lemma read_code_lengths_ok_z cl total : forall fuel done bits x,
  read_code_lengths fuel cl total done bits = Ok x ->
  read_code_lengths_z fuel cl total done bits = Ok x.
Proof.
  induction fuel as [|f IH]; intros done bits x;
    cbn [read_code_lengths_z read_code_lengths];
    (destruct (length done =? total); [exact (fun H => H)|]);
    [exact (fun H => H)|].
  destruct (read_symbol cl bits) as [[s bits1]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (s <=? 15).
  { destruct (length done <? total); [apply IH | exact (fun H => H)]. }
  destruct (s =? 16).
  { destruct (last_one done) as [previous|]; [|discriminate].
    destruct (read_number 2 bits1) as [[extra bits2]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (length done + (3 + extra) <=? total);
      [apply IH | exact (fun H => H)]. }
  destruct (s =? 17).
  { destruct (read_number 3 bits1) as [[extra bits2]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (length done + (3 + extra) <=? total);
      [apply IH | exact (fun H => H)]. }
  destruct (s =? 18); [|exact (fun H => H)].
  destruct (read_number 7 bits1) as [[extra bits2]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (length done + (11 + extra) <=? total);
    [apply IH | exact (fun H => H)].
Qed.

(** The head of a dynamic block that Milestone 2 reads, zlib's timing
    reads, if the literal and length code has a code for the end of the
    block. *)
Lemma read_dynamic_codes_ok_z how bits litlen dist middle :
  read_dynamic_codes how bits = Ok (litlen, dist, middle) ->
  nth 256 litlen 0 <> 0 ->
  read_dynamic_codes_z how bits = Ok (litlen, dist, middle).
Proof.
  unfold read_dynamic_codes_z, read_dynamic_codes.
  destruct (read_number 5 bits) as [[hlit bits1]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (read_number 5 bits1) as [[hdist bits2]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (read_number 4 bits2) as [[hclen bits3]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct ((286 <? hlit + 257) || (distance_code_limit how <? hdist + 1));
    [discriminate|].
  destruct (read_numbers 3 (hclen + 4) bits3) as [[given bits4]| |];
    cbn [bind]; [|discriminate|discriminate].
  cbv zeta.
  destruct (fullb 7 (code_length_code given)); [|discriminate].
  destruct (read_code_lengths (S (length bits4))
              (code_table (code_length_code given)) (hlit + hdist + 258) []
              bits4) as [[lens bits5]| |] eqn:E; cbn [bind];
    [|discriminate|discriminate].
  rewrite (read_code_lengths_ok_z _ _ _ _ _ _ E). cbn [bind].
  destruct (check_literal_code how (firstn (hlit + 257) lens)
            && check_distance_code how (skipn (hlit + 257) lens));
    [|discriminate].
  intros H N. inversion H; subst.
  apply Nat.eqb_neq in N. rewrite N. reflexivity.
Qed.

(** From within a compressed block, the end of a stream is reached only
    past the block's end: the symbol 256 is read. *)
Lemma end_reads_256 how : forall s bits s' rest,
  Resume.reads ended (item how) s bits s' rest ->
  forall last litlen dist out,
    s = (Symbols last litlen dist, out) -> ended s' = true ->
    exists b x, read_symbol litlen b = Ok (256, x).
Proof.
  induction 1 as [|s bits sa ba s1 bits1 E I R IH];
    intros last litlen dist out -> En; [discriminate|].
  cbn [item] in I.
  destruct (read_symbol litlen bits) as [[sym b1]| |] eqn:Rs; cbn [bind] in I;
    [|discriminate|discriminate].
  destruct (sym <? 256).
  { inversion I; subst. eapply IH; [reflexivity | exact En]. }
  destruct (sym =? 256) eqn:Q.
  { apply Nat.eqb_eq in Q. subst sym. now exists bits, b1. }
  destruct (read_table (length_rows how) sym b1) as [[len b2]| |];
    cbn [bind] in I; [|discriminate|discriminate].
  destruct (read_symbol dist b2) as [[d b3]| |]; cbn [bind] in I;
    [|discriminate|discriminate].
  destruct (read_table distance_table d b3) as [[distance b4]| |];
    cbn [bind] in I; [|discriminate|discriminate].
  destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
  inversion I; subst. eapply IH; [reflexivity | exact En].
Qed.

(** Items read to the end of a stream are items read with zlib's
    timing. *)
Theorem reads_to_end_z how s bits s' rest :
  Resume.reads ended (item how) s bits s' rest -> ended s' = true ->
  reads_z how s bits s' rest.
Proof.
  induction 1 as [|s bits sa ba s1 bits1 E I R IH]; intro En; [constructor|].
  eapply reads_one; [exact E | | exact (IH En)].
  destruct s as [p out].
  destruct p as [|last|last todo|last|last litlen dist|]; try exact I;
    [|apply item_ok_z; [intros l; cbn [fst]; discriminate | exact I]].
  cbn [item_z item] in *.
  destruct (read_dynamic_codes how bits) as [[[litlen dist] middle]| |] eqn:D;
    cbn [bind] in I; [|discriminate|discriminate].
  inversion I; subst. cbn [fst snd] in R.
  destruct (end_reads_256 how _ _ _ _ R _ _ _ _ eq_refl En) as [b [x Rs]].
  destruct (read_symbol_ok _ _ _ _ Rs) as [c [C _]].
  assert (N : nth 256 litlen 0 <> 0).
  { unfold code in C. destruct (nth 256 litlen 0); [discriminate | lia]. }
  rewrite (read_dynamic_codes_ok_z _ _ _ _ _ D N). reflexivity.
Qed.

Section Stream.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  (** ** A stream of Milestone 2 is brought to its end

      Bytes that the Milestone 2 decoder decodes to [data].  All of them
      to the first call, and room for at least one byte at every call.
      Within as many calls after the first as [data] has bytes, a call
      says the stream has ended, and the data written is [data]. *)
  Theorem stream_comes_to_end bytes data used room rooms :
    inflate_as how bytes = Decoded data used ->
    Forall (fun room => 0 < room) (room :: rooms) ->
    length data <= length rooms ->
    exists n s' rest,
      n <= length data /\
      room_calls how r room_start []
        ((bytes, room) :: no_input (firstn n rooms)) RDone s' rest /\
      written s' = data /\ pending s' = [].
  Proof.
    intros H Pos Enough.
    assert (Hb : forallb is_byteb bytes = true).
    { unfold inflate_as in H.
      destruct (forallb is_byteb bytes); [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun bytes Hb) as W.
    rewrite H in W. destruct W as [rest0 [[R St] _]].
    apply (reads_to_end_z how) in R; [|reflexivity].
    exact (room_comes_to_end how rd Hfollows Hun r bytes room rooms data rest0
             R Pos Enough).
  Qed.
End Stream.

(** For the two readings of the project. *)
Definition rfc_stream_comes_to_end :=
  stream_comes_to_end rfc_checks rfc_1951 rfc_checks_follow rfc_unambiguous.
Definition zlib_stream_comes_to_end :=
  stream_comes_to_end zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous.
