(** * The function with room, given a stream in pieces

    [RoomProgress.v] proves that the function of [Room.v] brings a
    stream to its end when all of it is given to the first call.  This
    file proves it for a stream given in pieces, by a caller's loop that
    is written down here.

    First, something [Timing.v] left on test: the reader with zlib's
    timing keeps its answer when more whole bytes come, as the readers
    of Milestone 2 do.  So it too can stop at a short read and go on.

    Then the loop.  It calls the function with a piece of the input and
    some room.  When a call uses up its room, it calls again with new
    room and no new input.  When a call wants input, it gives the next
    piece.  Take pieces that together are a stream of Milestone 2, and
    give every call room for at least a byte.  Then the loop ends with a
    call that says the stream has ended, with exactly the stream's data
    written, within as many calls as there are pieces and bytes of
    data.

    Last: any calls, given bytes that are the start of a stream, do not
    refuse.

    These hold for any setting of the three switches of [Room.v]. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete DeflateDecodeContinued.
Require Import Resume Items Timing Room RoomEnd RoomProgress.
Import ListNotations.

(** ** zlib's timing keeps its answers

    The proofs of Milestone 2 for [read_code_lengths] and
    [read_dynamic_codes], with the two changes of [Timing.v]. *)

Lemma read_code_lengths_z_kept (cl : list nat) (total : nat)
    (more : list bool) (fuel : nat) :
  fits 7 cl ->
  forall (fuel' : nat) (done : list nat) (bits : list bool),
    length bits < fuel -> length bits + length more < fuel' ->
    kept more
      (read_code_lengths_z fuel (code_table cl) total done bits)
      (read_code_lengths_z fuel' (code_table cl) total done (bits ++ more)).
Proof.
  intro Hfits.
  induction fuel as [|f IH]; intros fuel' done bits Hf Hf'; [lia|].
  destruct fuel' as [|f']; [lia|]. cbn [read_code_lengths_z].
  destruct (length done =? total); [reflexivity|].
  apply kept_bind; [now apply read_symbol_kept with (max := 7)|].
  intros s bits1 E1. cbv beta iota. apply read_symbol_shorter in E1.
  destruct (s <=? 15).
  { destruct (length done <? total); [apply IH; lia | reflexivity]. }
  destruct (s =? 16).
  { apply kept_bind; [apply read_number_kept|].
    intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
    destruct (last_one done) as [previous|]; [|reflexivity].
    destruct (length done + (3 + extra) <=? total);
      [apply IH; lia | reflexivity]. }
  destruct (s =? 17).
  { apply kept_bind; [apply read_number_kept|].
    intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
    destruct (length done + (3 + extra) <=? total);
      [apply IH; lia | reflexivity]. }
  destruct (s =? 18); [|reflexivity].
  apply kept_bind; [apply read_number_kept|].
  intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
  destruct (length done + (11 + extra) <=? total);
    [apply IH; lia | reflexivity].
Qed.

Lemma read_dynamic_codes_z_kept (how : checks) (bits more : list bool) :
  kept more (read_dynamic_codes_z how bits)
    (read_dynamic_codes_z how (bits ++ more)).
Proof.
  unfold read_dynamic_codes_z.
  apply kept_bind; [apply read_number_kept|]. intros hlit bits1 _.
  cbv beta iota.
  apply kept_bind; [apply read_number_kept|]. intros hdist bits2 _.
  cbv beta iota.
  apply kept_bind; [apply read_number_kept|]. intros hclen bits3 _.
  cbv beta iota.
  destruct ((286 <? hlit + 257) || (distance_code_limit how <? hdist + 1));
    [reflexivity|].
  apply kept_bind; [apply read_numbers_kept|]. intros given bits4 _.
  cbv beta iota zeta.
  destruct (fullb 7 (code_length_code given)) eqn:F.
  2: { destruct (forallb (Nat.eqb 0) given); [|reflexivity].
       destruct (length bits4 <? hlit + hdist + 258) eqn:L;
         [exact Logic.I|].
       apply Nat.ltb_ge in L.
       assert (L' : (length (bits4 ++ more) <? hlit + hdist + 258) = false)
         by (apply Nat.ltb_ge; rewrite length_app; lia).
       rewrite L'. reflexivity. }
  apply kept_bind.
  - apply read_code_lengths_z_kept;
      [now apply full_fits, fullb_ok | lia | rewrite length_app; lia].
  - intros lens bits5 _. cbv beta iota zeta.
    destruct (nth 256 (firstn (hlit + 257) lens) 0 =? 0); [reflexivity|].
    destruct (check_literal_code how (firstn (hlit + 257) lens)
              && check_distance_code how (skipn (hlit + 257) lens));
      reflexivity.
Qed.

(** The symbol of a distance, read as zlib reads it, keeps its answer
    when more bits come.  From the collaborator's review. *)
Lemma distance_z_kept max lens bits more :
  fits max lens ->
  kept more (distance_z (code_table lens) bits)
            (distance_z (code_table lens) (bits ++ more)).
Proof.
  intros F. pose proof (read_symbol_kept max lens bits more F) as K.
  destruct bits as [|b bs]; [|exact K].
  cbn [app] in *. unfold distance_z.
  destruct (read_symbol (code_table lens) []) as [[s rest]| |] eqn:R;
    [|exact I|exact I].
  cbn [kept] in *. destruct more; [now rewrite R in K|exact K].
Qed.

(** The reader of an item with zlib's timing keeps its answer when more
    whole bytes come. *)
Theorem item_z_kept how s bits more :
  good s -> whole more ->
  kept more (item_z how s bits) (item_z how s (bits ++ more)).
Proof.
  destruct s as [p out]. intros G W.
  destruct p as [|last|last todo|last|last litlen dist|];
    try exact (item_kept how (_, out) bits more G W).
  - cbn [item_z]. apply kept_bind; [apply read_dynamic_codes_z_kept|].
    intros [litlen dist] middle _. reflexivity.
  - cbn [item_z].
    change (a_table litlen /\ a_table dist) in G.
    destruct G as [[ll [Hl ->]] [dl [Hd ->]]].
    apply kept_bind; [now apply read_symbol_kept with (max := 15)|].
    intros s bits1 _. cbv beta iota.
    destruct (s <? 256); [reflexivity|].
    destruct (s =? 256); [reflexivity|].
    apply kept_bind; [apply read_table_kept|].
    intros len bits2 _. cbv beta iota.
    apply kept_bind; [now apply distance_z_kept with (max := 15)|].
    intros d bits3 _. cbv beta iota.
    apply kept_bind; [apply read_table_kept|].
    intros distance bits4 _. cbv beta iota.
    destruct (distance <=? Z.of_nat (length out))%Z; reflexivity.
Qed.

Section Pieces.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  (** On the way to the end of a stream, with some of its bits held and
      the rest, whole bytes, still to come. *)
  Definition on_way (p : place) (data : list Z) (held future : list bool)
      (final : list Z) : Prop :=
    whole future /\ to_end how p data (held ++ future) final.

  (** The next item, read from the bits held: it is read as it would be
      with all the bits, or it is short and there are bits to come.  It
      is not refused. *)
  Lemma on_way_step p data held future final :
    on_way p data held future final -> ended (p, data) = false ->
    match item_z how (p, data) held with
    | Ok ((p1, data1), held1) =>
        length held1 < length held /\ on_way p1 data1 held1 future final
    | Short => future <> []
    | Bad => False
    end.
  Proof.
    intros [W T] E.
    destruct (to_end_step how rd Hfollows Hun _ _ _ _ T E)
      as [p1 [data1 [bits1 [I [Sh T1]]]]].
    pose proof (item_z_kept how (p, data) held future (proj1 T) W) as K.
    destruct (item_z how (p, data) held) as [[[p1' data1'] held1]| |] eqn:I';
      cbn [kept] in K.
    - rewrite I in K. inversion K; subst. split; [|split; assumption].
      exact (item_shorter how rd Hfollows _ _ _ _ (proj1 T)
               (item_z_ok _ _ _ _ I')).
    - intros ->. rewrite app_nil_r in I. congruence.
    - congruence.
  Qed.

  (** One call, on the way to the end, with fuel enough. *)
  Lemma go_room_on_way : forall fuel p out pend held room future final,
    length held < fuel ->
    on_way p (out ++ pend) held future final ->
    exists stop' p' out' pend' held' room',
      go_room how r fuel p out pend false held room
      = Some (stop', (p', out', pend', false), held', room') /\
      (stop' = RDone \/ (stop' = RFull /\ room' = 0)
       \/ (stop' = RWants /\ future <> [])) /\
      (stop' = RDone -> out' = final /\ pend' = []) /\
      on_way p' (out' ++ pend') held' future final /\
      length out' + room' = length out + room /\ room' <= room.
  Proof.
    induction fuel as [|f IH]; intros p out pend held room future final Hf T;
      [lia|].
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
    2:{ exists RFull, p, (out ++ firstn k pend), (x :: pend1), held, (room - k).
        split; [reflexivity|].
        split; [right; left; split; [reflexivity|]; apply Kfull; cbn in LS;
                lia|].
        split; [discriminate|].
        split; [rewrite <- app_assoc, FS; exact T | rewrite L1; lia]. }
    rewrite app_nil_r in FS. rewrite FS in L1 |- *. cbv beta iota.
    destruct (ended (p, out ++ pend)) eqn:E.
    { exists RDone, p, (out ++ pend), [], held, (room - k).
      split; [reflexivity|]. split; [now left|].
      split; [intros _; split;
              [exact (to_end_at_end how _ _ _ _ (proj2 T) E) | reflexivity]|].
      split; [rewrite app_nil_r; exact T | rewrite L1; lia]. }
    destruct ((negb (reads_on r) || (stored_waits r && is_data p))
              && (room - k =? 0)) eqn:C.
    { exists RFull, p, (out ++ pend), [], held, (room - k).
      split; [reflexivity|].
      split; [right; left; split; [reflexivity|]; apply andb_prop in C;
              destruct C as [_ C]; now apply Nat.eqb_eq in C|].
      split; [discriminate|].
      split; [rewrite app_nil_r; exact T | rewrite L1; lia]. }
    pose proof (on_way_step _ _ _ _ _ T E) as St.
    destruct (item_z how (p, out ++ pend) held) as [[[p1 data1] held1]| |]
      eqn:I; cbv beta iota.
    - destruct St as [Sh T1].
      destruct (item_z_extends _ _ _ _ _ _ _ I) as [more Em].
      assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) data1
                   = data1).
      { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
        reflexivity. }
      rewrite <- Eo in T1.
      destruct (IH p1 (out ++ pend) (skipn (length (out ++ pend)) data1)
                  held1 (room - k) future final ltac:(lia) T1)
        as [stop' [p' [out' [pend' [held' [room' [G [St' [Dn [T' Len]]]]]]]]]].
      exists stop', p', out', pend', held', room'.
      split; [exact G|]. split; [exact St'|]. split; [exact Dn|].
      split; [exact T'|]. rewrite L1 in Len. lia.
    - exists RWants, p, (out ++ pend), [], held, (room - k).
      split; [reflexivity|].
      split; [right; right; split; [reflexivity | exact St]|].
      split; [discriminate|].
      split; [rewrite app_nil_r; exact T | rewrite L1; lia].
    - destruct St.
  Qed.

  (** A call, with the bytes [piece] given to it. *)
  Lemma call_on_way s held piece room future final :
    passed_far s = false ->
    on_way (place_of s) (all_data s) (held ++ bits_of_bytes piece) future
      final ->
    exists stop' s' held' room',
      room_call how r s held piece room = Some (stop', s', held', room') /\
      (stop' = RDone \/ (stop' = RFull /\ room' = 0)
       \/ (stop' = RWants /\ future <> [])) /\
      (stop' = RDone -> written s' = final /\ pending s' = []) /\
      passed_far s' = false /\
      on_way (place_of s') (all_data s') held' future final /\
      length (written s') + room' = length (written s) + room /\
      room' <= room.
  Proof.
    destruct s as [[[p out] pend] far].
    unfold passed_far, place_of, all_data, written, pending. cbn [fst snd].
    intros -> T. unfold room_call.
    destruct (go_room_on_way (S (length (held ++ bits_of_bytes piece))) p out
                pend (held ++ bits_of_bytes piece) room future final
                ltac:(lia) T)
      as [stop' [p' [out' [pend' [held' [room' [G [St [Dn [T' Len]]]]]]]]]].
    exists stop', (p', out', pend', false), held', room'. cbn [fst snd].
    split; [exact G|]. split; [exact St|]. split; [exact Dn|].
    split; [reflexivity|]. split; [exact T' | exact Len].
  Qed.

  (** ** A caller's loop

      [rooms] is the room for each call, and bounds the calls.  [now] is
      the input for the next call, and [later] the pieces not yet given.

      - A call that says the stream has ended ends the loop.
      - After a call that used up its room, the next is given new room
        and no new input.
      - After a call that wants input, the next is given the next piece.
        With none left the loop gives up.
      - A call that refuses, or does not answer, ends the loop with
        nothing.

      It answers with the number of calls made and what the last one
      left. *)
  Fixpoint loop (rooms : list nat) (s : kept_state) (held : list bool)
      (now : list Z) (later : list (list Z)) : option (nat * kept_state) :=
    match rooms with
    | [] => None
    | room :: rooms' =>
        match room_call how r s held now room with
        | Some (RDone, s', _, _) => Some (1, s')
        | Some (RFull, s', held', _) =>
            match loop rooms' s' held' [] later with
            | Some (n, t) => Some (S n, t)
            | None => None
            end
        | Some (RWants, s', held', _) =>
            match later with
            | [] => None
            | next :: later' =>
                match loop rooms' s' held' next later' with
                | Some (n, t) => Some (S n, t)
                | None => None
                end
            end
        | _ => None
        end
    end.

  Lemma loop_ends : forall rooms s held now later final,
    passed_far s = false ->
    on_way (place_of s) (all_data s) (held ++ bits_of_bytes now)
      (bits_of_bytes (concat later)) final ->
    Forall (fun room => 0 < room) rooms ->
    length later + (length final - length (written s)) < length rooms ->
    exists n s',
      loop rooms s held now later = Some (n, s') /\
      n <= S (length later + (length final - length (written s))) /\
      written s' = final /\ pending s' = [].
  Proof.
    induction rooms as [|room rooms IH];
      intros s held now later final F T Pos Enough; [cbn in Enough; lia|].
    inversion Pos as [|? ? Proom Prooms]; subst.
    destruct (call_on_way s held now room _ final F T)
      as [stop1 [s1 [held1 [room1 [C [St [Dn [F1 [T1 [Len Le]]]]]]]]]].
    cbn [loop]. rewrite C.
    pose proof (to_end_within how _ _ _ _ (proj2 T1)) as In.
    unfold all_data in In. rewrite length_app in In.
    cbn [length] in Enough.
    destruct St as [-> | [[-> ->] | [-> Fut]]]; cbv beta iota.
    - destruct (Dn eq_refl) as [W P]. exists 1, s1.
      split; [reflexivity|]. split; [lia|]. split; assumption.
    - assert (T0 : on_way (place_of s1) (all_data s1)
                     (held1 ++ bits_of_bytes [])
                     (bits_of_bytes (concat later)) final).
      { change (bits_of_bytes []) with (@nil bool). rewrite app_nil_r.
        exact T1. }
      destruct (IH s1 held1 [] later final F1 T0 Prooms ltac:(lia))
        as [n [s' [L [N [W P]]]]].
      rewrite L. exists (S n), s'.
      split; [reflexivity|]. split; [lia|]. split; assumption.
    - destruct later as [|next later']; [exfalso; apply Fut; reflexivity|].
      assert (T0 : on_way (place_of s1) (all_data s1)
                     (held1 ++ bits_of_bytes next)
                     (bits_of_bytes (concat later')) final).
      { destruct T1 as [_ T1]. cbn [concat] in T1.
        rewrite bits_of_bytes_app, app_assoc in T1.
        split; [apply whole_bytes | exact T1]. }
      cbn [length] in Enough.
      destruct (IH s1 held1 next later' final F1 T0 Prooms ltac:(lia))
        as [n [s' [L [N [W P]]]]].
      rewrite L. exists (S n), s'.
      split; [reflexivity|]. split; [cbn [length]; lia|]. split; assumption.
  Qed.

  (** ** A stream in pieces is brought to its end

      Pieces that together are bytes the Milestone 2 decoder decodes, to
      [data].  Room for at least one byte at every call, and rooms
      enough.  The loop ends with a call that says the stream has ended.
      It has made at most as many calls as there are pieces and bytes of
      [data], and the data written is [data]. *)
  Theorem stream_in_pieces_comes_to_end first later data used rooms :
    inflate_as how (concat (first :: later)) = Decoded data used ->
    Forall (fun room => 0 < room) rooms ->
    length later + length data < length rooms ->
    exists n s',
      loop rooms room_start [] first later = Some (n, s') /\
      n <= S (length later + length data) /\
      written s' = data /\ pending s' = [].
  Proof.
    intros H Pos Enough.
    assert (Hb : forallb is_byteb (concat (first :: later)) = true).
    { unfold inflate_as in H.
      destruct (forallb is_byteb (concat (first :: later)));
        [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite H in W. destruct W as [rest0 [[R St] _]].
    apply (reads_to_end_z how) in R; [|reflexivity].
    cbn [concat] in R. rewrite bits_of_bytes_app in R.
    assert (T : on_way (place_of room_start) (all_data room_start)
                  ([] ++ bits_of_bytes first)
                  (bits_of_bytes (concat later)) data).
    { split; [apply whole_bytes|].
      split; [exact Logic.I | exists rest0; exact R]. }
    destruct (loop_ends rooms room_start [] first later data eq_refl T Pos
                ltac:(cbn [written room_start fst snd length]; lia))
      as [n [s' [L [N [Wr P]]]]].
    exists n, s'. cbn [written room_start fst snd length] in N.
    rewrite Nat.sub_0_r in N.
    split; [exact L|]. split; [exact N|]. split; assumption.
  Qed.

  (** ** The start of a stream is not refused

      Any calls, with any pieces and any room, from the start.  If the
      bytes given, with some bytes after them, are a stream of
      Milestone 2, then no call has refused: the last has not, and no
      call before it has passed over a copy from too far back.  So when
      a call refuses, the bytes given so far are the start of no
      stream. *)
  Lemma calls_on_way : forall calls s held stop' s' rest,
    room_calls how r s held calls stop' s' rest ->
    forall future final,
      passed_far s = false ->
      whole future ->
      to_end how (place_of s) (all_data s)
        (held ++ bits_of_bytes (concat (map fst calls)) ++ future) final ->
      stop' <> RRefused /\ passed_far s' = false.
  Proof.
    induction 1 as [s held piece room stop' s' rest room' C
                   |s held piece room calls stop1 s1 rest1 room1 stop' s'
                      rest N C Calls IH];
      intros future final F W T.
    - cbn [map fst concat] in T. rewrite app_nil_r, app_assoc in T.
      destruct (call_on_way s held piece room future final F (conj W T))
        as [stop2 [s2 [held2 [room2 [C2 [St [_ [F2 _]]]]]]]].
      rewrite C in C2. inversion C2; subst.
      split; [|exact F2].
      destruct St as [-> | [[-> _] | [-> _]]]; discriminate.
    - cbn [map fst concat] in T.
      rewrite bits_of_bytes_app, <- app_assoc, app_assoc in T.
      assert (W1 : whole (bits_of_bytes (concat (map fst calls)) ++ future))
        by (apply whole_app; [apply whole_bytes | exact W]).
      destruct (call_on_way s held piece room _ final F (conj W1 T))
        as [stop2 [s2 [held2 [room2 [C2 [_ [_ [F2 [[_ T2] _]]]]]]]]].
      rewrite C in C2. inversion C2; subst.
      exact (IH future final F2 W T2).
  Qed.

  Theorem stream_start_not_refused calls stop' s' rest more data used :
    room_calls how r room_start [] calls stop' s' rest ->
    inflate_as how (concat (map fst calls) ++ more) = Decoded data used ->
    stop' <> RRefused /\ passed_far s' = false.
  Proof.
    intros Calls H.
    assert (Hb : forallb is_byteb (concat (map fst calls) ++ more) = true).
    { unfold inflate_as in H.
      destruct (forallb is_byteb (concat (map fst calls) ++ more));
        [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite H in W. destruct W as [rest0 [[R St] _]].
    apply (reads_to_end_z how) in R; [|reflexivity].
    rewrite bits_of_bytes_app in R.
    apply (calls_on_way calls room_start [] stop' s' rest Calls
             (bits_of_bytes more) data eq_refl (whole_bytes more)).
    split; [exact Logic.I | exists rest0; exact R].
  Qed.
End Pieces.

(** For the two readings of the project. *)
Definition rfc_stream_start_not_refused :=
  stream_start_not_refused rfc_checks rfc_1951 rfc_checks_follow
    rfc_unambiguous.
Definition zlib_stream_start_not_refused :=
  stream_start_not_refused zlib_checks zlib_1_4 zlib_checks_follow
    zlib_unambiguous.
Definition rfc_stream_in_pieces_comes_to_end :=
  stream_in_pieces_comes_to_end rfc_checks rfc_1951 rfc_checks_follow
    rfc_unambiguous.
Definition zlib_stream_in_pieces_comes_to_end :=
  stream_in_pieces_comes_to_end zlib_checks zlib_1_4 zlib_checks_follow
    zlib_unambiguous.
