(** * A call that has the rest of the data in hand, and room for it

    For the clauses of "what is always done" that say a call goes as
    far as it can: 13, 16, 21 and 22 of the draft obligations.

    What step 4 proves of this kind is of a caller's loop from the
    start of a stream.  Here it is of one call, from wherever the calls
    before left the stream. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces Fast
  FastRoom Call CallEnd ZCall ZCallOne Needs CallTook CallRefuse CallEnds
  CallSettles WholeFacts WholeHeader.
Import ListNotations.

Lemma firstn_4_app (t X : list Z) : length t = 4 -> firstn 4 (t ++ X) = t.
Proof.
  intro L. rewrite firstn_app, L, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite <- L. apply firstn_all.
Qed.

Section End.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable exact : bool.

  Local Abbreviation reads := (Resume.reads ended (item how)).
  Local Abbreviation call := (call_slow how as_zlib exact).

  (** In a stored block there is data still to come. *)
  Lemma data_to_come last todo out bits final :
    to_end how (Data last todo) out bits final -> length out < length final.
  Proof.
    intro TE.
    destruct (to_end_step how rd Hfollows Hun _ _ _ _ TE eq_refl)
      as [p1 [d1 [b1 [I [_ TE1]]]]].
    apply item_z_ok in I. cbn [item] in I.
    destruct todo as [|todo']; [discriminate|].
    destruct (read_number 8 bits) as [[b bits1]| |]; cbn [bind] in I;
      try discriminate.
    inversion I; subst.
    pose proof (to_end_within how _ _ _ _ TE1) as W.
    rewrite length_app in W. cbn [length] in W. lia.
  Qed.

  (** **One call of the function for the data, given the rest of a
      Deflate stream and room for the rest of its data: it ends the
      stream, with all its data written.**  With zlib's rules, and
      whatever the room: a call with no room at all reads on to the end
      if no data is left to write. *)
  Theorem shaped_to_end c Tb U room data used :
    took2 how c Tb ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    length data <= length (data_s c) + room ->
    exists c' taken room',
      call c U room = Some (RDone, c', taken, room') /\
      data_s c' = data /\ used = length Tb + taken /\ taken <= length U.
  Proof.
    destruct c as [[k held] failed]. intros [Tk Dm] D Rm.
    assert (Far : passed_far k = false).
    { destruct (passed_far k) eqn:F; [|reflexivity]. exfalso.
      exact (Dm eq_refl U data used D). }
    pose proof Tk as Tk0.
    destruct Tk as [Ef [F Tk]]. subst failed.
    destruct (Tk Far) as [R _].
    assert (Hb : forallb is_byteb (Tb ++ U) = true).
    { unfold inflate_as in D.
      destruct (forallb is_byteb (Tb ++ U)); [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite D in W. destruct W as [rest0 [[R0 St] _]]. cbn [stopped] in St.
    rewrite bits_of_bytes_app in R0.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes U) Logic.I
                  (whole_bytes U) R) as R'.
    assert (G : good (place_of k, all_data k))
      by exact (reads_good good ended (item how)
                  (item_good how rd Hfollows Hun) (Block, []) _ _ _
                  Logic.I R).
    assert (X : reads (place_of k, all_data k) (held ++ bits_of_bytes U)
                  (End, data) rest0).
    { destruct (reads_either _ _ _ _ _ _ _ _ R' R0) as [X|X]; [exact X|].
      inversion X as [|? ? sa ba ? ? En' It' R2]; subst.
      - constructor.
      - rewrite St in En'. discriminate. }
    apply (reads_to_end_z how) in X; [|exact St].
    assert (OW : on_way how (place_of k) (all_data k)
                   (held ++ bits_of_bytes U) [] data).
    { split; [reflexivity|]. rewrite app_nil_r.
      split; [exact G | now exists rest0]. }
    destruct (call_on_way how rd Hfollows Hun as_zlib k held U room [] data
                Far OW)
      as [stop' [s' [held' [room' [Un [St' [Dn [Far' [OW' [Len _]]]]]]]]]].
    cbn [data_s] in Rm.
    assert (Sd : stop' = RDone).
    { destruct St' as [E|[[E Z0]|[_ E]]]; [exact E| |exfalso; now apply E].
      exfalso. subst stop' room'.
      pose proof (to_end_within how _ _ _ _ (proj2 OW')) as In.
      unfold all_data in In. rewrite length_app in In.
      destruct (room_call_full _ _ _ _ _ _ _ _ Un) as [P|[P|[P _]]].
      - destruct (pending s'); [now apply P | cbn [length] in In; lia].
      - congruence.
      - destruct OW' as [_ TE]. rewrite app_nil_r in TE.
        revert TE P. destruct (place_of s'); intros TE P;
          try discriminate P.
        pose proof (data_to_come _ _ _ _ _ TE) as Lt.
        unfold all_data in Lt. rewrite length_app in Lt. lia. }
    subst stop'. destruct (Dn eq_refl) as [Wf Pe].
    assert (E : exists c' tk,
               call (k, held, false) U room = Some (RDone, c', tk, room') /\
               data_s c' = data).
    { unfold call_slow, shaped_call. rewrite Un. cbv zeta.
      eexists _, _. split; [reflexivity|]. cbn [data_s]. exact Wf. }
    destruct E as [c' [tk [E Ed]]].
    pose proof (takes_what_it_was_given _ _ _ _ _ _ _ _ _ _ E) as Tl.
    pose proof (took_end how rd Hfollows Hcovers Hun as_zlib exact _ _ _ _ _
                  _ _ Tk0 E) as En.
    specialize (En (skipn tk U)).
    rewrite <- app_assoc, firstn_skipn in En. specialize (En Hb).
    rewrite D in En. injection En as Ed' Eu.
    rewrite length_app, length_firstn, (Nat.min_l _ _ Tl) in Eu.
    exists c', tk, room'.
    split; [exact E|]. split; [exact Ed|]. split; [exact Eu | exact Tl].
  Qed.

  Lemma head_part_two c got given room cmf flg :
    got ++ firstn (2 - length got) given = [cmf; flg] ->
    head_part call data_s c got given room
    = if header_ok cmf flg then
        if fdict_set flg
        then id_part c [] (skipn (length (firstn (2 - length got) given)) given)
               room (length (firstn (2 - length got) given))
        else data_part call data_s c
               (skipn (length (firstn (2 - length got) given)) given)
               room (length (firstn (2 - length got) given))
      else Some (ZRefused, (ZBad, c),
                 length (firstn (2 - length got) given), room).
  Proof. intro Eg. unfold head_part, fill. rewrite Eg. reflexivity. Qed.

  (** **One call of the zlib stream's function, with all the Deflate
      data in hand and room for the rest of its data:** the data part
      is done with all the data written, and what is left of the call
      is the check value.  From any place the calls can have left the
      stream that is not final. *)
  Theorem data_in_hand p c given room T cmf flg compressed rest data :
    at_place data_s how (took2 how) (p, c) T ->
    ZCall.settled p = None -> (forall got, p <> ZId got) ->
    T ++ given = cmf :: flg :: compressed ++ rest ->
    header_ok cmf flg = true -> fdict_set flg = false ->
    deflate_as rd compressed data -> all_bytes rest ->
    length data <= length (data_s c) + room ->
    exists c' got tk room',
      wrapped_call call data_s (p, c) given room
      = check_part data_s c' got (skipn tk given) room' tk /\
      data_s c' = data /\
      T ++ firstn tk given = cmf :: flg :: compressed ++ got /\
      length got < 4 /\ tk <= length given.
  Proof.
    intros P Se NId Eb Ho Fd Df Br Rm.
    pose proof (inflate_as_complete how rd compressed data rest Hcovers Hun
                  Df Br) as D.
    unfold at_place in P. cbn [fst snd] in P.
    destruct p as [got|got|id| |got| |]; cbn [ZCall.settled] in Se;
      try discriminate Se.
    - destruct P as [-> [Lg Tk]]. cbn [wrapped_call].
      assert (Eg : got ++ firstn (2 - length got) given = [cmf; flg]).
      { apply (f_equal (firstn 2)) in Eb. rewrite firstn_app in Eb.
        rewrite (firstn_all2 (n := 2) got) in Eb by lia. exact Eb. }
      assert (En : length (firstn (2 - length got) given) = 2 - length got).
      { pose proof (f_equal (@length Z) Eg) as Le. rewrite length_app in Le.
        cbn [length] in Le. lia. }
      assert (Es : skipn (2 - length got) given = compressed ++ rest).
      { rewrite <- (firstn_skipn (2 - length got) given) in Eb.
        rewrite app_assoc, Eg in Eb. cbn [app] in Eb.
        exact (proj2 (proj2 (two_then _ _ _ _ _ _ Eb))). }
      rewrite (head_part_two _ _ _ _ _ _ Eg), Ho, Fd, En.
      assert (D' : inflate_as how ([] ++ skipn (2 - length got) given)
                   = Decoded data (length compressed))
        by (cbn [app]; rewrite Es; exact D).
      destruct (shaped_to_end c [] _ room data _ Tk D' Rm)
        as [c' [tk [room' [E [Ed [Eu Tl]]]]]].
      cbn [length Nat.add] in Eu.
      exists c', [], (2 - length got + tk), room'.
      split.
      { unfold data_part. rewrite E, skipn_skipn, (Nat.add_comm tk).
        reflexivity. }
      split; [exact Ed|]. rewrite length_skipn in Tl.
      pose proof En as En'. rewrite length_firstn in En'.
      split; [|split; [cbn; lia | lia]].
      rewrite firstn_plus, app_assoc, Eg, Es, app_nil_r, <- Eu.
      rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
      reflexivity.
    - now contradiction (NId got).
    - destruct P as [cmf0 [flg0 [Tb [-> [Ho0 [Fd0 Tk]]]]]]. cbn [app] in Eb.
      destruct (two_then _ _ _ _ _ _ Eb) as [-> [-> Es]].
      cbn [wrapped_call].
      assert (D' : inflate_as how (Tb ++ given)
                   = Decoded data (length compressed))
        by (rewrite Es; exact D).
      destruct (shaped_to_end c Tb given room data _ Tk D' Rm)
        as [c' [tk [room' [E [Ed [Eu Tl]]]]]].
      exists c', [], tk, room'.
      split; [unfold data_part; rewrite E; reflexivity|].
      split; [exact Ed|]. split; [|split; [cbn; lia | exact Tl]].
      rewrite app_nil_r. cbn [app]. f_equal. f_equal.
      destruct (app_same_length (Tb ++ firstn tk given) (skipn tk given)
                  compressed rest) as [A _];
        [rewrite length_app, length_firstn; lia
        |rewrite <- app_assoc, firstn_skipn; exact Es
        |exact A].
    - destruct P as [cmf0 [flg0 [Tb [-> [Ho0 [Fd0 [Lg En]]]]]]].
      cbn [app] in Eb. rewrite <- app_assoc in Eb.
      destruct (two_then _ _ _ _ _ _ Eb) as [-> [-> Es]].
      assert (Hb : forallb is_byteb (Tb ++ got ++ given) = true).
      { rewrite Es. unfold inflate_as in D.
        destruct (forallb is_byteb (compressed ++ rest));
          [reflexivity | discriminate]. }
      pose proof (En (got ++ given) Hb) as D2. rewrite Es, D in D2.
      injection D2 as Ed Eu.
      destruct (app_same_length Tb (got ++ given) compressed rest
                  (eq_sym Eu) Es) as [-> Er].
      cbn [wrapped_call]. exists c, got, 0, room.
      split; [reflexivity|]. split; [now symmetry|].
      split; [|split; [exact Lg | lia]].
      cbn [firstn]. now rewrite app_nil_r.
  Qed.

  Lemma check_part_eq (c : shaped (K := kept_state)) got G room before :
    check_part data_s c got G room before
    = if length (got ++ firstn (4 - length got) G) <? 4
      then Some (ZWants, (ZCheck (got ++ firstn (4 - length got) G), c),
                 before + length (firstn (4 - length got) G), room)
      else if (msb_first (got ++ firstn (4 - length got) G)
               =? update 1 (data_s c))%Z
           then Some (ZDone, (ZEnd, c),
                      before + length (firstn (4 - length got) G), room)
           else Some (ZRefused, (ZBad, c),
                      before + length (firstn (4 - length got) G), room).
  Proof. reflexivity. Qed.

  (** What a call does with the check value, as far as it is in hand.
      [rest] is what the bytes in hand hold after the Deflate data.
      With fewer than four bytes the call takes all it was given and
      waits.  With four it ends the stream or refuses, and has taken up
      to the fourth. *)
  Definition in_hand_outcome (p : zplace) (c : shaped (K := kept_state))
      (given : list Z) (room : nat) (T : list Z) (cmf flg : Z)
      (compressed rest data : list Z) : Prop :=
    (length rest < 4 /\
     exists c' room',
       wrapped_call call data_s (p, c) given room
       = Some (ZWants, (ZCheck rest, c'), length given, room') /\
       data_s c' = data)
    \/
    (4 <= length rest /\ msb_first (firstn 4 rest) = update 1 data /\
     exists c' tk room',
       wrapped_call call data_s (p, c) given room
       = Some (ZDone, (ZEnd, c'), tk, room') /\
       data_s c' = data /\
       T ++ firstn tk given = cmf :: flg :: compressed ++ firstn 4 rest)
    \/
    (4 <= length rest /\ msb_first (firstn 4 rest) <> update 1 data /\
     exists c' tk room',
       wrapped_call call data_s (p, c) given room
       = Some (ZRefused, (ZBad, c'), tk, room') /\
       data_s c' = data /\
       T ++ firstn tk given = cmf :: flg :: compressed ++ firstn 4 rest).

  (** **And the check value.** *)
  Theorem check_in_hand p c given room T cmf flg compressed rest data :
    at_place data_s how (took2 how) (p, c) T ->
    ZCall.settled p = None -> (forall got, p <> ZId got) ->
    T ++ given = cmf :: flg :: compressed ++ rest ->
    header_ok cmf flg = true -> fdict_set flg = false ->
    deflate_as rd compressed data -> all_bytes rest ->
    length data <= length (data_s c) + room ->
    in_hand_outcome p c given room T cmf flg compressed rest data.
  Proof.
    intros P Se NId Eb Ho Fd Df Br Rm. unfold in_hand_outcome.
    destruct (data_in_hand _ _ _ _ _ _ _ _ _ _ P Se NId Eb Ho Fd Df Br Rm)
      as [c' [got [tk [room' [E [Ed [Et [Lg Tl]]]]]]]].
    assert (Er : got ++ skipn tk given = rest).
    { rewrite <- (firstn_skipn tk given) in Eb.
      rewrite app_assoc, Et in Eb. cbn [app] in Eb.
      destruct (two_then _ _ _ _ _ _ Eb) as [_ [_ Eb']].
      rewrite <- app_assoc in Eb'. exact (app_inv_head _ _ _ Eb'). }
    assert (Lr : length rest = length got + (length given - tk)).
    { rewrite <- Er, length_app, length_skipn. reflexivity. }
    assert (F4 : got ++ firstn (4 - length got) (skipn tk given)
                 = firstn 4 rest).
    { rewrite <- Er, firstn_app.
      rewrite (firstn_all2 (n := 4) got) by lia. reflexivity. }
    assert (Ln : length (firstn (4 - length got) (skipn tk given))
                 = Nat.min (4 - length got) (length given - tk)).
    { rewrite length_firstn, length_skipn. reflexivity. }
    assert (Tk4 : 4 <= length rest ->
              T ++ firstn (tk + length (firstn (4 - length got)
                                          (skipn tk given))) given
              = cmf :: flg :: compressed ++ firstn 4 rest).
    { intros _. rewrite firstn_plus, app_assoc, Et, firstn_len.
      cbn [app]. rewrite <- app_assoc, F4. reflexivity. }
    rewrite E, check_part_eq, F4, Ed.
    destruct (length (firstn 4 rest) <? 4) eqn:L.
    - apply Nat.ltb_lt in L. rewrite length_firstn in L.
      left. split; [lia|]. exists c', room'.
      rewrite (firstn_all2 (n := 4) rest) by lia.
      replace (tk + length (firstn (4 - length got) (skipn tk given)))
        with (length given) by lia.
      split; [reflexivity | exact Ed].
    - apply Nat.ltb_ge in L. rewrite length_firstn in L.
      assert (L4 : 4 <= length rest) by lia.
      destruct (msb_first (firstn 4 rest) =? update 1 data)%Z eqn:Q.
      + apply Z.eqb_eq in Q. right. left.
        split; [exact L4|]. split; [exact Q|].
        eexists c', _, room'. split; [reflexivity|].
        split; [exact Ed | exact (Tk4 L4)].
      + apply Z.eqb_neq in Q. right. right.
        split; [exact L4|]. split; [exact Q|].
        eexists c', _, room'. split; [reflexivity|].
        split; [exact Ed | exact (Tk4 L4)].
  Qed.

  (** **Draining.**  When all the Deflate data has been taken and some
      of it is not yet written, a call with room writes something. *)
  Theorem drains p c given room T cmf flg compressed after data stop
      (w' : wrapped (C := shaped (K := kept_state))) taken room' :
    at_place data_s how (took2 how) (p, c) T ->
    ZCall.settled p = None -> (forall got, p <> ZId got) ->
    T = cmf :: flg :: compressed ++ after ->
    deflate_as rd compressed data -> all_bytes (after ++ given) ->
    data_s c <> data -> 0 < room ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    data_s (snd w') <> data_s c.
  Proof.
    intros P Se NId Et Df Ba Nw Pos H.
    pose proof (inflate_as_complete how rd compressed data (after ++ given)
                  Hcovers Hun Df Ba) as D.
    unfold at_place in P. cbn [fst snd] in P.
    destruct p as [got|got|id| |got| |]; cbn [ZCall.settled] in Se;
      try discriminate Se.
    - exfalso. destruct P as [E0 [Lg _]]. rewrite <- E0, Et in Lg.
      cbn [length] in Lg. lia.
    - now contradiction (NId got).
    - destruct P as [cmf0 [flg0 [Tb [E0 [_ [_ Tk]]]]]]. rewrite Et in E0.
      destruct (two_then _ _ _ _ _ _ E0) as [_ [_ Etb]]. subst Tb.
      assert (D' : inflate_as how ((compressed ++ after) ++ given)
                   = Decoded data (length compressed))
        by (rewrite <- app_assoc; exact D).
      assert (Hb : forallb is_byteb ((compressed ++ after) ++ given) = true).
      { unfold inflate_as in D'.
        destruct (forallb is_byteb ((compressed ++ after) ++ given));
          [reflexivity | discriminate]. }
      assert (Far : not_far c).
      { pose proof (proj2 Tk) as Dm. destruct c as [[k held] failed].
        cbn [not_far]. destruct (passed_far k) eqn:F; [|reflexivity].
        exfalso. exact (Dm eq_refl given data _ D'). }
      destruct (shaped_on_way how rd Hfollows Hun as_zlib exact c _ given room
                  data _ (proj1 Tk) Far D' Pos)
        as [st [c' [tk [rm [Ec [St [_ [Gr Le]]]]]]]].
      cbn [wrapped_call] in H. unfold data_part in H. rewrite Ec in H.
      destruct St as [->| ->].
      + pose proof (took_end how rd Hfollows Hcovers Hun as_zlib exact _ _ _
                      _ _ _ _ (proj1 Tk) Ec) as En.
        specialize (En (skipn tk given)).
        rewrite <- app_assoc, firstn_skipn in En. specialize (En Hb).
        rewrite D' in En. injection En as Ed _.
        rewrite check_part_eq in H.
        assert (Sw : snd w' = c').
        { destruct (length ([] ++ firstn (4 - length []) (skipn tk given))
                    <? 4);
            [|destruct (msb_first
                          ([] ++ firstn (4 - length []) (skipn tk given))
                        =? update 1 (data_s c'))%Z];
            injection H as _ <- _ _; reflexivity. }
        rewrite Sw, <- Ed. intro X. apply Nw. now symmetry.
      + injection H as _ <- _ _. cbn [snd]. pose proof (Gr eq_refl) as Lt.
        intro X. rewrite X in Lt. lia.
    - exfalso. destruct P as [cmf0 [flg0 [Tb [E0 [_ [_ [Lg En]]]]]]].
      rewrite Et in E0. destruct (two_then _ _ _ _ _ _ E0) as [_ [_ Etb]].
      apply Forall_app in Ba. destruct Ba as [Ba _].
      pose proof (inflate_as_complete how rd compressed data after Hcovers Hun
                    Df Ba) as D0.
      assert (Hb : forallb is_byteb (Tb ++ got) = true).
      { rewrite <- Etb. unfold inflate_as in D0.
        destruct (forallb is_byteb (compressed ++ after));
          [reflexivity | discriminate]. }
      pose proof (En got Hb) as D2. rewrite <- Etb, D0 in D2.
      injection D2 as Ed _. apply Nw. now symmetry.
  Qed.
End End.
