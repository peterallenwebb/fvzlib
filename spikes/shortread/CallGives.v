(** * A stream given in parts comes to its end, in the decided shape

    [CallEnds.v] is about a caller that gives all it has at every
    call.  **Here the caller gives part of what it has:** at each call
    some of the bytes it has not yet given, at least one, and room for
    at least one byte.  After the call it keeps the bytes the call did
    not take and gives them first at the next.  That is the caller of
    the design's obligation 14.

    Given a zlib stream of [N] bytes with [M] bytes of data, with any
    bytes after it, the loop ends with a call that says the stream has
    ended, within [N + M + 1] calls.  The data written is the stream's,
    and the bytes left with the caller are exactly those after the
    stream.

    Every call that does not end the stream takes a byte or writes
    one.  That a call takes no byte past the end of the stream is
    [took_within].  Nothing here is trusted text, and nothing here is
    about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces
  Fast FastRoom Call CallEnd ZCall ZCallOne Needs CallTook CallEnds.
Import ListNotations.

Lemma skipn_length_app {A} (a b : list A) : skipn (length a) (a ++ b) = b.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Lemma firstn_length_app {A} (a b : list A) : firstn (length a) (a ++ b) = a.
Proof.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
  apply app_nil_r.
Qed.

(** ** The caller's loop *)

Section Loop.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  (** [gives] says, for each call, how many bytes the caller gives of
      those it has, and the room.  It bounds the calls.  [U] is the
      bytes the caller has.  After a call that stops for want of room
      or of input, the caller has what that call did not take.  A call
      that refuses, asks for a dictionary or does not answer ends the
      loop with nothing. *)
  Fixpoint zgives (gives : list (nat * nat)) (w : wrapped (C := C))
      (U : list Z) : option (nat * wrapped (C := C) * list Z) :=
    match gives with
    | [] => None
    | (g, room) :: gives' =>
        match wrapped_call call data_of w (firstn g U) room with
        | Some (ZDone, w', taken, _) => Some (1, w', skipn taken U)
        | Some (ZFull, w', taken, _) | Some (ZWants, w', taken, _) =>
            match zgives gives' w' (skipn taken U) with
            | Some (n, w2, U2) => Some (S n, w2, U2)
            | None => None
            end
        | _ => None
        end
    end.
End Loop.

Section Gives.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation reads := (Resume.reads ended (item how)).
  Local Abbreviation call := (call_slow how r exact).

  (** From what was taken, the decoder of [Items.v] reads on to the end
      of the stream that the bytes taken and the bytes to come make. *)
  Lemma took_reads_on k held Tb U data used :
    took how (k, held, false) Tb -> passed_far k = false ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    good (place_of k, all_data k) /\
    exists rest0,
      reads (place_of k, all_data k) (held ++ bits_of_bytes U) (End, data)
        rest0 /\
      used = length (Tb ++ U) - length rest0 / 8.
  Proof.
    intros [_ [F Tk]] Far D. destruct (Tk Far) as [R _].
    assert (Hb : forallb is_byteb (Tb ++ U) = true).
    { unfold inflate_as in D.
      destruct (forallb is_byteb (Tb ++ U)); [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite D in W. destruct W as [rest0 [[R0 St] Eu]]. cbn [stopped] in St.
    rewrite bits_of_bytes_app in R0.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes U) Logic.I
                  (whole_bytes U) R) as R'.
    assert (G : good (place_of k, all_data k))
      by exact (reads_good good ended (item how)
                  (item_good how rd Hfollows Hun) (Block, []) _ _ _
                  Logic.I R).
    split; [exact G|]. exists rest0. split; [|exact Eu].
    destruct (reads_either _ _ _ _ _ _ _ _ R' R0) as [X|X]; [exact X|].
    inversion X as [|? ? sa ba ? ? En' It' R2]; subst.
    - constructor.
    - rewrite St in En'. discriminate.
  Qed.

  (** **No byte past the end of the stream is taken.**  While the
      stream has not ended, the bytes taken are within those the
      Milestone 2 decoder uses. *)
  Lemma took_within c Tb U data used :
    took how c Tb -> not_far c ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    length Tb <= used.
  Proof.
    destruct c as [[k held] failed]. intros Tk Far D. cbn [not_far] in Far.
    pose proof Tk as Tk0. destruct Tk as [Ef [F Tk]]. subst failed.
    destruct (Tk Far) as [_ Ti].
    destruct (took_reads_on k held Tb U data used Tk0 Far D)
      as [G [rest0 [X Eu]]].
    rewrite length_app in Eu.
    pose proof (Nat.div_mod_eq (length rest0) 8) as Dm.
    pose proof (Nat.mod_upper_bound (length rest0) 8 ltac:(lia)) as Mb.
    destruct Ti as [Ti|[Pe Sh]].
    - pose proof (reads_le how rd Hfollows Hun _ _ _ _ G X) as L.
      rewrite length_app, length_bits_of_bytes in L. lia.
    - assert (Ea : all_data k = written k)
        by (unfold all_data; rewrite Pe; apply app_nil_r).
      rewrite Ea in G, X.
      assert (St : exists s1 b1,
                 item how (place_of k, written k)
                   (held ++ bits_of_bytes U) = Ok (s1, b1) /\
                 reads s1 b1 (End, data) rest0).
      { remember (place_of k, written k) as s eqn:Es.
        remember (End, data) as e eqn:Ee.
        destruct X as [s b|s b s1 b1 s2 b2 En' It R2].
        - exfalso. rewrite Ee in Sh. cbn [item_z item] in Sh.
          discriminate Sh.
        - exists s1, b1. split; assumption. }
      destruct St as [s1 [b1 [It R2]]].
      pose proof (item_kept how (place_of k, written k) held
                    (bits_of_bytes U) G (whole_bytes U)) as K.
      destruct (item how (place_of k, written k) held)
        as [[s1' r1']| |] eqn:E; cbn [kept] in K.
      + exfalso. exact (item_z_not_short how _ _ _ E Sh).
      + pose proof (item_needs how rd Hfollows Hcovers _ held
                      (bits_of_bytes U) G (whole_bytes U) E _ _ It) as Ln.
        pose proof (item_good how rd Hfollows Hun _ _ _ _ G It) as G1.
        pose proof (reads_le how rd Hfollows Hun _ _ _ _ G1 R2) as L.
        rewrite length_bits_of_bytes in Ln. lia.
      + rewrite K in It. discriminate.
  Qed.

  (** One call of the function for the data, given [G] of the bytes
      [G ++ R] that the caller has: it ends the stream, or stops for
      want of room having written more, or wants input, with bytes
      still to give. *)
  Lemma shaped_on_way_part c Tb G R room data used :
    took how c Tb -> not_far c ->
    inflate_as how (Tb ++ G ++ R) = Decoded data used ->
    0 < room ->
    exists stop c' taken room',
      call c G room = Some (stop, c', taken, room') /\
      (stop = RDone \/ stop = RFull \/ (stop = RWants /\ R <> [])) /\
      not_far c' /\
      (stop = RFull -> length (data_s c) < length (data_s c')) /\
      length (data_s c) <= length (data_s c') /\
      length (data_s c') <= length data.
  Proof.
    destruct c as [[k held] failed]. intros Tk Far D Pos.
    pose proof Tk as Tk0. destruct Tk as [Ef _]. subst failed.
    cbn [not_far] in Far.
    destruct (took_reads_on k held Tb (G ++ R) data used Tk0 Far D)
      as [Gd [rest0 [X _]]].
    apply (reads_to_end_z how) in X; [|reflexivity].
    rewrite bits_of_bytes_app, app_assoc in X.
    assert (OW : on_way how (place_of k) (all_data k)
                   (held ++ bits_of_bytes G) (bits_of_bytes R) data).
    { split; [apply whole_bytes|]. split; [exact Gd | now exists rest0]. }
    destruct (call_on_way how rd Hfollows Hun r k held G room _ data Far OW)
      as [stop' [s' [held' [room' [Un [St' [_ [Far' [OW' [Len Rm]]]]]]]]]].
    pose proof (to_end_within how _ _ _ _ (proj2 OW')) as In.
    unfold all_data in In. rewrite length_app in In.
    unfold call_slow, shaped_call. rewrite Un. cbv zeta.
    destruct St' as [->|[[-> ->]|[-> NE]]].
    - eexists RDone, _, _, _. split; [reflexivity|].
      split; [now left|]. split; [exact Far'|].
      split; [discriminate|]. cbn [data_s]. lia.
    - eexists RFull, _, _, _. split; [reflexivity|].
      split; [right; now left|]. split; [exact Far'|].
      split; [intros _; cbn [data_s]; lia|]. cbn [data_s]. lia.
    - eexists RWants, _, _, _. split; [reflexivity|].
      split; [right; right; split; [reflexivity|]|].
      { intro E. apply NE. now rewrite E. }
      split; [exact Far'|].
      split; [discriminate|]. cbn [data_s]. lia.
  Qed.

  (** ** One stream *)

  Section Stream.
    Variables cmf flg : Z.
    Variable rest data : list Z.
    Variable used0 : nat.
    Hypothesis Hh : header_ok cmf flg = true.
    Hypothesis Hd : fdict_set flg = false.
    Hypothesis D : inflate_as how rest = Decoded data used0.
    Hypothesis L4 : 4 <= length (skipn used0 rest).
    Hypothesis Ck :
      msb_first (firstn 4 (skipn used0 rest)) = update 1 data.

    (** What holds between calls: where the wrapper is, and the bytes
        [U] the caller has. *)
    Definition inv (w : wrapped (C := shaped (K := kept_state)))
        (U : list Z) : Prop :=
      let '(p, c) := w in
      match p with
      | ZHead got =>
          c = shaped_start /\ got ++ U = cmf :: flg :: rest /\
          length got < 2
      | ZBody => exists Tb, took how c Tb /\ not_far c /\ Tb ++ U = rest
      | ZCheck got =>
          data_s c = data /\ got ++ U = skipn used0 rest /\ length got < 4
      | _ => False
      end.

    (** What is left to do: the bytes of the stream still with the
        caller, and the data not yet written. *)
    Definition left (w : wrapped (C := shaped (K := kept_state)))
        (U : list Z) : nat :=
      let '(p, c) := w in
      match p with
      | ZHead got => (2 - length got) + used0 + 4 + length data
      | ZBody =>
          (used0 + length U - length rest) + 4
          + (length data - length (data_s c))
      | ZCheck got => 4 - length got
      | _ => 0
      end.

    (** The check value, read from [G] of the bytes [G ++ R]. *)
    Lemma check_step c got G R room before :
      data_s c = data -> got ++ G ++ R = skipn used0 rest ->
      length got < 4 ->
      (exists n,
         check_part data_s c got G room before
         = Some (ZDone, (ZEnd, c), before + n, room) /\
         n <= length G /\ skipn n (G ++ R) = skipn (used0 + 4) rest)
      \/
      (check_part data_s c got G room before
       = Some (ZWants, (ZCheck (got ++ G), c), before + length G, room) /\
       length (got ++ G) < 4).
    Proof.
      intros Ed E Lg. unfold check_part, fill.
      set (now := firstn (4 - length got) G).
      assert (Ln : length now = Nat.min (4 - length got) (length G))
        by (unfold now; apply length_firstn).
      destruct (length (got ++ now) <? 4) eqn:Lt.
      - right. apply Nat.ltb_lt in Lt. rewrite length_app in Lt.
        assert (En : now = G)
          by (unfold now; apply firstn_all2; lia).
        rewrite En. split; [reflexivity|]. rewrite length_app. lia.
      - left. apply Nat.ltb_ge in Lt. rewrite length_app in Lt.
        assert (L : length (got ++ now) = 4) by (rewrite length_app; lia).
        assert (Sp : got ++ G ++ R
                     = (got ++ now) ++ skipn (4 - length got) G ++ R).
        { rewrite <- app_assoc, (app_assoc now). unfold now.
          now rewrite firstn_skipn. }
        assert (F4 : firstn 4 (skipn used0 rest) = got ++ now).
        { rewrite <- E, Sp, <- L. apply firstn_length_app. }
        rewrite <- F4, Ck, Ed, Z.eqb_refl.
        exists (length now). split; [reflexivity|]. split; [lia|].
        replace (used0 + 4) with (4 + used0) by lia.
        rewrite <- skipn_skipn, <- E, Sp.
        rewrite <- L at 1. rewrite skipn_length_app.
        rewrite <- (firstn_skipn (4 - length got) G) at 1.
        fold now. rewrite <- app_assoc. apply skipn_length_app.
    Qed.

    (** The data, read from [G] of the bytes [G ++ R]: the stream ends
        in this call, or what is left to do is no more, and is less
        when a byte was given. *)
    Lemma body_step c Tb G R room before :
      took how c Tb -> not_far c -> Tb ++ G ++ R = rest -> 0 < room ->
      (exists c' n room',
         data_part call data_s c G room before
         = Some (ZDone, (ZEnd, c'), before + n, room') /\
         n <= length G /\ skipn n (G ++ R) = skipn (used0 + 4) rest /\
         data_s c' = data)
      \/
      (exists stop w' n room',
         data_part call data_s c G room before
         = Some (stop, w', before + n, room') /\
         (stop = ZFull \/ stop = ZWants) /\ n <= length G /\
         inv w' (skipn n (G ++ R)) /\
         left w' (skipn n (G ++ R)) <= left (ZBody, c) (G ++ R) /\
         (G <> [] ->
          left w' (skipn n (G ++ R)) < left (ZBody, c) (G ++ R))).
    Proof.
      intros Tk Far E Pos.
      assert (D' : inflate_as how (Tb ++ G ++ R) = Decoded data used0)
        by (now rewrite E).
      destruct (shaped_on_way_part c Tb G R room data used0 Tk Far D' Pos)
        as [stop [c' [tk [room' [Ec [St [Far' [Gr [Mo Le]]]]]]]]].
      pose proof (takes_what_it_was_given _ _ _ _ _ _ _ _ _ _ Ec) as Tl.
      assert (Sp : (Tb ++ firstn tk G) ++ skipn tk G ++ R = rest).
      { rewrite <- E, <- app_assoc. f_equal.
        now rewrite app_assoc, firstn_skipn. }
      assert (Lt : length (Tb ++ firstn tk G) = length Tb + tk)
        by (rewrite length_app, length_firstn; lia).
      assert (Sk : skipn tk (G ++ R) = skipn tk G ++ R).
      { rewrite skipn_app. replace (tk - length G) with 0 by lia.
        reflexivity. }
      assert (Lr : length rest = length Tb + length G + length R)
        by (rewrite <- E, !length_app; lia).
      assert (Hb : forallb is_byteb rest = true).
      { unfold inflate_as in D.
        destruct (forallb is_byteb rest); [reflexivity | discriminate]. }
      unfold data_part. rewrite Ec.
      destruct St as [->|[->|[-> NE]]].
      - (* The Deflate data ends in this call. *)
        pose proof (took_end how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _ _
                      Tk Ec) as En.
        specialize (En (skipn tk G ++ R)). rewrite Sp in En.
        specialize (En Hb). rewrite D in En. inversion En as [[Ed Eu]].
        assert (Es : [] ++ skipn tk G ++ R = skipn used0 rest).
        { rewrite Eu, <- Sp. cbn [app]. symmetry. apply skipn_length_app. }
        destruct (check_step c' [] (skipn tk G) R room' (before + tk)
                    (eq_sym Ed) Es ltac:(cbn; lia))
          as [[n [Ech [Ln En']]]|[Ech Ln]]; rewrite Ech.
        + left. exists c', (tk + n), room'.
          rewrite Nat.add_assoc. split; [reflexivity|].
          rewrite length_skipn in Ln. split; [lia|].
          split; [|now symmetry].
          rewrite <- ?Eu. rewrite <- En', <- Sk. rewrite Nat.add_comm.
          symmetry. apply skipn_skipn.
        + right. cbn [app] in Ln. rewrite length_skipn in Ln.
          exists ZWants, (ZCheck ([] ++ skipn tk G), c'), (length G), room'.
          rewrite length_skipn.
          replace (before + tk + (length G - tk)) with (before + length G)
            by lia.
          split; [reflexivity|]. split; [now right|]. split; [lia|].
          rewrite skipn_length_app.
          split; [|split].
          * cbn [inv]. split; [now symmetry|]. split; [|cbn [app]; rewrite length_skipn; lia].
            rewrite <- Es. cbn [app]. reflexivity.
          * cbn [left app]. rewrite length_skipn, length_app. lia.
          * intro NE. cbn [left app]. rewrite length_skipn, length_app.
            assert (0 < length G) by (destruct G; [easy | cbn; lia]). lia.
      - (* It stops for want of room, having written more. *)
        right.
        pose proof (took_kept how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _
                      _ _ Tk Ec ltac:(discriminate)) as Tk'.
        exists ZFull, (ZBody, c'), tk, room'.
        split; [reflexivity|]. split; [now left|]. split; [exact Tl|].
        rewrite Sk. specialize (Gr eq_refl).
        split; [|split].
        + cbn [inv]. exists (Tb ++ firstn tk G).
          split; [exact Tk'|]. split; [exact Far' | exact Sp].
        + cbn [left]. rewrite !length_app, length_skipn. lia.
        + intros _. cbn [left]. rewrite !length_app, length_skipn. lia.
      - (* It wants input: every byte given was taken. *)
        right.
        pose proof (wants_takes_all _ _ _ _ _ _ _ _ _ Ec) as Ea. subst tk.
        pose proof (took_kept how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _
                      _ _ Tk Ec ltac:(discriminate)) as Tk'.
        rewrite firstn_all in Tk'.
        assert (Sp' : (Tb ++ G) ++ R = rest) by (now rewrite <- app_assoc).
        pose proof (took_within c' (Tb ++ G) R data used0 Tk' Far'
                      ltac:(now rewrite Sp')) as Wi.
        rewrite length_app in Wi.
        exists ZWants, (ZBody, c'), (length G), room'.
        split; [reflexivity|]. split; [now right|]. split; [lia|].
        rewrite skipn_length_app.
        split; [|split].
        + cbn [inv]. exists (Tb ++ G).
          split; [exact Tk'|]. split; [exact Far' | exact Sp'].
        + cbn [left]. rewrite length_app. lia.
        + intro NG. cbn [left]. rewrite length_app.
          assert (0 < length G) by (destruct G; [easy | cbn; lia]). lia.
    Qed.

    (** **One call of the loop.**  It ends the stream, with the bytes
        after the stream left; or it stops for want of room or of
        input, and less is left to do. *)
    Lemma step g room w U :
      inv w U -> 0 < g -> 0 < room ->
      (exists c' taken room',
         wrapped_call call data_s w (firstn g U) room
         = Some (ZDone, (ZEnd, c'), taken, room') /\
         skipn taken U = skipn (used0 + 4) rest /\ data_s c' = data)
      \/
      (exists stop w' taken room',
         wrapped_call call data_s w (firstn g U) room
         = Some (stop, w', taken, room') /\
         (stop = ZFull \/ stop = ZWants) /\
         inv w' (skipn taken U) /\ left w' (skipn taken U) < left w U).
    Proof.
      destruct w as [p c]. intros I Pg Pr.
      destruct g as [|g]; [lia|]. clear Pg.
      destruct p as [got|got|id| |got| |]; cbn [inv] in I; try contradiction.
      - (* The header. *)
        destruct I as [-> [E Lg]]. cbn [wrapped_call].
        destruct got as [|x [|y got]]; [| |cbn in Lg; lia]; cbn [app] in E.
        + subst U. destruct g as [|g].
          * right. cbn [firstn]. unfold head_part, fill.
            cbn [length Nat.sub firstn app].
            exists ZWants, (ZHead [cmf], shaped_start), 1, room.
            split; [reflexivity|]. split; [now right|].
            cbn [skipn inv left length app]. split; [|lia].
            split; [reflexivity|]. split; [reflexivity | lia].
          * cbn [firstn]. unfold head_part, fill.
            cbn [length Nat.sub firstn app skipn]. rewrite Hh, Hd.
            destruct (body_step shaped_start [] (firstn g rest)
                        (skipn g rest) room 2 (took_start how) eq_refl
                        ltac:(cbn [app]; apply firstn_skipn) Pr)
              as [[c' [n [room' [Ec [Ln [Es Ed]]]]]]
                 |[stop [w' [n [room' [Ec [St [Ln [I' [Le _]]]]]]]]]];
              rewrite Ec; rewrite firstn_skipn in *.
            -- left. exists c', (2 + n), room'.
               split; [reflexivity|]. split; [exact Es | exact Ed].
            -- right. exists stop, w', (2 + n), room'.
               split; [reflexivity|]. split; [exact St|].
               cbn [Nat.add skipn]. split; [exact I'|].
               cbn [left length] in *. lia.
        + injection E as -> E. subst U. cbn [firstn].
          unfold head_part, fill. cbn [length Nat.sub firstn app skipn].
          rewrite Hh, Hd.
          destruct (body_step shaped_start [] (firstn g rest)
                      (skipn g rest) room 1 (took_start how) eq_refl
                      ltac:(cbn [app]; apply firstn_skipn) Pr)
            as [[c' [n [room' [Ec [Ln [Es Ed]]]]]]
               |[stop [w' [n [room' [Ec [St [Ln [I' [Le _]]]]]]]]]];
            rewrite Ec; rewrite firstn_skipn in *.
          * left. exists c', (1 + n), room'.
            split; [reflexivity|]. split; [exact Es | exact Ed].
          * right. exists stop, w', (1 + n), room'.
            split; [reflexivity|]. split; [exact St|].
            cbn [Nat.add skipn]. split; [exact I'|].
            cbn [left length] in *. lia.
      - (* The data. *)
        destruct I as [Tb [Tk [Far E]]]. cbn [wrapped_call].
        pose proof (took_within c Tb U data used0 Tk Far
                      ltac:(now rewrite E)) as Wi.
        assert (Lu : 4 <= length U).
        { rewrite <- E, skipn_app in L4.
          rewrite skipn_all2, length_app in L4 by lia.
          cbn [length] in L4. rewrite length_skipn in L4. lia. }
        assert (NG : firstn (S g) U <> []) by (destruct U; [cbn in Lu; lia | discriminate]).
        destruct (body_step c Tb (firstn (S g) U) (skipn (S g) U) room 0 Tk
                    Far ltac:(now rewrite firstn_skipn) Pr)
          as [[c' [n [room' [Ec [Ln [Es Ed]]]]]]
             |[stop [w' [n [room' [Ec [St [Ln [I' [_ Lt]]]]]]]]]];
          rewrite Ec; rewrite firstn_skipn in *.
        + left. exists c', n, room'.
          split; [reflexivity|]. split; [exact Es | exact Ed].
        + right. exists stop, w', n, room'.
          split; [reflexivity|]. split; [exact St|].
          split; [exact I' | exact (Lt NG)].
      - (* The check value. *)
        destruct I as [Ed [E Lg]]. cbn [wrapped_call].
        assert (Lu : 0 < length U).
        { rewrite <- E, length_app in L4. lia. }
        destruct (check_step c got (firstn (S g) U) (skipn (S g) U) room 0
                    Ed ltac:(now rewrite firstn_skipn) Lg)
          as [[n [Ec [Ln Es]]]|[Ec Ln]]; rewrite Ec.
        + left. exists c, n, room. rewrite firstn_skipn in Es.
          split; [reflexivity|]. split; [exact Es | exact Ed].
        + right.
          exists ZWants, (ZCheck (got ++ firstn (S g) U), c),
            (length (firstn (S g) U)), room.
          split; [reflexivity|]. split; [now right|].
          assert (Sk : skipn (length (firstn (S g) U)) U = skipn (S g) U).
          { rewrite <- (firstn_skipn (S g) U) at 2.
            apply skipn_length_app. }
          rewrite Sk. cbn [inv left]. rewrite length_app in *.
          assert (0 < length (firstn (S g) U))
            by (destruct U; [cbn in Lu; lia | cbn; lia]).
          split; [|lia]. split; [exact Ed|]. split; [|lia].
          now rewrite <- app_assoc, firstn_skipn.
    Qed.

    (** The loop, from any place on the way. *)
    Lemma gives_feed : forall gives w U,
      inv w U ->
      Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
      left w U < length gives ->
      exists n c',
        zgives call data_s gives w U
        = Some (n, (ZEnd, c'), skipn (used0 + 4) rest) /\
        n <= S (left w U) /\ data_s c' = data.
    Proof.
      induction gives as [|[g room] gives IH]; intros w U I Pos Enough;
        [cbn in Enough; lia|].
      inversion Pos as [|? ? [Pg Pr] Pgives]; subst. cbn [fst snd] in *.
      cbn [zgives].
      destruct (step g room w U I Pg Pr)
        as [[c' [taken [room' [Ec [Es Ed]]]]]
           |[stop [w' [taken [room' [Ec [St [I' Lt]]]]]]]];
        rewrite Ec; cbv beta iota.
      - exists 1, c'. rewrite Es. split; [reflexivity|].
        split; [lia | exact Ed].
      - cbn [length] in Enough.
        destruct (IH w' (skipn taken U) I' Pgives ltac:(lia))
          as [n [c2 [Z [N Ed]]]].
        exists (S n), c2.
        split; [|split; [lia | exact Ed]].
        destruct St as [-> | ->]; cbv beta iota; now rewrite Z.
    Qed.
  End Stream.

  (** **A zlib stream given in parts comes to its end.**  Bytes that
      the Milestone 2 decoder decodes as a zlib stream of [data], using
      [used] of them.  At every call the caller gives at least one of
      the bytes it has, and room for at least one byte, and it keeps
      what a call did not take.  Within [used + length data + 1] calls
      a call says the stream has ended.  The data written is [data],
      and the bytes left with the caller are those after the stream. *)
  Theorem stream_in_parts_comes_to_end bytes data used gives :
    decode_zlib_as how bytes = Zlib_decoded data used ->
    Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
    used + length data < length gives ->
    exists n c',
      zgives call data_s gives (ZHead [], shaped_start) bytes
      = Some (n, (ZEnd, c'), skipn used bytes) /\
      n <= used + length data + 1 /\ data_s c' = data.
  Proof.
    intros H Pos Enough. unfold decode_zlib_as in H.
    destruct (forallb is_byteb bytes) eqn:Hb; [|discriminate].
    destruct bytes as [|cmf [|flg rest]]; try discriminate.
    destruct (header_ok cmf flg) eqn:Hh; [|discriminate].
    destruct (fdict_set flg) eqn:Hd;
      [destruct (length rest <? 4); discriminate|].
    destruct (inflate_as how rest) as [data0 used0| |] eqn:D;
      try discriminate.
    destruct (length (skipn used0 rest) <? 4) eqn:L4; [discriminate|].
    apply Nat.ltb_ge in L4.
    destruct (msb_first (firstn 4 (skipn used0 rest)) =? update 1 data0)%Z
      eqn:Ck; [|discriminate].
    apply Z.eqb_eq in Ck. inversion H; subst data0 used. clear H.
    destruct (gives_feed cmf flg rest data used0 Hh Hd D L4 Ck gives
                (ZHead [], shaped_start) (cmf :: flg :: rest)
                ltac:(cbn; repeat split; lia) Pos
                ltac:(cbn [left length Nat.sub]; lia))
      as [n [c' [Z [N Ed]]]].
    exists n, c'. split; [exact Z|]. split; [|exact Ed].
    cbn [left length Nat.sub] in N. lia.
  Qed.
End Gives.

(** ** The same of the fast function, which the trial runs *)

Section SameLoop.
  Context {C1 C2 : Type}.
  Variable call1 : C1 -> list Z -> nat -> option (rstop * C1 * nat * nat).
  Variable call2 : C2 -> list Z -> nat -> option (rstop * C2 * nat * nat).
  Variable data1 : C1 -> list Z.
  Variable data2 : C2 -> list Z.
  Variable f : C1 -> C2.
  Hypothesis call_same : forall c given room,
    call2 (f c) given room
    = option_map (fun '(s, c', t, rm) => (s, f c', t, rm))
        (call1 c given room).
  Hypothesis data_same : forall c, data2 (f c) = data1 c.

  Lemma zgives_same gives : forall p c U,
    zgives call2 data2 gives (p, f c) U
    = option_map (loop_same f) (zgives call1 data1 gives (p, c) U).
  Proof.
    induction gives as [|[g room] gives IH]; intros p c U; cbn [zgives];
      [reflexivity|].
    rewrite (same_wrapped call1 call2 data1 data2 f call_same data_same).
    destruct (wrapped_call call1 data1 (p, c) (firstn g U) room)
      as [[[[s [p1 c1]] t] rm]|]; cbn [option_map answer_same];
      [|reflexivity].
    destruct s; try reflexivity; rewrite IH;
      destruct (zgives call1 data1 gives (p1, c1) (skipn t U))
        as [[[n [p2 c2]] U2]|]; reflexivity.
  Qed.
End SameLoop.

(** **The function that the trial runs.**  Bytes that the Milestone 2
    decoder decodes as a zlib stream of [data], using [used] of them,
    by zlib's reading of Deflate.  The caller's loop, giving at least a
    byte and room for at least a byte at every call, ends the stream
    within [used + length data + 1] calls.  The data written is [data],
    and the bytes left with the caller are those after the stream. *)
Theorem zlib_stream_in_parts_comes_to_end_f exact bytes data used gives :
  decode_zlib_as zlib_checks bytes = Zlib_decoded data used ->
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  used + length data < length gives ->
  exists n c',
    zgives (call_fast zlib_checks as_zlib exact) data_f gives wrapped_start_f
      bytes
    = Some (n, (ZEnd, c'), skipn used bytes) /\
    n <= used + length data + 1 /\ data_f c' = data.
Proof.
  intros H Pos Enough.
  destruct (stream_in_parts_comes_to_end zlib_checks zlib_1_4
              zlib_checks_follow zlib_checks_cover zlib_unambiguous as_zlib
              exact bytes data used gives H Pos Enough)
    as [n [c1 [Z [N Ed]]]].
  exists n, (shaped_fast c1).
  change wrapped_start_f with (ZHead [], shaped_fast shaped_start).
  rewrite (zgives_same (call_slow zlib_checks as_zlib exact)
             (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib exact) data_f_same).
  rewrite Z. cbn [option_map loop_same].
  split; [reflexivity|]. split; [exact N | now rewrite data_f_same].
Qed.

(** The same by the specification's relation.  **A zlib stream of [N]
    bytes with [M] bytes of data, as [zlib_1_4_stream] of the trusted
    text says what one is, with any bytes after it:** the loop ends
    the stream within [N + M + 1] calls, the data written is the
    stream's, and the bytes left with the caller are exactly the bytes
    after the stream.  The bound is that of the design's obligation
    14. *)
Corollary a_zlib_stream_in_parts_comes_to_end exact stream data more gives :
  zlib_1_4_stream stream data -> all_bytes more ->
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  length stream + length data < length gives ->
  exists n c',
    zgives (call_fast zlib_checks as_zlib exact) data_f gives wrapped_start_f
      (stream ++ more)
    = Some (n, (ZEnd, c'), more) /\
    n <= length stream + length data + 1 /\ data_f c' = data.
Proof.
  intros S M Pos Enough.
  pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 stream data more
                zlib_checks_cover zlib_unambiguous S M) as D.
  destruct (zlib_stream_in_parts_comes_to_end_f exact _ _ _ gives D Pos
              Enough) as [n [c' [Z [N Ed]]]].
  exists n, c'. split; [|split; assumption].
  rewrite Z, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** ** A run

    Run by Rocq's kernel: the stream of twenty-one letters "A" of
    [CallEnds.v], with two bytes after it, given three bytes at a time
    with room for five.  The loop makes seven calls, writes the
    letters, and leaves the two bytes. *)
Example twenty_one_letters_three_bytes_at_a_time :
  option_map (fun x => (fst (fst x), fst (snd (fst x)), snd x,
                        data_f (snd (snd (fst x)))))
    (zgives (call_fast zlib_checks as_zlib true) data_f
       (repeat (3, 5) 32) wrapped_start_f (of_21_a ++ [7; 7]%Z))
  = Some (7, ZEnd, [7; 7]%Z, repeat 65%Z 21).
Proof. vm_compute. reflexivity. Qed.
