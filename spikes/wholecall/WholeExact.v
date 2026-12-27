(** * No byte past the stream, and the data whatever the check

    For obligations 4 and 15 of the draft obligations.

    - **15:** what the calls have written begins the Deflate data of
      every zlib stream's header and data that begin with the bytes
      taken, whatever comes where the check goes.  And if all the
      Deflate data is in the bytes taken, no more than the four bytes
      of the check follow it there, and none follows before all the
      data is written.
    - **4:** so if a part of the bytes taken is a whole stream, it is
      all of them.

    The places of [ZCall.v] say enough of every place but the one
    after a refusal.  [bad_at] says what holds there: the header was
    refused, or no Deflate stream begins with the bytes after it, or
    the data had ended and the four bytes of the check were wrong. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces Fast
  FastRoom Call CallEnd ZCall ZCallOne Needs CallTook CallRefuse CallEnds
  CallSettles WholeFacts WholeHeader WholeWritten WholeEnd.
Require CallGives.
Import ListNotations.

Section Exact.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.

  Local Abbreviation call := (call_slow how as_zlib true).
  Local Abbreviation Ws := (wrapped (C := shaped (K := kept_state))).

  (** A state takes no byte past the end of a Deflate stream
      ([took_within] of [CallGives.v], of a state that may have passed
      a copy from too far back: then no stream begins with its
      bytes). *)
  Lemma took_no_more c T more d u :
    took2 how c T -> inflate_as how (T ++ more) = Decoded d u ->
    length T <= u.
  Proof.
    intros Tk D.
    assert (Far : not_far c).
    { pose proof (proj2 Tk) as Dm. destruct c as [[k held] failed].
      cbn [not_far]. destruct (passed_far k) eqn:F; [|reflexivity].
      exfalso. exact (Dm eq_refl more d u D). }
    exact (CallGives.took_within how rd Hfollows Hcovers Hun c T more d u
             (proj1 Tk) Far D).
  Qed.

  (** Two Deflate streams, one at the start of the other's bytes, are
      the same stream. *)
  Lemma two_streams a da b db x y :
    deflate_as rd a da -> deflate_as rd b db -> a ++ x = b ++ y ->
    a = b /\ da = db /\ x = y.
  Proof.
    intros A B E.
    pose proof (inflate_as_complete how rd a da [] Hcovers Hun A
                  ltac:(constructor)) as Ia.
    pose proof (inflate_as_complete how rd b db [] Hcovers Hun B
                  ltac:(constructor)) as Ib.
    rewrite app_nil_r in Ia, Ib.
    assert (Same : forall p dp q dq l,
              deflate_as rd q dq ->
              inflate_as how p = Decoded dp (length p) ->
              p = q ++ l -> l = [] /\ dp = dq).
    { intros p dp q dq l Q Ip El.
      assert (Bl : all_bytes l).
      { apply forallb_all_bytes. pose proof (decoded_bytes how _ _ _ Ip) as F.
        rewrite El, forallb_app in F. apply andb_prop in F. exact (proj2 F). }
      pose proof (inflate_as_complete how rd q dq l Hcovers Hun Q Bl) as I2.
      rewrite <- El, Ip in I2. injection I2 as Ed Ln.
      split; [|exact Ed].
      apply (f_equal (@length Z)) in El. rewrite length_app in El.
      destruct l; [reflexivity | cbn [length] in El; lia]. }
    destruct (app_eq_app _ _ _ _ E) as [l [[E1 E2]|[E1 E2]]].
    - destruct (Same a da b db l B Ia E1) as [-> Ed].
      rewrite app_nil_r in E1. cbn [app] in E2. auto.
    - destruct (Same b db a da l A Ib E1) as [-> Ed].
      rewrite app_nil_r in E1. cbn [app] in E2. auto.
  Qed.

  (** ** After a refusal *)
  Definition bad_at (w : Ws) (T : list Z) : Prop :=
    fst w = ZBad ->
    exists cmf flg Tb, T = cmf :: flg :: Tb /\
      (header_ok cmf flg = false \/
       doomed how Tb \/
       exists Tb0 got, Tb = Tb0 ++ got /\ length got = 4 /\
         data_ended data_s how (snd w) Tb0 /\
         msb_first got <> update 1 (data_s (snd w))).

  Lemma check_part_bad2 c got given room before stop (w' : Ws) taken room' :
    length got < 4 ->
    check_part data_s c got given room before
    = Some (stop, w', taken, room') ->
    fst w' = ZBad ->
    exists t, taken = before + t /\ snd w' = c /\
      length (got ++ firstn t given) = 4 /\
      msb_first (got ++ firstn t given) <> update 1 (data_s c).
  Proof.
    intro Lg. rewrite check_part_eq.
    assert (Ln : length (firstn (4 - length got) given) <= 4 - length got)
      by (rewrite length_firstn; lia).
    destruct (length (got ++ firstn (4 - length got) given) <? 4) eqn:L.
    - intro H. injection H as _ <- _ _. cbn [fst]. discriminate.
    - apply Nat.ltb_ge in L. rewrite length_app in L.
      destruct (msb_first (got ++ firstn (4 - length got) given)
                =? update 1 (data_s c))%Z eqn:Q;
        intro H; injection H as _ <- <- _; cbn [fst snd]; intro Bad;
        [discriminate Bad|].
      exists (length (firstn (4 - length got) given)).
      split; [reflexivity|]. split; [reflexivity|].
      rewrite firstn_its_length. split; [rewrite length_app; lia|].
      apply Z.eqb_neq. exact Q.
  Qed.

  Lemma data_part_bad2 c Tb given room before stop (w' : Ws) taken room' :
    took2 how c Tb ->
    data_part call data_s c given room before
    = Some (stop, w', taken, room') ->
    fst w' = ZBad ->
    exists t, taken = before + t /\
      (doomed how (Tb ++ firstn t given) \/
       exists Tb0 got, Tb ++ firstn t given = Tb0 ++ got /\ length got = 4 /\
         data_ended data_s how (snd w') Tb0 /\
         msb_first got <> update 1 (data_s (snd w'))).
  Proof.
    intro Tk. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    destruct s.
    - intros H Bad.
      pose proof (took2_end how rd Hfollows Hcovers Hun as_zlib true _ _ _ _
                    _ _ _ Tk E) as En.
      destruct (check_part_bad2 _ [] _ _ _ _ _ _ _ ltac:(cbn; lia) H Bad)
        as [t [Et [Ec [L4 Wr]]]].
      exists (tk + t). split; [lia|]. right.
      exists (Tb ++ firstn tk given), (firstn t (skipn tk given)).
      cbn [app] in L4, Wr. rewrite Ec.
      split; [rewrite firstn_plus, app_assoc; reflexivity|].
      split; [exact L4|]. split; [exact En | exact Wr].
    - intro H. inversion H. subst. discriminate.
    - intros H Bad. inversion H. subst. exists tk. split; [reflexivity|].
      left.
      exact (took2_refused how rd Hfollows Hcovers Hun as_zlib _ _ _ _ _ _ _
               Tk E).
    - intro H. inversion H. subst. discriminate.
  Qed.

  (** One call keeps it. *)
  Lemma call_keeps_bad_at (w : Ws) T given room stop (w' : Ws) taken room' :
    at_place data_s how (took2 how) w T -> bad_at w T ->
    wrapped_call call data_s w given room = Some (stop, w', taken, room') ->
    bad_at w' (T ++ firstn taken given).
  Proof.
    destruct w as [p c]. unfold at_place, bad_at. cbn [fst snd].
    intros P Bd H Bad.
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call] in H.
    - destruct P as [-> [Lg Tk]].
      destruct (head_cases how as_zlib true _ _ _ _ _ _ _ _ H)
        as [[_ [_ [-> _]]]
           |[cmf [flg [Eg [[Ho [_ [-> ->]]]|[[_ [_ Hi]]|[Ho [Fd Hd]]]]]]]].
      + discriminate Bad.
      + exists cmf, flg, []. rewrite firstn_its_length. split; [exact Eg|].
        left. exact Ho.
      + exfalso. exact (id_part_bad _ _ _ _ _ _ _ _ _ Hi Bad).
      + destruct (data_part_bad2 c [] _ _ _ _ _ _ _ Tk Hd Bad) as [t [-> D]].
        exists cmf, flg,
          (firstn t (skipn (length (firstn (2 - length got) given)) given)).
        split.
        { rewrite firstn_plus, firstn_its_length, app_assoc, Eg.
          reflexivity. }
        right. cbn [app] in D. exact D.
    - exfalso. exact (id_part_bad _ _ _ _ _ _ _ _ _ H Bad).
    - injection H as _ <- _ _. discriminate Bad.
    - destruct P as [cmf [flg [Tb [-> [Ho [Fd Tk]]]]]].
      destruct (data_part_bad2 c Tb _ _ _ _ _ _ _ Tk H Bad) as [t [-> D]].
      exists cmf, flg, (Tb ++ firstn t given). split; [reflexivity|].
      right. exact D.
    - destruct P as [cmf [flg [Tb [-> [Ho [Fd [Lg En]]]]]]].
      destruct (check_part_bad2 _ _ _ _ _ _ _ _ _ Lg H Bad)
        as [t [-> [Ec [L4 Wr]]]].
      exists cmf, flg, (Tb ++ got ++ firstn t given).
      split; [cbn [app]; now rewrite <- !app_assoc|].
      right. right. exists Tb, (got ++ firstn t given). rewrite Ec.
      split; [reflexivity|]. split; [exact L4|]. split; [exact En | exact Wr].
    - injection H as _ <- _ _. discriminate Bad.
    - injection H as _ <- <- _. rewrite firstn_O, app_nil_r.
      exact (Bd eq_refl).
  Qed.

  Lemma calls_keep_bad_at (w : Ws) T (w' : Ws) T' :
    calls_take call data_s w T w' T' ->
    at_place data_s how (took2 how) w T -> bad_at w T ->
    at_place data_s how (took2 how) w' T' /\ bad_at w' T'.
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intros P Bd; [split; assumption|].
    apply IH.
    - exact (call_keeps_place call data_s how (took2 how)
               (took2_kept how rd Hfollows Hcovers Hun as_zlib true)
               (took2_end how rd Hfollows Hcovers Hun as_zlib true)
               _ _ _ _ _ _ _ _ P H).
    - exact (call_keeps_bad_at _ _ _ _ _ _ _ _ P Bd H).
  Qed.

  (** ** The two statements, place by place *)

  (** [T] is taken and [O] written. *)
  Definition data_begun (T O : list Z) : Prop :=
    forall more cmf flg compressed after data,
      T ++ more = cmf :: flg :: compressed ++ after ->
      header_ok cmf flg = true -> fdict_set flg = false ->
      deflate_as rd compressed data ->
      exists rest, data = O ++ rest.

  Definition no_more (T O : list Z) : Prop :=
    forall cmf flg compressed after data,
      T = cmf :: flg :: compressed ++ after ->
      header_ok cmf flg = true -> fdict_set flg = false ->
      deflate_as rd compressed data ->
      length after <= 4 /\ (after <> [] -> O = data).

  (** A stream's Deflate data, decoded with whatever bytes follow. *)
  Lemma decodes_with compressed data l :
    deflate_as rd compressed data -> all_bytes l ->
    inflate_as how (compressed ++ l) = Decoded data (length compressed).
  Proof. intros Df Bl. exact (inflate_as_complete how rd _ _ l Hcovers Hun Df Bl). Qed.

  (** Of a state of the data's function with [Tb] taken. *)
  Lemma state_begun c Tb more compressed after data :
    took2 how c Tb -> all_bytes Tb ->
    Tb ++ more = compressed ++ after -> deflate_as rd compressed data ->
    exists rest, data = data_s c ++ rest.
  Proof.
    intros Tk Bt E Df.
    destruct (app_eq_app _ _ _ _ E) as [l [[E1 E2]|[E1 E2]]].
    - assert (Bl : all_bytes l)
        by (rewrite E1 in Bt; apply Forall_app in Bt; exact (proj2 Bt)).
      pose proof (decodes_with _ _ l Df Bl) as D. rewrite <- E1 in D.
      rewrite <- (app_nil_r Tb) in D.
      exact (took_begun how rd Hfollows Hun c Tb Tk [] data _ D).
    - pose proof (decodes_with _ _ [] Df ltac:(constructor)) as D.
      rewrite app_nil_r, E1 in D.
      exact (took_begun how rd Hfollows Hun c Tb Tk l data _ D).
  Qed.

  Lemma state_no_more c Tb compressed after data :
    took2 how c Tb -> all_bytes Tb ->
    Tb = compressed ++ after -> deflate_as rd compressed data ->
    after = [].
  Proof.
    intros Tk Bt E Df.
    assert (Bl : all_bytes after)
      by (rewrite E in Bt; apply Forall_app in Bt; exact (proj2 Bt)).
    pose proof (decodes_with _ _ after Df Bl) as D. rewrite <- E in D.
    rewrite <- (app_nil_r Tb) in D.
    pose proof (took_no_more c Tb [] data _ Tk D) as L.
    apply (f_equal (@length Z)) in E. rewrite length_app in E.
    destruct after; [reflexivity | cbn [length] in E; lia].
  Qed.

  (** Of a state whose data has ended with [Tb] taken. *)
  Lemma ended_same c Tb x compressed y data :
    data_ended data_s how c Tb -> all_bytes Tb ->
    Tb ++ x = compressed ++ y -> deflate_as rd compressed data ->
    Tb = compressed /\ data_s c = data /\ x = y.
  Proof.
    intros En Bt E Df.
    pose proof (En [] ltac:(rewrite app_nil_r; exact (bytes_checked _ Bt)))
      as D.
    rewrite app_nil_r in D.
    pose proof (inflate_as_decoded how rd Tb _ _ Hfollows D) as S.
    rewrite firstn_all in S.
    exact (two_streams _ _ _ _ _ _ S Df E).
  Qed.

  Theorem place_begun (w : Ws) T :
    at_place data_s how (took2 how) w T -> header (fst w) T -> bad_at w T ->
    quiet w -> all_bytes T ->
    data_begun T (data_s (snd w)) /\ no_more T (data_s (snd w)).
  Proof.
    destruct w as [p c]. unfold at_place, bad_at, quiet. cbn [fst snd].
    intros P Hd Bd Q Bt.
    destruct p as [got|got|id| |got| |]; cbn [header] in Hd.
    - destruct P as [-> [Lg _]]. rewrite Q. split.
      + intros more cmf flg compressed after data _ _ _ _. now exists data.
      + intros cmf flg compressed after data E. rewrite E in Lg.
        cbn [length] in Lg. lia.
    - destruct Hd as [cmf0 [flg0 [-> [_ [Fd0 _]]]]]. rewrite Q. split.
      + intros more cmf flg compressed after data _ _ _ _. now exists data.
      + intros cmf flg compressed after data E _ Fd.
        destruct (two_then _ _ _ _ _ _ E) as [_ [Ef _]]. congruence.
    - destruct Hd as [cmf0 [flg0 [idb [-> [_ [Fd0 _]]]]]]. rewrite Q. split.
      + intros more cmf flg compressed after data _ _ _ _. now exists data.
      + intros cmf flg compressed after data E _ Fd.
        destruct (two_then _ _ _ _ _ _ E) as [_ [Ef _]]. congruence.
    - destruct P as [cmf0 [flg0 [Tb [-> [_ [_ Tk]]]]]].
      assert (Bb : all_bytes Tb)
        by (inversion Bt as [|? ? _ B1]; inversion B1; assumption).
      split.
      + intros more cmf flg compressed after data E _ _ Df. cbn [app] in E.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        exact (state_begun c Tb more compressed after data Tk Bb E' Df).
      + intros cmf flg compressed after data E _ _ Df.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        rewrite (state_no_more c Tb compressed after data Tk Bb E' Df).
        split; [cbn; lia | intro N; now contradiction N].
    - destruct P as [cmf0 [flg0 [Tb [-> [_ [_ [Lg En]]]]]]].
      assert (Bb : all_bytes Tb).
      { inversion Bt as [|? ? _ B1]. inversion B1 as [|? ? _ B2].
        apply Forall_app in B2. exact (proj1 B2). }
      split.
      + intros more cmf flg compressed after data E _ _ Df. cbn [app] in E.
        rewrite <- app_assoc in E.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        destruct (ended_same c Tb _ compressed after data En Bb E' Df)
          as [_ [Ed _]].
        exists []. now rewrite app_nil_r.
      + intros cmf flg compressed after data E _ _ Df.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        destruct (ended_same c Tb _ compressed after data En Bb E' Df)
          as [_ [Ed Ea]].
        subst after. split; [lia | intros _; exact Ed].
    - pose proof (P [] ltac:(rewrite app_nil_r; exact (bytes_checked _ Bt)))
        as D.
      rewrite app_nil_r in D.
      destruct (decode_zlib_as_decoded how rd T _ _ Hfollows D) as [_ S].
      rewrite firstn_all in S.
      destruct S as [cmf0 [flg0 [compressed0 [trailer0 [-> [_ [Df0 [_ [L4 _]]]]]]]]].
      split.
      + intros more cmf flg compressed after data E _ _ Df. cbn [app] in E.
        rewrite <- !app_assoc in E.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        destruct (two_streams _ _ _ _ _ _ Df0 Df E') as [_ [Ed _]].
        exists []. now rewrite app_nil_r.
      + intros cmf flg compressed after data E _ _ Df. cbn [app] in E.
        destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
        destruct (two_streams _ _ _ _ _ _ Df0 Df E') as [_ [Ed Ea]].
        subst after. split; [lia | intros _; exact Ed].
    - destruct (Bd eq_refl) as [cmf0 [flg0 [Tb [-> Why]]]].
      assert (Bb : all_bytes Tb)
        by (inversion Bt as [|? ? _ B1]; inversion B1; assumption).
      destruct Why as [Ho0|[Dm|[Tb0 [got [-> [L4 [En Wr]]]]]]].
      + split.
        * intros more cmf flg compressed after data E Ho. cbn [app] in E.
          destruct (two_then _ _ _ _ _ _ E) as [-> [-> _]]. congruence.
        * intros cmf flg compressed after data E Ho.
          destruct (two_then _ _ _ _ _ _ E) as [-> [-> _]]. congruence.
      + split.
        * intros more cmf flg compressed after data E _ _ Df. cbn [app] in E.
          destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']]. exfalso.
          destruct (app_eq_app _ _ _ _ E') as [l [[E1 E2]|[E1 E2]]].
          -- assert (Bl : all_bytes l)
               by (rewrite E1 in Bb; apply Forall_app in Bb;
                   exact (proj2 Bb)).
             pose proof (decodes_with _ _ l Df Bl) as D. rewrite <- E1 in D.
             rewrite <- (app_nil_r Tb) in D. exact (Dm [] data _ D).
          -- pose proof (decodes_with _ _ [] Df ltac:(constructor)) as D.
             rewrite app_nil_r, E1 in D. exact (Dm l data _ D).
        * intros cmf flg compressed after data E _ _ Df. exfalso.
          destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
          assert (Bl : all_bytes after)
            by (rewrite E' in Bb; apply Forall_app in Bb; exact (proj2 Bb)).
          pose proof (decodes_with _ _ after Df Bl) as D. rewrite <- E' in D.
          rewrite <- (app_nil_r Tb) in D. exact (Dm [] data _ D).
      + assert (Bb0 : all_bytes Tb0)
          by (apply Forall_app in Bb; exact (proj1 Bb)).
        split.
        * intros more cmf flg compressed after data E _ _ Df. cbn [app] in E.
          rewrite <- app_assoc in E.
          destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
          destruct (ended_same c Tb0 _ compressed after data En Bb0 E' Df)
            as [_ [Ed _]].
          exists []. now rewrite app_nil_r.
        * intros cmf flg compressed after data E _ _ Df.
          destruct (two_then _ _ _ _ _ _ E) as [_ [_ E']].
          destruct (ended_same c Tb0 _ compressed after data En Bb0 E' Df)
            as [_ [Ed Ea]].
          subst after. split; [lia | intros _; exact Ed].
  Qed.
End Exact.
