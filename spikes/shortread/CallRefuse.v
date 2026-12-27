(** * A refusal is sound

    [CallTook.v] proves that an end the calls report is the end of a
    zlib stream.  **Here the same of a refusal: when the calls refuse,
    the bytes taken start no zlib stream.**  Whatever bytes come after
    them, the Milestone 2 decoder does not decode the whole.

    It is of the function of [Call.v] with the zlib stream of [ZCall.v]
    around it, for any calls: whatever bytes the caller gives at each
    call, and whatever room.  A refusing call takes the fewest bytes on
    which the refused item is refused, so the claim is about exactly
    the bytes zlib takes, on test.

    Three refusals are told apart.

    - **The header:** two bytes that are no zlib header.
    - **The check value:** four bytes after a whole Deflate stream that
      are not the check of its data.
    - **The Deflate data:** an item that the reader with zlib's timing
      refuses.  A copy from further back than there is data is refused
      only when there is room, and calls may pass in between: what was
      taken by then already starts no stream.

    It does not say **when** the calls refuse: that a call given bytes
    that start no stream refuses them, or at which call.  Nothing here
    is trusted text, and nothing here is about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces
  Fast FastRoom Call CallEnd ZCall ZCallOne Needs CallTook.
Import ListNotations.

(** ** Small facts *)

(** A reader that reads something from bits with [more] after them,
    and leaves all of [more], reads the same from the bits alone. *)
Lemma step_without {A : Type} (more : list bool)
    (r r' : result (A * list bool)) (x : A) (rest : list bool) :
  kept more r r' -> needs more r r' ->
  r' = Ok (x, rest) -> length more <= length rest ->
  exists rest0, r = Ok (x, rest0) /\ rest = rest0 ++ more.
Proof.
  intros K N E L. destruct r as [[x0 rest0]| |]; cbn [kept] in K.
  - rewrite K in E. inversion E; subst. now exists rest0.
  - specialize (N eq_refl _ _ E). lia.
  - rewrite K in E. discriminate.
Qed.

(** An end of a list that is at least as long as a second end holds
    the second. *)
Lemma ends_with {A : Type} (a b c d : list A) :
  a ++ b = c ++ d -> length d <= length b ->
  exists t, b = t ++ d /\ c = a ++ t.
Proof.
  revert c. induction a as [|x a IH]; intros c E L.
  - cbn [app] in E. exists c. split; [exact E | reflexivity].
  - destruct c as [|y c].
    + cbn [app] in E. apply (f_equal (@length A)) in E.
      cbn [length] in E. rewrite length_app in E. lia.
    + cbn [app] in E. inversion E as [[Exy E']]. subst y.
      destruct (IH c E' L) as [t [Eb Ec]]. exists t.
      split; [exact Eb | now rewrite Ec].
Qed.

(** The fewest bytes on which an item is refused: it is refused on
    them, if it is refused on all there are. *)
Lemma least_refused_is_refused {K : Type}
    (refused_on : K -> list bool -> bool) (k : K) (bits : list bool)
    (pre : nat) : forall fuel m,
  refused_on k (firstn (pre + 8 * (m + fuel)) bits) = true ->
  let n := least_refused refused_on k bits pre m fuel in
  refused_on k (firstn (pre + 8 * n) bits) = true /\ m <= n <= m + fuel.
Proof.
  induction fuel as [|f IH]; intros m H; cbn [least_refused].
  - rewrite Nat.add_0_r in H. split; [exact H | lia].
  - destruct (refused_on k (firstn (pre + 8 * m) bits)) eqn:E.
    + split; [exact E | lia].
    + replace (m + S f) with (S m + f) in H by lia.
      destruct (IH (S m) H) as [R B]. split; [exact R | lia].
Qed.

(** ** The function with room, when it refuses *)

Lemma go_room_refused how r : forall fuel p out pend bits room
    k' bits' room',
  go_room how r fuel p out pend false bits room
  = Some (RRefused, k', bits', room') ->
  passed_far k' = false /\ pending k' = [] /\
  ended (place_of k', written k') = false /\
  item_z how (place_of k', written k') bits' = Bad.
Proof.
  induction fuel as [|f IH];
    intros p out pend bits room k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (destruct (skipn k pend) as [|x pend1]; [|discriminate]);
    (destruct (ended (p, out ++ firstn k pend)) eqn:En; [discriminate|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)); [discriminate|]);
    (destruct (item_z how (p, out ++ firstn k pend) bits)
       as [[[p1 out1] bits1]| |] eqn:It;
     [| discriminate
      | destruct (far_waits r && (room - k =? 0));
        [destruct (far_back how (p, out ++ firstn k pend) bits)
           as [bits''|]; [discriminate|]|];
        inversion H; subst;
        (split; [reflexivity | split; [reflexivity | split; assumption]])]).
  - discriminate.
  - exact (IH _ _ _ _ _ _ _ _ H).
Qed.

(** When it passes over a copy from too far back: the item there is
    refused, and the bits left are those after the copy. *)
Lemma go_room_far how r : forall fuel p out pend bits room
    stop k' bits' room',
  go_room how r fuel p out pend false bits room
  = Some (stop, k', bits', room') ->
  passed_far k' = true ->
  pending k' = [] /\
  exists mid,
    reads_z how (p, out ++ pend) bits (place_of k', written k') mid /\
    ended (place_of k', written k') = false /\
    item_z how (place_of k', written k') mid = Bad /\
    far_back how (place_of k', written k') mid = Some bits'.
Proof.
  induction fuel as [|f IH];
    intros p out pend bits room stop k' bits' room' H Far;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    pose proof (firstn_skipn k pend) as FS;
    (destruct (skipn k pend) as [|x pend1] eqn:Sk;
     [rewrite app_nil_r in FS; rewrite FS in H
     | inversion H; subst; cbn [passed_far snd] in Far; discriminate]);
    cbv beta iota in H;
    (destruct (ended (p, out ++ pend)) eqn:En;
     [inversion H; subst; cbn [passed_far snd] in Far; discriminate|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0));
     [inversion H; subst; cbn [passed_far snd] in Far; discriminate|]);
    (destruct (item_z how (p, out ++ pend) bits) as [[[p1 out1] bits1]| |]
       eqn:It;
     [| inversion H; subst; cbn [passed_far snd] in Far; discriminate
      | destruct (far_waits r && (room - k =? 0));
        [destruct (far_back how (p, out ++ pend) bits) as [bits''|] eqn:Fb|];
        inversion H; subst; try (cbn [passed_far snd] in Far; discriminate);
        (split; [reflexivity|]); exists bits;
        cbn [place_of written fst snd];
        (split; [constructor | split; [exact En | split; assumption]])]).
  - discriminate.
  - destruct (item_z_extends _ _ _ _ _ _ _ It) as [more Em].
    assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) out1 = out1).
    { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
      reflexivity. }
    destruct (IH _ _ _ _ _ _ _ _ _ H Far) as [P [mid [R X]]].
    rewrite Eo in R.
    split; [exact P|]. exists mid. split; [|exact X].
    eapply reads_one; [exact En | exact It | exact R].
Qed.

(** ** A copy from too far back, without the bytes after it *)

Lemma far_without how s bits more b4 :
  good s ->
  far_back how s (bits ++ more) = Some b4 -> length more <= length b4 ->
  exists rest, b4 = rest ++ more /\ item_z how s bits = Bad.
Proof.
  destruct s as [p out]. intros G H L.
  destruct p as [|last|last todo|last|last litlen dist|];
    try discriminate H.
  destruct G as [[l1 [F1 ->]] [l2 [F2 ->]]]. cbn [far_back] in H.
  destruct (read_symbol (code_table l1) (bits ++ more)) as [[sym b1]| |]
    eqn:E1; try discriminate H.
  destruct (sym <? 257) eqn:Sy; [discriminate H|].
  destruct (read_table (length_rows how) sym b1) as [[len b2]| |] eqn:E2;
    cbn [bind] in H; try discriminate H.
  destruct (read_symbol (code_table l2) b2) as [[d b3]| |] eqn:E3;
    cbn [bind] in H; try discriminate H.
  destruct (read_table distance_table d b3) as [[distance b4']| |] eqn:E4;
    try discriminate H.
  destruct (distance <=? Z.of_nat (length out))%Z eqn:Dz; [discriminate H|].
  inversion H; subst b4'. clear H.
  pose proof (read_table_shorter _ _ _ _ _ E4) as L4.
  pose proof (read_symbol_shorter _ _ _ _ E3) as L3.
  pose proof (read_table_shorter _ _ _ _ _ E2) as L2.
  destruct (step_without more _ _ _ _ (read_symbol_kept 15 l1 bits more F1)
              (read_symbol_needs _ bits more) E1 ltac:(lia))
    as [r1 [R1 ->]].
  destruct (step_without more _ _ _ _ (read_table_kept _ sym r1 more)
              (read_table_needs _ sym r1 more) E2 ltac:(lia))
    as [r2 [R2 ->]].
  destruct (step_without more _ _ _ _ (read_symbol_kept 15 l2 r2 more F2)
              (read_symbol_needs _ r2 more) E3 ltac:(lia))
    as [r3 [R3 ->]].
  destruct (step_without more _ _ _ _ (read_table_kept _ d r3 more)
              (read_table_needs _ d r3 more) E4 ltac:(lia))
    as [r4 [R4 ->]].
  exists r4. split; [reflexivity|].
  cbn [item_z item]. rewrite R1. cbn [bind].
  apply Nat.ltb_ge in Sy.
  destruct (sym <? 256) eqn:S6; [apply Nat.ltb_lt in S6; lia|].
  destruct (sym =? 256) eqn:S7; [apply Nat.eqb_eq in S7; lia|].
  rewrite R2. cbn [bind]. rewrite (proj2 (distance_z_ok _ _ _) R3).
  cbn [bind]. rewrite R4. cbn [bind].
  now rewrite Dz.
Qed.

Section Refuse.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  Local Abbreviation reads := (Resume.reads ended (item how)).

  (** [T] starts no Deflate stream: whatever bytes come after, the
      Milestone 2 decoder does not decode the whole. *)
  Definition doomed (T : list Z) : Prop :=
    forall more d u, inflate_as how (T ++ more) <> Decoded d u.

  Lemma doomed_more T x : doomed T -> doomed (T ++ x).
  Proof. intros D more d u. rewrite <- app_assoc. apply D. Qed.

  (** Bytes whose items are read to a place where the stream has not
      ended, and where the reader with zlib's timing refuses what is
      left, start no stream. *)
  Lemma stuck_is_doomed T s Y :
    reads (Block, []) (bits_of_bytes T) s Y ->
    ended s = false -> item_z how s Y = Bad -> doomed T.
  Proof.
    intros R En Bd more d u D.
    assert (Hb : forallb is_byteb (T ++ more) = true).
    { unfold inflate_as in D.
      destruct (forallb is_byteb (T ++ more)); [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite D in W. destruct W as [rest0 [[R0 St] _]]. cbn [stopped] in St.
    assert (G : good s)
      by exact (reads_good good ended (item how)
                  (item_good how rd Hfollows Hun) (Block, []) _ _ _ Logic.I R).
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes more) Logic.I
                  (whole_bytes more) R) as R'.
    rewrite <- bits_of_bytes_app in R'.
    pose proof (item_z_kept how s Y (bits_of_bytes more) G (whole_bytes more))
      as K.
    rewrite Bd in K. cbn [kept] in K.
    destruct (reads_either _ _ _ _ _ _ _ _ R' R0) as [X|X].
    - apply (reads_to_end_z how) in X; [|exact St].
      inversion X as [|? ? sa ba ? ? En' It' R2]; subst.
      + rewrite St in En. discriminate.
      + rewrite K in It'. discriminate.
    - inversion X as [|? ? sa ba ? ? En' It' R2]; subst.
      + rewrite St in En. discriminate.
      + rewrite St in En'. discriminate.
  Qed.

  (** ** What holds of the function from call to call

      [took] of [CallTook.v], and one thing more: once a copy from too
      far back has been passed over, the bytes taken start no stream. *)
  Definition took2 (c : shaped (K := kept_state)) (T : list Z) : Prop :=
    took how c T /\
    (let '(k, _, _) := c in passed_far k = true -> doomed T).

  Lemma took2_start : took2 shaped_start [].
  Proof. split; [exact (took_start how) | intro X; discriminate X]. Qed.

  (** The bits of the bytes given, as those of the bytes taken and of
      the bytes left. *)
  Lemma bits_taken_left T (given : list Z) taken :
    bits_of_bytes T ++ bits_of_bytes given
    = bits_of_bytes (T ++ firstn taken given)
      ++ bits_of_bytes (skipn taken given).
  Proof.
    transitivity (bits_of_bytes T
                  ++ bits_of_bytes (firstn taken given ++ skipn taken given));
      [now rewrite firstn_skipn|].
    rewrite !bits_of_bytes_app. apply app_assoc.
  Qed.

  Lemma took2_kept exact c T given room stop c' taken room' :
    took2 c T ->
    call_slow how r exact c given room = Some (stop, c', taken, room') ->
    stop <> RRefused -> took2 c' (T ++ firstn taken given).
  Proof.
    intros [Tk Dm] C NR.
    split; [exact (took_kept how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _
                     _ _ Tk C NR)|].
    destruct c as [[k held] failed]. destruct c' as [[k' held'] failed'].
    intro Far'.
    destruct Tk as [Ef [F Tk]]. subst failed.
    pose proof C as C0. unfold call_slow, shaped_call in C.
    destruct (room_call how r k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    destruct (room_call_leaves_an_end how rd Hfollows Hun r _ _ _ _ _ _ _ _
                F Un) as [F' [front Efront]].
    assert (A : stop0 = stop /\ k0 = k' /\ failed' = false).
    { destruct stop0; inversion C; subst;
        repeat split; try reflexivity; exfalso; now apply NR. }
    destruct A as [-> [-> ->]].
    pose proof (slow_nothing_lost how rd Hfollows Hun r exact _ _ _ _ _ _ _
                  _ _ _ _ F C0 Un) as NL.
    destruct k as [[[p out] pend] far]. unfold room_call in Un.
    destruct far.
    { apply doomed_more. exact (Dm eq_refl). }
    destruct (Tk eq_refl) as [R _].
    cbn [place_of all_data written pending fst snd] in R.
    destruct (go_room_far how r _ _ _ _ _ _ _ _ _ _ Un Far')
      as [P [mid [Rz [En [Bd Fb]]]]].
    apply reads_z_reads in Rz.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes given) Logic.I
                  (whole_bytes given) R) as R'.
    pose proof (reads_trans _ _ _ _ _ _ _ _ R' Rz) as R2.
    (* the bits at the copy end with the bits of the bytes left *)
    assert (G' : good (place_of k', written k'))
      by exact (reads_good good ended (item how)
                  (item_good how rd Hfollows Hun) (Block, []) _ _ _ Logic.I R2).
    assert (Lm : length rest <= length mid).
    { destruct (place_of k') as [|last|last todo|last|last litlen dist|];
        try discriminate Fb.
      destruct G' as [[l1 [F1 E1]] [l2 [F2 E2]]]. cbn [fst] in E1, E2.
      subst litlen dist. cbn [far_back] in Fb.
      destruct (read_symbol (code_table l1) mid) as [[sym b1]| |] eqn:S1;
        try discriminate Fb.
      destruct (sym <? 257); [discriminate Fb|].
      destruct (read_table (length_rows how) sym b1) as [[len b2]| |] eqn:S2;
        cbn [bind] in Fb; try discriminate Fb.
      destruct (read_symbol (code_table l2) b2) as [[d b3]| |] eqn:S3;
        cbn [bind] in Fb; try discriminate Fb.
      destruct (read_table distance_table d b3) as [[distance b4]| |] eqn:S4;
        try discriminate Fb.
      destruct (distance <=? Z.of_nat (length (written k')))%Z;
        [discriminate Fb|].
      inversion Fb; subst b4.
      apply read_table_shorter in S4. apply read_symbol_shorter in S3.
      apply read_table_shorter in S2. apply read_symbol_shorter in S1. lia. }
    set (un := bits_of_bytes (skipn taken given)) in *.
    assert (Lu : length un <= length rest)
      by (rewrite <- NL, length_app; lia).
    (* the items are read from bits that end with [mid] *)
    assert (Sf : exists front2,
               bits_of_bytes T ++ bits_of_bytes given = front2 ++ mid).
    { clear - R2 G' Hfollows Hun.
      assert (X : forall s b s' b', reads s b s' b' -> good s ->
                    exists f, b = f ++ b').
      { induction 1 as [s b|s b s1 b1 s2 b2 E It Rr IH]; intro Gs.
        - now exists [].
        - destruct (IH (item_good how rd Hfollows Hun _ _ _ _ Gs It))
            as [f Ef].
          assert (exists u, b = u ++ b1) as [u Eu]
            by (eapply item_end; eassumption).
          exists (u ++ f). now rewrite Eu, Ef, app_assoc. }
      exact (X _ _ _ _ R2 Logic.I). }
    destruct Sf as [front2 Ef2].
    rewrite (bits_taken_left T given taken) in Ef2. fold un in Ef2.
    destruct (ends_with _ _ _ _ (eq_sym Ef2) ltac:(lia)) as [Y0 [Emid _]].
    rewrite Emid in Fb.
    destruct (far_without how _ _ _ _ G' Fb Lu) as [rest1 [_ Bd0]].
    rewrite (bits_taken_left T given taken) in R2. fold un in R2.
    rewrite Emid in R2.
    pose proof (reads_without how rd Hfollows Hcovers Hun un
                  (whole_bytes _) _ _ _ _ R2 _ _ Logic.I eq_refl eq_refl)
      as R3.
    exact (stuck_is_doomed _ _ _ R3 En Bd0).
  Qed.

  Lemma took2_end exact c T given room c' taken room' :
    took2 c T ->
    call_slow how r exact c given room = Some (RDone, c', taken, room') ->
    data_ended data_s how c' (T ++ firstn taken given).
  Proof.
    intros [Tk _].
    exact (took_end how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _ _ Tk).
  Qed.

  (** **A refusing call.**  The bytes taken so far, with those this
      call took, start no Deflate stream.  Of the function that takes
      the fewest bytes on which the item is refused. *)
  Lemma took2_refused c T given room c' taken room' :
    took2 c T ->
    call_slow how r true c given room = Some (RRefused, c', taken, room') ->
    doomed (T ++ firstn taken given).
  Proof.
    intros [Tk Dm] C.
    destruct c as [[k held] failed]. destruct Tk as [Ef [F Tk]].
    subst failed.
    unfold call_slow, shaped_call in C.
    destruct (room_call how r k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    destruct (room_call_leaves_an_end how rd Hfollows Hun r _ _ _ _ _ _ _ _
                F Un) as [F' [front Efront]].
    destruct k as [[[p out] pend] far]. unfold room_call in Un.
    destruct far.
    { apply doomed_more. exact (Dm eq_refl). }
    destruct (Tk eq_refl) as [R _].
    cbn [place_of all_data written pending fst snd] in R.
    cbv zeta in C.
    remember (Nat.min (length given) (length rest / 8)) as untaken eqn:Hu.
    remember (length rest - 8 * untaken) as pre eqn:Hp.
    assert (S0 : stop0 = RRefused)
      by (destruct stop0; [discriminate C.. | reflexivity | discriminate C]).
    subst stop0.
    remember (least_refused (refused_slow how) k0 rest pre 0 untaken) as m
      eqn:Hm.
    inversion C; subst c' taken room0. clear C.
    destruct k0 as [[[p' out'] pend'] far'].
    destruct (go_room_refused how r _ _ _ _ _ _ _ _ _ Un)
      as [Far' [P [En Bd]]].
    destruct (go_room_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Un)
      as [mid [Rz [Hmid _]]].
    cbn [passed_far pending place_of written fst snd] in Far', P, En, Bd.
    subst far' pend'. specialize (Hmid eq_refl). subst mid.
    rewrite app_nil_r in Rz.
    apply reads_z_reads in Rz.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes given) Logic.I
                  (whole_bytes given) R) as R'.
    pose proof (reads_trans _ _ _ _ _ _ _ _ R' Rz) as R2.
    (* the arithmetic of what is taken *)
    pose proof (Nat.div_mod_eq (length rest) 8) as Dm8.
    assert (U1 : untaken <= length given) by lia.
    assert (U2 : 8 * untaken <= length rest) by lia.
    assert (Full : refused_slow how (p', out', [], false)
                     (firstn (pre + 8 * (0 + untaken)) rest) = true).
    { rewrite firstn_all2 by lia. cbn [refused_slow orb]. now rewrite Bd. }
    destruct (least_refused_is_refused (refused_slow how) _ rest pre untaken 0
                Full) as [Rf Bm].
    rewrite <- Hm in Rf, Bm.
    cbn [refused_slow orb] in Rf.
    destruct (item_z how (p', out') (firstn (pre + 8 * m) rest))
      as [[? ?]| |] eqn:Bd0; try discriminate Rf.
    pose proof (end_of_bytes held given front rest (untaken - m) Efront
                  ltac:(lia) ltac:(lia)) as EB.
    replace (length rest - 8 * (untaken - m)) with (pre + 8 * m) in EB by lia.
    replace (length given - (untaken - m))
      with (length given - untaken + m) in EB by lia.
    rewrite (bits_taken_left T given (length given - untaken + m)) in R2.
    rewrite <- EB in R2.
    pose proof (reads_without how rd Hfollows Hcovers Hun _
                  (whole_bytes _) _ _ _ _ R2 _ _ Logic.I eq_refl eq_refl)
      as R3.
    exact (stuck_is_doomed _ _ _ R3 En Bd0).
  Qed.
End Refuse.

(** ** The zlib stream around it *)

Lemma zplace_bad_dec (p : zplace) : {p = ZBad} + {p <> ZBad}.
Proof. destruct p; (now left) || (right; discriminate). Qed.

Section RefuseWrapped.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.
  Variable how : checks.
  Variable took : C -> list Z -> Prop.

  Hypothesis took_kept : forall c T given room stop c' taken room',
    took c T -> call c given room = Some (stop, c', taken, room') ->
    stop <> RRefused -> took c' (T ++ firstn taken given).
  Hypothesis took_end : forall c T given room c' taken room',
    took c T -> call c given room = Some (RDone, c', taken, room') ->
    data_ended data_of how c' (T ++ firstn taken given).
  (** The fourth condition on the function for the data: when it
      refuses, the bytes it has taken start no Deflate stream. *)
  Hypothesis took_refused : forall c T given room c' taken room',
    took c T -> call c given room = Some (RRefused, c', taken, room') ->
    forall more d u,
      inflate_as how ((T ++ firstn taken given) ++ more) <> Decoded d u.

  (** [T] starts no zlib stream: whatever bytes come after, the
      Milestone 2 decoder does not decode the whole. *)
  Definition no_stream (T : list Z) : Prop :=
    forall more d u, decode_zlib_as how (T ++ more) <> Zlib_decoded d u.

  Lemma check_part_bad c cmf flg Tb got given room before stop w' taken
      room' :
    header_ok cmf flg = true -> fdict_set flg = false ->
    data_ended data_of how c Tb -> length got < 4 ->
    check_part data_of c got given room before
    = Some (stop, w', taken, room') ->
    fst w' = ZBad ->
    exists t, taken = before + t /\
      no_stream ((cmf :: flg :: Tb ++ got) ++ firstn t given).
  Proof.
    intros Hh Hd En G. unfold check_part, fill.
    set (now := firstn (4 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length now <= 4 - length got)
      by (unfold now; rewrite length_firstn; lia).
    destruct (length (got ++ now) <? 4) eqn:L.
    - intro H. inversion H. subst. discriminate.
    - apply Nat.ltb_ge in L. rewrite length_app in L.
      assert (L4 : length (got ++ now) = 4) by (rewrite length_app; lia).
      destruct (msb_first (got ++ now) =? update 1 (data_of c))%Z eqn:Eq;
        intro H; inversion H; subst; intro Bad; [discriminate Bad|].
      exists (length now). split; [reflexivity|]. rewrite N.
      intros more d u.
      assert (Sh : ((cmf :: flg :: Tb ++ got) ++ now) ++ more
                   = cmf :: flg :: Tb ++ (got ++ now) ++ more)
        by (cbn [app]; now rewrite <- !app_assoc).
      rewrite Sh. unfold decode_zlib_as.
      destruct (forallb is_byteb (cmf :: flg :: Tb ++ (got ++ now) ++ more))
        eqn:B; [|discriminate].
      rewrite Hh, Hd. cbn [forallb] in B.
      apply andb_prop in B. destruct B as [_ B].
      apply andb_prop in B. destruct B as [_ B].
      rewrite (En _ B).
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
      rewrite length_app.
      destruct (length (got ++ now) + length more <? 4) eqn:F;
        [discriminate|].
      rewrite firstn_app, L4, Nat.sub_diag, firstn_O, app_nil_r.
      rewrite (firstn_all2 (got ++ now)) by lia. rewrite Eq. discriminate.
  Qed.

  Lemma data_part_bad c cmf flg Tb given room before stop w' taken room' :
    header_ok cmf flg = true -> fdict_set flg = false -> took c Tb ->
    data_part call data_of c given room before
    = Some (stop, w', taken, room') ->
    fst w' = ZBad ->
    exists t, taken = before + t /\
      no_stream ((cmf :: flg :: Tb) ++ firstn t given).
  Proof.
    intros Hh Hd Tk. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    destruct s.
    - intros H Bad.
      pose proof (took_end _ _ _ _ _ _ _ Tk E) as En.
      destruct (check_part_bad _ cmf flg _ [] _ _ _ _ _ _ _ Hh Hd En
                  ltac:(cbn; lia) H Bad) as [t [Et P]].
      exists (tk + t). split; [lia|].
      rewrite firstn_plus. rewrite app_nil_r in P.
      cbn [app] in P |- *. now rewrite <- app_assoc in P.
    - intro H. inversion H. subst. discriminate.
    - intros H Bad. inversion H. subst. exists tk. split; [reflexivity|].
      intros more d u. cbn [app]. unfold decode_zlib_as.
      destruct (forallb is_byteb _); [|discriminate].
      rewrite Hh, Hd.
      pose proof (took_refused _ _ _ _ _ _ _ Tk E more) as D.
      destruct (inflate_as how ((Tb ++ firstn tk given) ++ more))
        as [d0 u0| |] eqn:I; [|discriminate|discriminate].
      exfalso. exact (D d0 u0 eq_refl).
    - intro H. inversion H. subst. discriminate.
  Qed.

  Lemma id_part_bad (c : C) got given room before stop
      (w' : wrapped (C := C)) taken room' :
    id_part c got given room before = Some (stop, w', taken, room') ->
    fst w' <> ZBad.
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4); intro H; inversion H; discriminate.
  Qed.

  Lemma head_part_bad c got given room stop w' taken room' :
    length got < 2 -> took c [] ->
    head_part call data_of c got given room
    = Some (stop, w', taken, room') ->
    fst w' = ZBad -> no_stream (got ++ firstn taken given).
  Proof.
    intros G Tk. unfold head_part, fill.
    set (now := firstn (2 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length (got ++ now) <= 2)
      by (unfold now; rewrite length_app, length_firstn; lia).
    destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E.
    - intro H. inversion H. subst. discriminate.
    - intro H. inversion H. subst. discriminate.
    - destruct (header_ok cmf flg) eqn:Hh.
      + destruct (fdict_set flg) eqn:Hd; intros H Bad.
        * exfalso. exact (id_part_bad _ _ _ _ _ _ _ _ _ H Bad).
        * destruct (data_part_bad _ cmf flg [] _ _ _ _ _ _ _ Hh Hd Tk H Bad)
            as [t [Et P]].
          subst taken. rewrite firstn_plus, N, app_assoc, E. exact P.
      + intros H _. inversion H. subst. rewrite N, E.
        intros more d u. cbn [app]. unfold decode_zlib_as.
        destruct (forallb is_byteb _); [|discriminate].
        rewrite Hh. discriminate.
    - cbn [length] in Ln. lia.
  Qed.

  (** A call that comes to a refusal: the bytes taken start no zlib
      stream. *)
  Lemma call_comes_to_bad w T given room stop w' taken room' :
    at_place data_of how took w T -> fst w <> ZBad ->
    wrapped_call call data_of w given room = Some (stop, w', taken, room') ->
    fst w' = ZBad -> no_stream (T ++ firstn taken given).
  Proof.
    destruct w as [p c]. intros P NB H Bad. unfold at_place in P.
    cbn [fst snd] in P, NB.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - destruct P as [-> [G Tk]].
      exact (head_part_bad _ _ _ _ _ _ _ _ G Tk H Bad).
    - exfalso. exact (id_part_bad _ _ _ _ _ _ _ _ _ H Bad).
    - inversion H. subst. discriminate.
    - destruct P as [cmf [flg [Tb [-> [Hh [Hd Tk]]]]]].
      destruct (data_part_bad _ cmf flg Tb _ _ _ _ _ _ _ Hh Hd Tk H Bad)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - destruct P as [cmf [flg [Tb [-> [Hh [Hd [G En]]]]]]].
      destruct (check_part_bad _ cmf flg Tb _ _ _ _ _ _ _ _ Hh Hd En G H Bad)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - inversion H. subst. discriminate.
    - exfalso. now apply NB.
  Qed.

  Lemma no_stream_more T x : no_stream T -> no_stream (T ++ x).
  Proof. intros D more d u. rewrite <- app_assoc. apply D. Qed.

  Lemma calls_keep_bad w T w' T' :
    calls_take call data_of w T w' T' ->
    at_place data_of how took w T ->
    (fst w = ZBad -> no_stream T) ->
    fst w' = ZBad -> no_stream T'.
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intros P B Bad; [exact (B Bad)|].
    apply IH; [|  |exact Bad].
    - exact (call_keeps_place call data_of how took took_kept took_end
               _ _ _ _ _ _ _ _ P H).
    - intro Bad1. destruct w as [p c].
      destruct (zplace_bad_dec p) as [Ep|Np].
      + subst p. apply no_stream_more. exact (B eq_refl).
      + exact (call_comes_to_bad _ _ _ _ _ _ _ _ P Np H Bad1).
  Qed.

  (** **When the calls refuse, the bytes taken in all start no zlib
      stream:** the Milestone 2 decoder, given them with any bytes
      after, does not decode the whole. *)
  Theorem refusal_is_no_stream c0 c' T :
    took c0 [] ->
    calls_take call data_of (ZHead [], c0) [] (ZBad, c') T ->
    no_stream T.
  Proof.
    intros Tk H.
    assert (P : at_place data_of how took (ZHead [], c0) [])
      by (unfold at_place; cbn; repeat split; [lia | exact Tk]).
    exact (calls_keep_bad _ _ _ _ H P ltac:(discriminate) eq_refl).
  Qed.
End RefuseWrapped.

(** ** Over the function of [Call.v] *)

Section Slow.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  (** **A refusal, for any calls.**  The function of [Room.v] in the
      decided shape, taking at a refusal the fewest bytes on which the
      item is refused, with the zlib stream around it.  From the start,
      the caller gives what bytes it will at each call, with what room
      it will.  When a call refuses, the bytes taken in all start no
      zlib stream: the Milestone 2 decoder, given them with any bytes
      after, does not decode the whole. *)
  Theorem refusal_starts_no_zlib_stream c' T :
    calls_take (call_slow how r true) data_s (ZHead [], shaped_start) []
      (ZBad, c') T ->
    no_stream how T.
  Proof.
    exact (refusal_is_no_stream (call_slow how r true) data_s how
             (took2 how)
             (took2_kept how rd Hfollows Hcovers Hun r true)
             (took2_end how rd Hfollows Hcovers Hun r true)
             (took2_refused how rd Hfollows Hcovers Hun r)
             shaped_start c' T (took2_start how)).
  Qed.
End Slow.

(** **The function that the trial runs.**  From its start, whatever
    bytes and room the caller gives at each call: when a call refuses,
    the Milestone 2 decoder, given the bytes taken in all with any
    bytes after, does not decode the whole.  By zlib's reading of
    Deflate. *)
Theorem zlib_refusal_starts_no_zlib_stream_f c' T :
  calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
    (ZBad, c') T ->
  forall more d u,
    decode_zlib_as zlib_checks (T ++ more) <> Zlib_decoded d u.
Proof.
  intros Calls. unfold wrapped_start_f in Calls.
  destruct (calls_take_same (call_slow zlib_checks as_zlib true)
              (call_fast zlib_checks as_zlib true) data_s data_f shaped_fast
              (call_fast_same zlib_checks as_zlib true) data_f_same
              _ _ _ _ Calls (ZHead []) shaped_start eq_refl)
    as [c1 [_ Calls1]].
  cbn [fst] in Calls1.
  exact (refusal_starts_no_zlib_stream zlib_checks zlib_1_4
           zlib_checks_follow zlib_checks_cover zlib_unambiguous as_zlib
           c1 T Calls1).
Qed.

(** The same by the specification's relation: **no zlib stream starts
    with the bytes taken,** as [zlib_1_4_stream] of the trusted text
    says what a zlib stream is. *)
Corollary refused_bytes_start_no_zlib_stream c' T :
  calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
    (ZBad, c') T ->
  forall more d, ~ zlib_1_4_stream (T ++ more) d.
Proof.
  intros Calls more d S.
  apply (zlib_refusal_starts_no_zlib_stream_f c' T Calls more d
           (length (T ++ more))).
  pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 (T ++ more) d []
                zlib_checks_cover zlib_unambiguous S ltac:(constructor))
    as D.
  rewrite app_nil_r in D. exact D.
Qed.

(** ** That there are such calls

    Run by Rocq's kernel: the stream of the letter "a" with a wrong
    check value, in two calls, is refused with its nine bytes taken;
    and a header that is no header is refused with two. *)
Definition of_a_wrong : list Z := [120; 156; 75; 4; 0; 0; 98; 0; 99]%Z.

Example a_wrong_check_in_two_calls :
  exists c',
    calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
      (ZBad, c') of_a_wrong.
Proof.
  assert (X : option_map (fun x => (fst (fst x), snd x))
                (run_calls true wrapped_start_f []
                   [(firstn 3 of_a_wrong, 10); (skipn 3 of_a_wrong, 10)])
              = Some (ZBad, of_a_wrong))
    by (vm_compute; reflexivity).
  destruct (run_calls true wrapped_start_f []
              [(firstn 3 of_a_wrong, 10); (skipn 3 of_a_wrong, 10)])
    as [[[p c'] T']|] eqn:E; [|discriminate].
  cbn [option_map fst snd] in X. injection X as Ep ET. subst p T'.
  exists c'. exact (run_calls_take _ _ _ _ _ _ E).
Qed.

Example a_wrong_header_in_two_calls :
  exists c',
    calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
      (ZBad, c') [120; 157]%Z.
Proof.
  assert (X : option_map (fun x => (fst (fst x), snd x))
                (run_calls true wrapped_start_f []
                   [([120]%Z, 10); ([157; 75; 4]%Z, 10)])
              = Some (ZBad, [120; 157]%Z))
    by (vm_compute; reflexivity).
  destruct (run_calls true wrapped_start_f []
              [([120]%Z, 10); ([157; 75; 4]%Z, 10)])
    as [[[p c'] T']|] eqn:E; [|discriminate].
  cbn [option_map fst snd] in X. injection X as Ep ET. subst p T'.
  exists c'. exact (run_calls_take _ _ _ _ _ _ E).
Qed.

(** ** A request for a dictionary

    The third answer that is for good.  **When the calls ask for a
    dictionary, the bytes taken are a zlib header that names one, and
    its identifier:** the Milestone 2 decoder, given them with any
    bytes after, says the same identifier is needed.  It needs nothing
    of the function for the data, which has not been called by then. *)
Section DictWrapped.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.
  Variable how : checks.

  (** What a place in the header or the identifier says of the bytes
      taken so far. *)
  Definition id_place (w : wrapped (C := C)) (T : list Z) : Prop :=
    match fst w with
    | ZHead got => T = got /\ length got < 2
    | ZId got =>
        exists cmf flg, T = cmf :: flg :: got /\
          header_ok cmf flg = true /\ fdict_set flg = true /\ length got < 4
    | ZAsked id =>
        exists cmf flg got, T = cmf :: flg :: got /\
          header_ok cmf flg = true /\ fdict_set flg = true /\
          length got = 4 /\ id = msb_first got
    | _ => True
    end.

  Lemma id_part_id (c : C) cmf flg got given room before stop
      (w' : wrapped (C := C)) taken room' :
    header_ok cmf flg = true -> fdict_set flg = true -> length got < 4 ->
    id_part c got given room before = Some (stop, w', taken, room') ->
    exists t, taken = before + t /\
      id_place w' ((cmf :: flg :: got) ++ firstn t given).
  Proof.
    intros Hh Hd G. unfold id_part, fill.
    set (now := firstn (4 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length now <= 4 - length got)
      by (unfold now; rewrite length_firstn; lia).
    destruct (length (got ++ now) <? 4) eqn:L;
      intro H; inversion H; subst; exists (length now);
      (split; [reflexivity|]); rewrite N; unfold id_place; cbn [fst].
    - apply Nat.ltb_lt in L. exists cmf, flg. now repeat split.
    - apply Nat.ltb_ge in L. rewrite length_app in L.
      exists cmf, flg, (got ++ now). repeat split; try assumption.
      rewrite length_app. lia.
  Qed.

  Lemma data_part_no_id c given room before stop w' taken room' T :
    data_part call data_of c given room before
    = Some (stop, w', taken, room') ->
    id_place w' T.
  Proof.
    unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|]; [|discriminate].
    destruct s; try (intro H; inversion H; exact Logic.I).
    unfold check_part. destruct (fill 4 [] (skipn tk given)) as [got' n].
    destruct (length got' <? 4); [intro H; inversion H; exact Logic.I|].
    destruct (_ =? _)%Z; intro H; inversion H; exact Logic.I.
  Qed.

  Lemma head_part_id c got given room stop w' taken room' :
    length got < 2 ->
    head_part call data_of c got given room
    = Some (stop, w', taken, room') ->
    id_place w' (got ++ firstn taken given).
  Proof.
    intros G. unfold head_part, fill.
    set (now := firstn (2 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length (got ++ now) <= 2)
      by (unfold now; rewrite length_app, length_firstn; lia).
    destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E.
    - intro H. inversion H. subst. rewrite N, E.
      unfold id_place. cbn [fst]. split; [reflexivity | cbn; lia].
    - intro H. inversion H. subst. rewrite N, E.
      unfold id_place. cbn [fst]. split; [reflexivity | cbn; lia].
    - destruct (header_ok cmf flg) eqn:Hh.
      + destruct (fdict_set flg) eqn:Hd; intro H.
        * destruct (id_part_id _ cmf flg [] _ _ _ _ _ _ _ Hh Hd
                      ltac:(cbn; lia) H) as [t [Et P]].
          subst taken. rewrite firstn_plus, N, app_assoc, E. exact P.
        * exact (data_part_no_id _ _ _ _ _ _ _ _ _ H).
      + intro H. inversion H. exact Logic.I.
    - cbn [length] in Ln. lia.
  Qed.

  Lemma call_keeps_id w T given room stop w' taken room' :
    id_place w T ->
    wrapped_call call data_of w given room = Some (stop, w', taken, room') ->
    id_place w' (T ++ firstn taken given).
  Proof.
    destruct w as [p c]. intros P H. unfold id_place in P. cbn [fst] in P.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - destruct P as [-> G]. exact (head_part_id _ _ _ _ _ _ _ _ G H).
    - destruct P as [cmf [flg [-> [Hh [Hd G]]]]].
      destruct (id_part_id _ cmf flg _ _ _ _ _ _ _ _ Hh Hd G H)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - inversion H. subst. cbn [firstn]. rewrite app_nil_r.
      unfold id_place. cbn [fst]. exact P.
    - exact (data_part_no_id _ _ _ _ _ _ _ _ _ H).
    - unfold check_part in H. destruct (fill 4 got given) as [got' n].
      destruct (length got' <? 4); [inversion H; exact Logic.I|].
      destruct (_ =? _)%Z; inversion H; exact Logic.I.
    - inversion H. exact Logic.I.
    - inversion H. exact Logic.I.
  Qed.

  Lemma calls_keep_id w T w' T' :
    calls_take call data_of w T w' T' -> id_place w T -> id_place w' T'.
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intro P; [exact P|].
    exact (IH (call_keeps_id _ _ _ _ _ _ _ _ P H)).
  Qed.

  (** **When the calls ask for a dictionary,** the Milestone 2 decoder,
      given the bytes taken in all with any bytes after, says that a
      dictionary with the same identifier is needed. *)
  Theorem request_names_a_dictionary c0 c' T id more :
    calls_take call data_of (ZHead [], c0) [] (ZAsked id, c') T ->
    forallb is_byteb (T ++ more) = true ->
    decode_zlib_as how (T ++ more) = Needs_dictionary id.
  Proof.
    intros H B.
    assert (P : id_place (ZHead [], c0) [])
      by (unfold id_place; cbn; split; [reflexivity | lia]).
    pose proof (calls_keep_id _ _ _ _ H P) as Q.
    unfold id_place in Q. cbn [fst] in Q.
    destruct Q as [cmf [flg [got [-> [Hh [Hd [G ->]]]]]]].
    unfold decode_zlib_as. rewrite B. cbn [app]. rewrite Hh, Hd.
    rewrite length_app.
    destruct (length got + length more <? 4) eqn:F;
      [apply Nat.ltb_lt in F; lia|].
    rewrite firstn_app, G, Nat.sub_diag, firstn_O, app_nil_r.
    now rewrite firstn_all2 by lia.
  Qed.
End DictWrapped.

(** By the trusted text, of the function that the trial runs: the
    bytes taken are in [names_dictionary] with the identifier asked
    for. *)
Corollary request_names_a_dictionary_f exact c' T id :
  calls_take (call_fast zlib_checks as_zlib exact) data_f wrapped_start_f []
    (ZAsked id, c') T ->
  forallb is_byteb T = true ->
  names_dictionary T id.
Proof.
  intros Calls B.
  apply (decode_zlib_as_dictionary zlib_checks T id (forallb_all_bytes _ B)).
  rewrite <- (app_nil_r T) at 1.
  apply (request_names_a_dictionary (call_fast zlib_checks as_zlib exact)
           data_f zlib_checks shaped_start_f c' T id []);
    [exact Calls | now rewrite app_nil_r].
Qed.

Example a_request_in_two_calls :
  exists c',
    calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
      (ZAsked 16909060, c') [120; 187; 1; 2; 3; 4]%Z.
Proof.
  assert (X : option_map (fun x => (fst (fst x), snd x))
                (run_calls true wrapped_start_f []
                   [([120; 187; 1]%Z, 10); ([2; 3; 4; 75; 4]%Z, 10)])
              = Some (ZAsked 16909060, [120; 187; 1; 2; 3; 4]%Z))
    by (vm_compute; reflexivity).
  destruct (run_calls true wrapped_start_f []
              [([120; 187; 1]%Z, 10); ([2; 3; 4; 75; 4]%Z, 10)])
    as [[[p c'] T']|] eqn:E; [|discriminate].
  cbn [option_map fst snd] in X. injection X as Ep ET. subst p T'.
  exists c'. exact (run_calls_take _ _ _ _ _ _ E).
Qed.
