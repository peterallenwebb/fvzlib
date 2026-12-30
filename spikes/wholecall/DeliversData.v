(** * A call for the Deflate data keeps back no data it must write

    Of the function for the data of [spikes/shortread], a call at a
    time: a call that wants input, or stops for want of room, has kept
    back no data of whole blocks, and no data of a stored block so far,
    unless it stopped for want of room.  These are rules 25 and 26 of
    [InflateStream.v], said of the bytes taken and the data kept:
    [data_delivers]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Needs Room RoomEnd Fast FastRoom Call CallEnd
  CallTook CallRefuse CallAny ZCall ZCallOne.
Require InflateStream.
Require Import DeliversItems DeliversSeen.
Import ListNotations.

Local Abbreviation reads := (Resume.reads Items.ended (item zlib_checks)).

(** What is written and the data agree as far as both go. *)
Definition agree (D O : list Z) : Prop :=
  firstn (length D) O = firstn (length O) D.

Lemma prefixes_agree (D O x y L : list Z) :
  O ++ x = L -> D ++ y = L -> agree D O.
Proof.
  intros EO ED. unfold agree.
  assert (HO : O = firstn (length O) L)
    by (rewrite <- EO, firstn_app, Nat.sub_diag, firstn_O, app_nil_r;
        now rewrite firstn_all).
  assert (HD : D = firstn (length D) L)
    by (rewrite <- ED, firstn_app, Nat.sub_diag, firstn_O, app_nil_r;
        now rewrite firstn_all).
  transitivity (firstn (Nat.min (length D) (length O)) L).
  - rewrite <- firstn_firstn. f_equal. exact HO.
  - rewrite Nat.min_comm, <- firstn_firstn. f_equal. now symmetry.
Qed.

(** The two rules, of the Deflate bytes used [B] and the data written
    [O].  [full]: the call stopped for want of room. *)
Definition both (B O : list Z) (full : Prop) : Prop :=
  (forall D rest,
     InflateStream.through_block (bits_of_bytes B) [] ([] ++ D) rest ->
     agree D O /\ (length D <= length O \/ full)) /\
  (forall D,
     InflateStream.stored_so_far (bits_of_bytes B) [] ([] ++ D) ->
     agree D O /\ (length D <= length O \/ full)).

Lemma both_weaken B O (full full' : Prop) :
  (full -> full') -> both B O full -> both B O full'.
Proof.
  intros W [A1 A2]. split.
  - intros D rest Th. destruct (A1 D rest Th) as [Ag [L|F]]; auto.
  - intros D So. destruct (A2 D So) as [Ag [L|F]]; auto.
Qed.

(** Any reading of the bits used reaches data that agrees with what is
    written. *)
Lemma seen_agrees k held failed B q D rest :
  seen (k, held, failed) B ->
  reads (Block, []) (bits_of_bytes B) (q, D) rest ->
  agree D (written k).
Proof.
  intros [_ [held0 J]] R.
  destruct (reads_order _ _ _ _ _ _ J R) as [X|X];
    destruct (reads_extends _ _ _ _ _ X) as [more E]; cbn [snd] in E.
  - unfold all_data in E.
    eapply (prefixes_agree D (written k) (pending k ++ more) [] D);
      [now rewrite app_assoc | apply app_nil_r].
  - unfold all_data in E.
    eapply (prefixes_agree D (written k) (pending k) more);
      [reflexivity | now symmetry].
Qed.

(** A call that wants input, with all that the data it has read written:
    any reading of the bits used reaches no more data than is written. *)
Lemma wants_has_all p O held B q D rest :
  reads (Block, []) (bits_of_bytes B) (p, O) held ->
  item_z zlib_checks (p, O) held = Short ->
  reads (Block, []) (bits_of_bytes B) (q, D) rest ->
  length D <= length O.
Proof.
  intros R Sh R2.
  destruct (reads_order _ _ _ _ _ _ R R2) as [X|X].
  - inversion X as [|? ? s1 b1 ? ? En It R3]; subst; [lia|].
    exfalso.
    eapply item_z_not_short; [exact It | exact Sh].
  - destruct (reads_extends _ _ _ _ _ X) as [more E]. cbn [snd] in E.
    rewrite E, length_app. lia.
Qed.

Theorem data_delivers exact c Tb given room stop c' tk rm :
  seen c Tb ->
  call_slow zlib_checks as_zlib exact c given room = Some (stop, c', tk, rm) ->
  stop = RWants \/ stop = RFull ->
  both (Tb ++ firstn tk given) (data_s c') (stop = RFull).
Proof.
  intros Sn C St.
  assert (NR : stop <> RRefused) by (destruct St; subst; discriminate).
  pose proof (seen_kept exact _ _ _ _ _ _ _ _ Sn C NR) as Sn'.
  destruct c' as [[k' held'] failed']. cbn [data_s].
  assert (Enough : forall q D rest,
            reads (Block, []) (bits_of_bytes (Tb ++ firstn tk given)) (q, D)
              rest ->
            agree D (written k') /\
            (length D <= length (written k') \/ stop = RFull)).
  { intros q D rest R. split; [exact (seen_agrees _ _ _ _ _ _ _ Sn' R)|].
    destruct St as [->| ->]; [|right; reflexivity].
    left.
    destruct c as [[k held] failed].
    destruct Sn as [[[Ef [F _]] _] _]. subst failed.
    destruct Sn' as [[[Ef' [_ Tk']] _] _]. subst failed'.
    pose proof C as C0. unfold call_slow, shaped_call in C.
    destruct (room_call zlib_checks as_zlib k held given room)
      as [[[[stop0 k0] rest0] room0]|] eqn:Un; [|discriminate].
    assert (A : stop0 = RWants /\ k0 = k' /\ held' = rest0).
    { destruct stop0; inversion C; subst; repeat split; reflexivity. }
    destruct A as [-> [-> ->]].
    destruct k as [[[p out] pend] far]. unfold room_call in Un.
    destruct (go_room_wants _ _ _ _ _ _ _ _ _ _ _ _ Un) as [Ep Sh].
    pose proof (go_room_wants_near _ _ _ _ _ _ _ _ _ _ _ Un) as Near.
    destruct (Tk' Near) as [R' _]. unfold all_data in R'.
    rewrite Ep, app_nil_r in R'.
    exact (wants_has_all _ _ _ _ _ _ _ R' Sh R). }
  split.
  - intros D rest Th. destruct (through_reads _ _ _ _ Th) as [q R].
    exact (Enough _ _ _ R).
  - intros D So.
    destruct (stored_so_far_reads _ _ _ So) as [last [todo [_ R]]].
    exact (Enough _ _ _ R).
Qed.
