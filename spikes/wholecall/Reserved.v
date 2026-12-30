(** * Every run of the function refuses a first block of no type at once

    Obligation 27 of [InflateStream.v], of [spikes/streamobligations]:
    at the start of a raw stream, or after the two bytes of a header
    that asks for no dictionary, the call that has the first byte of
    the Deflate data in hand, when the type of its block is the
    reserved one, uses up to that byte and no more, writes nothing,
    asks for no memory and returns [Z_DATA_ERROR].

    **Every run of [whole_call] from the start, on a zlib stream or on
    a raw one, keeps it:** [run_refuses_reserved].

    How.  Until a byte of the Deflate data has been taken, the function
    for the data is at its start: [fresh] for a zlib stream and
    [fresh_c] for a raw one say so of every state a run comes to.  From
    its start, given a byte of the reserved type, it refuses having
    taken that byte: [start_refuses].  Given any other byte it takes
    it, so that the first byte of the data is never looked at twice:
    [start_takes]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts
  ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd ZCall
  ZCallOne CallTook CallRefuse CallAny Whole WholeFacts WholeMeets WholeRaw.
Require InflateStream.
Import ListNotations.

Module S := InflateStream.

Local Abbreviation Cs := (shaped (K := kept_state)).
Local Abbreviation zc := zlib_checks.

(** ** The first three bits of the data *)

Lemma first_bits b more :
  exists x0 x1 x2 tail,
    bits_of_bytes (b :: more) = x0 :: x1 :: x2 :: tail /\
    length tail = 5 + 8 * length more /\
    (S.reserved_block b <-> x1 = true /\ x2 = true).
Proof.
  set (n := Z.to_nat b).
  exists (Nat.testbit n 0), (Nat.testbit n 1), (Nat.testbit n 2),
    (map (Nat.testbit n) (seq 3 5) ++ bits_of_bytes more).
  split; [reflexivity|]. split.
  - rewrite length_app, length_map, length_seq, bits_of_bytes_length.
    reflexivity.
  - unfold S.reserved_block.
    change (bits_of_bytes [b]) with (map (Nat.testbit n) (seq 0 8) ++ []).
    cbn [seq map app skipn firstn].
    split.
    + intro H. split.
      * exact (f_equal (fun l => nth 0 l false) H).
      * exact (f_equal (fun l => nth 1 l false) H).
    + intros [H1 H2]. rewrite H1, H2. reflexivity.
Qed.

Lemma reserved_dec b : {S.reserved_block b} + {~ S.reserved_block b}.
Proof. unfold S.reserved_block. apply (list_eq_dec Bool.bool_dec). Qed.

(** The item at the start of a block, by the two bits of its type. *)
Lemma block_item x0 x1 x2 tail :
  item_z zc (Block, []) (x0 :: x1 :: x2 :: tail) =
  match x1, x2 with
  | true, true => Bad
  | false, false => Ok ((Lengths x0, []), tail)
  | true, false =>
      Ok ((Symbols x0 fixed_litlen_table fixed_dist_table, []), tail)
  | false, true => Ok ((Tables x0, []), tail)
  end.
Proof. destruct x1, x2; reflexivity. Qed.

(** ** The function for the data, from its start *)

(** Its first step. *)
Lemma go_room_block f bits room :
  go_room zc as_zlib (S f) Block [] [] false bits room =
  match item_z zc (Block, []) bits with
  | Short => Some (RWants, (Block, [], [], false), bits, room)
  | Bad => Some (RRefused, (Block, [], [], false), bits, room)
  | Ok ((p', out'), bits') => go_room zc as_zlib f p' [] out' false bits' room
  end.
Proof.
  cbn [go_room]. cbv zeta. cbn [length]. rewrite Nat.min_0_r.
  cbn [firstn skipn app length]. rewrite Nat.sub_0_r.
  cbn [Items.ended fst as_zlib reads_on stored_waits far_waits is_data
       negb orb andb].
  destruct (item_z zc (Block, []) bits) as [[[p' out'] bits']| |];
    [reflexivity | reflexivity |].
  destruct (room =? 0); reflexivity.
Qed.

Lemma bits_div (l : list Z) : length (bits_of_bytes l) / 8 = length l.
Proof.
  rewrite bits_of_bytes_length, Nat.mul_comm. apply Nat.div_mul. discriminate.
Qed.

(** Given nothing, it waits where it is. *)
Lemma start_none room :
  slow shaped_start [] room = Some (RWants, shaped_start, 0, room).
Proof.
  unfold slow, call_slow, shaped_call, shaped_start, room_call, room_start.
  cbn [app bits_of_bytes flat_map length]. rewrite go_room_block.
  reflexivity.
Qed.

(** **Given a byte of the reserved type, it refuses, having taken that
    byte and written nothing.** *)
Lemma start_refuses b more room :
  S.reserved_block b ->
  slow shaped_start (b :: more) room
  = Some (RRefused, (room_start, [], true), 1, room).
Proof.
  intro R. destruct (first_bits b more) as (x0 & x1 & x2 & tail & E & L & Rv).
  destruct (proj1 Rv R) as [-> ->].
  assert (Un : room_call zc as_zlib room_start [] (b :: more) room
               = Some (RRefused, room_start, bits_of_bytes (b :: more), room)).
  { unfold room_call, room_start. cbn [app].
    rewrite go_room_block, E, block_item. reflexivity. }
  assert (R0 : refused_slow zc room_start [] = false) by reflexivity.
  assert (R1 : forall t, refused_slow zc room_start (x0 :: true :: true :: t)
                         = true).
  { intro t. unfold refused_slow, room_start. rewrite block_item.
    reflexivity. }
  unfold slow, call_slow, shaped_call, shaped_start. cbv beta iota.
  rewrite Un. cbv beta iota zeta.
  rewrite bits_div, Nat.min_id, bits_of_bytes_length, !Nat.sub_diag.
  cbn [length least_refused Nat.add Nat.mul firstn]. rewrite R0.
  destruct (length more) as [|m]; cbn [least_refused]; [reflexivity|].
  rewrite E. cbn [Nat.add Nat.mul firstn]. rewrite R1. reflexivity.
Qed.

(** **Given any other byte, it takes it.** *)
Lemma start_takes b more room stop (c' : Cs) taken room' :
  ~ S.reserved_block b ->
  slow shaped_start (b :: more) room = Some (stop, c', taken, room') ->
  1 <= taken.
Proof.
  intros NR. destruct (first_bits b more) as (x0 & x1 & x2 & tail & E & L & Rv).
  unfold slow, call_slow, shaped_call, shaped_start. cbv beta iota.
  destruct (room_call zc as_zlib room_start [] (b :: more) room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  assert (Lr : length rest <= 5 + 8 * length more).
  { unfold room_call, room_start in Un. cbn [app] in Un.
    rewrite go_room_block, E, block_item in Un.
    assert (Go : exists p' f,
              good (p', @nil Z) /\
              go_room zc as_zlib f p' [] [] false tail room
              = Some (stop0, k0, rest, room0)).
    { destruct x1, x2.
      - exfalso. apply NR. apply Rv. split; reflexivity.
      - eexists _, _. split; [|exact Un].
        exact (item_good zc zlib_1_4 zlib_checks_follow zlib_unambiguous
                 (Block, []) (x0 :: true :: false :: tail) _ tail I eq_refl).
      - eexists _, _. split; [|exact Un]. exact I.
      - eexists _, _. split; [|exact Un]. exact I. }
    destruct Go as (p' & f & G & Go).
    destruct (go_room_end zc zlib_1_4 zlib_checks_follow zlib_unambiguous
                as_zlib _ _ _ _ _ _ _ _ _ _ _ G Go) as [_ [front Ef]].
    rewrite Ef, length_app in L. lia. }
  assert (Ut : Nat.min (length (b :: more)) (length rest / 8) <= length more).
  { assert (length rest / 8 < S (length more))
      by (apply Nat.Div0.div_lt_upper_bound; clear - Lr; lia).
    lia. }
  cbv zeta.
  set (u := Nat.min (length (b :: more)) (length rest / 8)) in *.
  assert (Ln : length (b :: more) = S (length more)) by reflexivity.
  set (n := length (b :: more)) in *. clearbody u. clearbody n.
  intro H. destruct stop0; injection H as _ _ Et _; lia.
Qed.

(** The three ways a call from the start can go. *)
Lemma start_call given room stop (c' : Cs) taken room' :
  slow shaped_start given room = Some (stop, c', taken, room') ->
  (given = [] /\ stop = RWants /\ c' = shaped_start /\ taken = 0)
  \/ (exists b more, given = b :: more /\ S.reserved_block b /\
        stop = RRefused /\ c' = (room_start, [], true) /\ taken = 1)
  \/ (exists b more, given = b :: more /\ ~ S.reserved_block b /\ 1 <= taken).
Proof.
  intro H. destruct given as [|b more].
  - rewrite start_none in H. inversion H. left. repeat split; reflexivity.
  - right. destruct (reserved_dec b) as [R|NR].
    + rewrite (start_refuses _ _ _ R) in H. inversion H. left.
      exists b, more. split; [reflexivity|]. split; [exact R|].
      repeat split; reflexivity.
    + right. exists b, more. split; [reflexivity|]. split; [exact NR|].
      exact (start_takes _ _ _ _ _ _ _ NR H).
Qed.

(** ** A raw stream *)

(** The bytes taken begin with a byte that is not of the reserved
    type. *)
Definition started_c (T : list Z) : Prop :=
  exists b rest, T = b :: rest /\ ~ S.reserved_block b.

(** What holds of the function for the data and the bytes it has taken:
    it has refused; or it has taken nothing and is at its start; or the
    first byte it took is not of the reserved type. *)
Definition fresh_c (c : Cs) (T : list Z) : Prop :=
  snd c = true \/ (T = [] /\ c = shaped_start) \/ started_c T.

Lemma slow_keeps_fresh (c : Cs) T given room stop (c' : Cs) taken room' :
  fresh_c c T -> slow c given room = Some (stop, c', taken, room') ->
  fresh_c c' (T ++ firstn taken given).
Proof.
  intros [F | [[-> ->] | (b & rest & -> & NR)]] H.
  - rewrite (failed_call _ _ _ F) in H. inversion H; subst. left. exact F.
  - destruct (start_call _ _ _ _ _ _ H)
      as [(-> & -> & -> & ->)
         | [(b & more & -> & R & -> & -> & ->)
           | (b & more & -> & NR & L)]].
    + right. left. split; reflexivity.
    + left. reflexivity.
    + right. right. destruct taken as [|t]; [lia|].
      exists b, (firstn t more). split; [reflexivity | exact NR].
  - right. right. exists b, (rest ++ firstn taken given).
    split; [reflexivity | exact NR].
Qed.

(** Every state a run of a raw stream comes to. *)
Lemma ran_fresh_c h s :
  ran S.Raw h s -> (forall e, In e h -> all_bytes (S.given (fst e))) ->
  exists c, rbase h s c /\ rfin h s c /\ fresh_c c (S.all_used h).
Proof.
  induction 1 as [|h s c a s' R IH H]; intro B.
  - exists shaped_start. split; [exact start_base|].
    split; [split; [intros e [] | intros _ e []]|].
    right. left. split; reflexivity.
  - destruct IH as [c0 [T [Fn Fr]]];
      [intros e Ie; apply B; apply in_or_app; now left|].
    assert (Bg : all_bytes (S.all_used h ++ S.given c)).
    { apply Forall_app. split.
      - apply used_bytes. intros e Ie. apply B. apply in_or_app. now left.
      - exact (B (c, a) ltac:(apply in_or_app; right; now left)). }
    rewrite all_used_snoc. unfold S.taken. cbn [fst snd].
    destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
      as [[_ [T' [Fn' [_ [U0 _]]]]]
         |[_ [stop [c' [tk [rm [more [E [_ [T' [Fn' [Eu _]]]]]]]]]]]].
    + exists c0. split; [exact T' | split; [exact Fn'|]].
      rewrite U0. cbn [firstn]. rewrite app_nil_r. exact Fr.
    + exists c'. split; [exact T' | split; [exact Fn'|]].
      rewrite Eu. exact (slow_keeps_fresh _ _ _ _ _ _ _ _ Fr E).
Qed.

(** **Every call of a raw stream keeps obligation 27.** *)
Theorem raw_call_refuses_reserved h s c a s' b more :
  ran S.Raw h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  (forall e', In e' h -> ~ S.final (S.ret (snd e'))) ->
  S.all_used h ++ S.given c = b :: more -> S.reserved_block b ->
  S.ret a = S.Z_DATA_ERROR /\
  length (S.all_used (h ++ [(c, a)])) = 1 /\
  S.all_written (h ++ [(c, a)]) = [] /\ S.asked a = false.
Proof.
  intros Rn H Bs Nf E R.
  assert (Bh : forall e, In e h -> all_bytes (S.given (fst e)))
    by (intros e Ie; apply Bs; apply in_or_app; now left).
  destruct (ran_fresh_c _ _ Rn Bh) as [c0 [T [Fn Fr]]].
  assert (Bg : all_bytes (S.all_used h ++ S.given c)).
  { apply Forall_app. split.
    - now apply used_bytes.
    - exact (Bs (c, a) ltac:(apply in_or_app; right; now left)). }
  destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
    as [[Wm _]
       |[_ [stop [c' [tk [rm [mw
          [Ec [Em [T' [_ [Eu [Ew [Ea [_ [_ Cases]]]]]]]]]]]]]]]].
  { exfalso. destruct (b_refused _ _ _ T Wm) as [e [Ie Re]].
    apply (Nf e Ie). unfold S.final. rewrite Re. auto. }
  (* the state is at its start, with nothing taken *)
  assert (St : S.all_used h = [] /\ c0 = shaped_start).
  { destruct Fr as [F | [X | (b' & rest & Eb & NR)]].
    - exfalso. destruct (b_failed _ _ _ T F) as [e [Ie Re]].
      apply (Nf e Ie). unfold S.final. rewrite Re. auto.
    - exact X.
    - exfalso. rewrite Eb in E. cbn [app] in E. inversion E; subst.
      contradiction. }
  destruct St as [U0 ->]. rewrite U0 in E. cbn [app] in E.
  rewrite E, (start_refuses _ _ _ R) in Ec. injection Ec as Es Ec Et _.
  subst stop c' tk. cbv in Em. subst mw.
  assert (As : S.asked a = false) by (rewrite Ea; apply asks_refused).
  split; [|split; [|split; [|exact As]]].
  - destruct Cases as [[At _] | [_ [Rt _]]];
      [rewrite As in At; discriminate | rewrite Rt; reflexivity].
  - rewrite all_used_snoc, U0. unfold S.taken. cbn [fst snd app].
    rewrite Eu, E. reflexivity.
  - rewrite all_written_snoc, (b_written _ _ _ T). cbn [snd].
    rewrite Ew. reflexivity.
Qed.

(** ** A zlib stream *)

(** The bytes taken are a header and a byte that is not of the reserved
    type, and perhaps more. *)
Definition started (T : list Z) : Prop :=
  exists cmf flg b rest, T = cmf :: flg :: b :: rest /\ ~ S.reserved_block b.

Lemma started_more T x : started T -> started (T ++ x).
Proof.
  intros (cmf & flg & b & rest & -> & N). exists cmf, flg, b, (rest ++ x).
  split; [reflexivity | exact N].
Qed.

(** What holds of a place and the bytes taken.  In the header, and in
    the data before a byte of it is taken, the function for the data is
    at its start. *)
Definition fresh (w : wrapped (C := Cs)) (T : list Z) : Prop :=
  match fst w with
  | ZHead got => T = got /\ length got < 2 /\ snd w = shaped_start
  | ZId _ =>
      exists cmf flg rest, T = cmf :: flg :: rest /\ fdict_set flg = true
  | ZBody =>
      (exists cmf flg, T = [cmf; flg] /\ snd w = shaped_start) \/ started T
  | ZCheck _ => started T
  | _ => True
  end.

Lemma fresh_start : fresh (ZHead [], shaped_start) [].
Proof. split; [reflexivity | split; [cbn; lia | reflexivity]]. Qed.

Lemma check_part_to (c : Cs) got given room before stop w' taken room' :
  check_part data_s c got given room before = Some (stop, w', taken, room') ->
  (exists n, taken = before + n) /\ forall T, started T -> fresh w' T.
Proof.
  unfold check_part, fill. cbv beta iota zeta.
  destruct (length (got ++ firstn (4 - length got) given) <? 4);
    [|destruct (msb_first (got ++ firstn (4 - length got) given)
                =? update 1 (data_s c))%Z];
    intro H; inversion H; subst; (split; [eexists; reflexivity|]);
    intros T St; unfold fresh; cbn [fst]; first [exact St | exact I].
Qed.

Lemma id_part_to (c : Cs) got given room before stop w' taken room' :
  id_part c got given room before = Some (stop, w', taken, room') ->
  (exists n, taken = before + n) /\
  forall T, (exists cmf flg rest, T = cmf :: flg :: rest /\
               fdict_set flg = true) -> fresh w' T.
Proof.
  unfold id_part, fill. cbv beta iota zeta.
  destruct (length (got ++ firstn (4 - length got) given) <? 4);
    intro H; inversion H; subst; (split; [eexists; reflexivity|]);
    intros T P; unfold fresh; cbn [fst]; first [exact P | exact I].
Qed.

(** The data, once a byte of it that is not of the reserved type has
    been taken. *)
Lemma data_part_started (c : Cs) T given room before stop w' taken room' :
  started T ->
  data_part slow data_s c given room before = Some (stop, w', taken, room') ->
  fresh w' T.
Proof.
  intros St. unfold data_part.
  destruct (slow c given room) as [[[[s c'] tk] rm]|]; [|discriminate].
  destruct s; intro H.
  - exact (proj2 (check_part_to _ _ _ _ _ _ _ _ _ H) _ St).
  - inversion H; subst. unfold fresh. cbn [fst]. right. exact St.
  - inversion H; subst. exact I.
  - inversion H; subst. unfold fresh. cbn [fst]. right. exact St.
Qed.

(** The data, from the function's start. *)
Lemma data_part_start cmf flg given room before stop w' taken room' :
  data_part slow data_s shaped_start given room before
  = Some (stop, w', taken, room') ->
  exists t, taken = before + t /\
    fresh w' ([cmf; flg] ++ firstn t given) /\
    (forall b more, given = b :: more -> S.reserved_block b ->
       stop = ZRefused /\ t = 1 /\ data_s (snd w') = []).
Proof.
  unfold data_part.
  destruct (slow shaped_start given room) as [[[[s c'] tk] rm]|] eqn:E;
    [|discriminate].
  destruct (start_call _ _ _ _ _ _ E)
    as [(-> & -> & -> & ->)
       | [(b & more & -> & R & -> & -> & ->)
         | (b & more & -> & NR & L)]].
  - intro H. inversion H; subst. exists 0. split; [lia|]. split.
    + unfold fresh. cbn [fst snd]. left. exists cmf, flg.
      split; reflexivity.
    + intros b more X. discriminate X.
  - intro H. inversion H; subst. exists 1. split; [reflexivity|].
    split; [exact I|]. intros b' more' _ _. repeat split; reflexivity.
  - assert (St : forall t, 1 <= t ->
                   started ([cmf; flg] ++ firstn t (b :: more))).
    { intros t Lt. destruct t as [|t]; [lia|]. cbn [firstn app].
      exists cmf, flg, b, (firstn t more). split; [reflexivity | exact NR]. }
    assert (No : forall b' more', b :: more = b' :: more' ->
                   S.reserved_block b' -> False).
    { intros b' more' X R'. inversion X; subst. contradiction. }
    destruct s; intro H.
    + destruct (check_part_to _ _ _ _ _ _ _ _ _ H) as [[n En] Q].
      exists (tk + n). split; [lia|]. split.
      * apply Q. apply St. lia.
      * intros b' more' X R'. exfalso. exact (No _ _ X R').
    + inversion H; subst. exists tk. split; [reflexivity|]. split.
      * unfold fresh. cbn [fst]. right. apply St. exact L.
      * intros b' more' X R'. exfalso. exact (No _ _ X R').
    + inversion H; subst. exists tk. split; [reflexivity|]. split.
      * exact I.
      * intros b' more' X R'. exfalso. exact (No _ _ X R').
    + inversion H; subst. exists tk. split; [reflexivity|]. split.
      * unfold fresh. cbn [fst]. right. apply St. exact L.
      * intros b' more' X R'. exfalso. exact (No _ _ X R').
Qed.

Lemma head_part_fresh got given room stop w' taken room' :
  length got < 2 ->
  head_part slow data_s shaped_start got given room
  = Some (stop, w', taken, room') ->
  fresh w' (got ++ firstn taken given).
Proof.
  intros G. unfold head_part, fill.
  set (now := firstn (2 - length got) given).
  assert (N : firstn (length now) given = now) by apply firstn_its_length.
  assert (Ln : length (got ++ now) <= 2)
    by (unfold now; rewrite length_app, length_firstn; lia).
  destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E.
  - intro H. inversion H. subst. rewrite N, E.
    split; [reflexivity | split; [cbn; lia | reflexivity]].
  - intro H. inversion H. subst. rewrite N, E.
    split; [reflexivity | split; [cbn; lia | reflexivity]].
  - destruct (header_ok cmf flg).
    + destruct (fdict_set flg) eqn:Hd; intro H.
      * destruct (id_part_to _ _ _ _ _ _ _ _ _ H) as [[t Et] P].
        apply P. subst taken. rewrite firstn_plus, N, app_assoc, E.
        exists cmf, flg, (firstn t (skipn (length now) given)).
        split; [reflexivity | exact Hd].
      * destruct (data_part_start cmf flg _ _ _ _ _ _ _ H) as [t [Et [P _]]].
        subst taken. rewrite firstn_plus, N, app_assoc, E. exact P.
    + intro H. inversion H. exact I.
  - cbn [length] in Ln. lia.
Qed.

Theorem call_keeps_fresh w T given room stop w' taken room' :
  fresh w T ->
  wrapped_call slow data_s w given room = Some (stop, w', taken, room') ->
  fresh w' (T ++ firstn taken given).
Proof.
  destruct w as [p c]. intros P H. unfold fresh in P. cbn [fst snd] in P.
  destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
  - destruct P as [-> [G ->]].
    exact (head_part_fresh _ _ _ _ _ _ _ G H).
  - destruct P as (cmf & flg & rest & -> & Hd).
    apply (proj2 (id_part_to _ _ _ _ _ _ _ _ _ H)).
    exists cmf, flg, (rest ++ firstn taken given).
    split; [reflexivity | exact Hd].
  - inversion H. exact I.
  - destruct P as [(cmf & flg & -> & ->) | St].
    + destruct (data_part_start cmf flg _ _ _ _ _ _ _ H) as [t [Et [Q _]]].
      cbn [Nat.add] in Et. subst t. exact Q.
    + exact (data_part_started _ _ _ _ _ _ _ _ _ (started_more _ _ St) H).
  - exact (proj2 (check_part_to _ _ _ _ _ _ _ _ _ H) _ (started_more _ _ P)).
  - inversion H. exact I.
  - inversion H. exact I.
Qed.

Lemma calls_keep_fresh w T w' T' :
  calls_take slow data_s w T w' T' -> fresh w T -> fresh w' T'.
Proof.
  induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
    intro P; [exact P|].
  exact (IH (call_keeps_fresh _ _ _ _ _ _ _ _ P H)).
Qed.

(** **The call that has the byte in hand refuses, having taken up to
    it and written nothing.** *)
Lemma wrapped_refuses w T given room stop w' taken room' cmf flg b more :
  fresh w T -> ZCall.settled (fst w) = None ->
  T ++ given = cmf :: flg :: b :: more ->
  header_ok cmf flg = true -> fdict_set flg = false -> S.reserved_block b ->
  wrapped_call slow data_s w given room = Some (stop, w', taken, room') ->
  stop = ZRefused /\ length T + taken = 3 /\
  data_s (snd w) = [] /\ data_s (snd w') = [].
Proof.
  destruct w as [p c]. intros P Un E Ho Hd R H.
  unfold fresh in P. cbn [fst snd] in P, Un |- *.
  destruct p; try discriminate Un;
    unfold wrapped_call in H; cbv beta iota zeta in H.
  - destruct P as [-> [G ->]].
    destruct got as [|x [|y l]]; [| |cbn [length] in G; lia].
    + cbn [app] in E. subst given.
      unfold head_part, fill in H.
      cbn [length Nat.sub firstn app skipn] in H. rewrite Ho, Hd in H.
      destruct (data_part_start cmf flg _ _ _ _ _ _ _ H) as [t [Et [_ Q]]].
      destruct (Q b more eq_refl R) as [-> [-> Dw]]. subst taken.
      repeat split; try reflexivity. exact Dw.
    + cbn [app] in E. inversion E; subst.
      unfold head_part, fill in H.
      cbn [length Nat.sub firstn app skipn] in H. rewrite Ho, Hd in H.
      destruct (data_part_start cmf flg _ _ _ _ _ _ _ H) as [t [Et [_ Q]]].
      destruct (Q b more eq_refl R) as [-> [-> Dw]]. subst taken.
      repeat split; try reflexivity. exact Dw.
  - destruct P as (cmf' & flg' & rest & -> & Hd').
    cbn [app] in E. inversion E; subst. rewrite Hd in Hd'. discriminate Hd'.
  - destruct P as [(cmf' & flg' & -> & ->)
                  | (cmf' & flg' & b' & rest & -> & NR)].
    + cbn [app] in E. inversion E; subst.
      destruct (data_part_start cmf flg _ _ _ _ _ _ _ H) as [t [Et [_ Q]]].
      destruct (Q b more eq_refl R) as [-> [-> Dw]]. subst taken.
      repeat split; try reflexivity. exact Dw.
    + cbn [app] in E. inversion E; subst. contradiction.
  - destruct P as (cmf' & flg' & b' & rest & -> & NR).
    cbn [app] in E. inversion E; subst. contradiction.
Qed.

(** **Every call of a zlib stream keeps obligation 27.** *)
Theorem zlib_call_refuses_reserved h s c a s' cmf flg b more :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' h -> ~ S.final (S.ret (snd e'))) ->
  zlib_header cmf flg false ->
  S.all_used h ++ S.given c = cmf :: flg :: b :: more -> S.reserved_block b ->
  S.ret a = S.Z_DATA_ERROR /\
  length (S.all_used (h ++ [(c, a)])) = 3 /\
  S.all_written (h ++ [(c, a)]) = [] /\ S.asked a = false.
Proof.
  intros Rn H Nf Hh E R.
  destruct (ran_unsettled _ _ Rn) as [w [T Un]]. specialize (Un Nf).
  pose proof (calls_keep_fresh _ _ _ _ (t_calls _ _ _ T) fresh_start) as F.
  assert (Hk : header_ok cmf flg = true /\ fdict_set flg = false).
  { destruct Hh as [Bc [Bf Hx]] eqn:Eh.
    exact (proj1 (header_ok_iff cmf flg false Bc Bf) Hh). }
  destruct (apart _ _ _ _ _ _ T H)
    as [[Wm _]
       |[_ [stop [w' [taken [room' [mw
          [Ec [Em [T' [Eu [Ew [Ea [_ [_ Cases]]]]]]]]]]]]]]].
  { exfalso. destruct (t_refused _ _ _ T Wm) as [e [Ie Re]].
    apply (Nf e Ie). unfold S.final. rewrite Re. auto. }
  destruct (wrapped_refuses _ _ _ _ _ _ _ _ _ _ _ _ F Un E
              (proj1 Hk) (proj2 Hk) R Ec) as [-> [Lt [D0 D1]]].
  rewrite D0, D1 in Em. cbn [app] in Em. subst mw.
  assert (As : S.asked a = false) by (rewrite Ea; apply asks_refused).
  split; [|split; [|split; [|exact As]]].
  - destruct Cases as [[At _] | [_ [Rt _]]];
      [rewrite As in At; discriminate | rewrite Rt; reflexivity].
  - rewrite all_used_snoc. unfold S.taken. cbn [fst snd].
    rewrite Eu, length_app, length_firstn.
    apply (f_equal (@length Z)) in E. rewrite length_app in E.
    cbn [length] in E. lia.
  - rewrite all_written_snoc, (t_written _ _ _ T), D0. cbn [snd].
    rewrite Ew. reflexivity.
Qed.

(** ** Every run *)
Theorem run_refuses_reserved k cs es :
  run (start k) cs = Some es -> S.refuses_reserved k es.
Proof.
  intros Rn h c a rest E By Nf P b more Bd Eu R.
  destruct (run_is_ran _ _ _ Rn h (c, a) rest E) as [s1 [s2 [Ra W]]].
  cbn [fst snd] in W. destruct k.
  - destruct Bd as (cmf & flg & Hh & ->). cbn [app] in Eu. cbn [length].
    exact (zlib_call_refuses_reserved _ _ _ _ _ _ _ _ _ Ra W Nf Hh Eu R).
  - cbn [S.before_deflate] in Bd. subst P. cbn [app] in Eu. cbn [length].
    exact (raw_call_refuses_reserved _ _ _ _ _ _ _ Ra W By Nf Eu R).
Qed.
