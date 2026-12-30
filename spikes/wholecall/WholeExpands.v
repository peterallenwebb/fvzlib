(** * No more than 1,032 bytes written for each byte used

    Obligation 11 of the design, which the draft obligations keep apart
    as [expands_within].  Here it is established of the function.  Of
    zlib's C it is not.

    Why 1,032.  Every item the function reads uses at least one bit and
    adds at most one byte to the data, but for a length and distance
    pair.  A pair uses at least two bits, one for each of its two
    codes, and adds at most 258 bytes.  So the data grows by at most
    129 bytes for each bit read, which is 1,032 for each byte.

    What is kept from call to call is stated with the bits held: the
    data so far, and 129 for each bit taken and not yet read, are
    within 1,032 for each byte taken.  A call keeps that, whatever it
    is given, whatever the room, and after a refusal and after a copy
    from too far back as well. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook WholeFacts WholeHeader WholeEnd.
Import ListNotations.

(** No row of a table of lengths gives more than 258. *)
Definition rows_within (rows : list (nat * nat * Z * Z)) : Prop :=
  Forall (fun row => (snd row <= 258)%Z) rows.

Lemma zlib_rows_within : rows_within (length_rows zlib_checks).
Proof. repeat constructor; cbn; lia. Qed.

Lemma read_table_within rows s bits len rest :
  rows_within rows -> read_table rows s bits = Ok (len, rest) ->
  (len <= 258)%Z.
Proof.
  intros W H. unfold read_table in H.
  destruct (find (fun row => row_code row =? s) rows)
    as [[[[code width] first] last]|] eqn:F; [|discriminate].
  apply find_some in F. destruct F as [In _].
  bind_in H x Hx. destruct x as [extra bits1]. cbv beta iota zeta in H.
  destruct (first + Z.of_nat extra <=? last)%Z eqn:L; [|discriminate].
  inversion H; subst. apply Z.leb_le in L.
  pose proof (proj1 (Forall_forall _ _) W _ In) as B. cbn in B. lia.
Qed.

Section Expands.
  Variable how : checks.
  Variable r : reading.
  Hypothesis Hfollows : follows how r.
  Hypothesis Hun : unambiguous r.
  Hypothesis Hrows : rows_within (length_rows how).

  (** One item: the data it adds is within 129 for each bit it uses. *)
  Lemma item_expands s bits s' rest :
    good s -> item how s bits = Ok (s', rest) ->
    length (snd s') + 129 * length rest <= length (snd s) + 129 * length bits.
  Proof.
    destruct s as [p out]. intros G H.
    pose proof (item_shorter how r Hfollows _ _ _ _ G H) as Sh.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
    - destruct bits as [|last bits1]; [discriminate|].
      bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
      destruct btype as [|[|[|btype]]]; inversion H; subst; cbn [snd] in *;
        lia.
    - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
      cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
      cbv beta iota in H.
      destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst.
      cbn [snd] in *. lia.
    - destruct todo as [|todo']; [discriminate|].
      bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
      inversion H; subst. cbn [snd] in *. rewrite length_app. cbn [length].
      lia.
    - bind_in H x Hx. destruct x as [[litlen dist] middle].
      cbv beta iota in H. inversion H; subst; clear H. cbn [snd] in *. lia.
    - change (a_table litlen /\ a_table dist) in G.
      destruct G as [[ll [Hl ->]] [dl [Hd' ->]]].
      bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
      apply read_symbol_shorter in Hx.
      destruct (s <? 256);
        [inversion H; subst; cbn [snd] in *; rewrite length_app;
         cbn [length]; lia|].
      destruct (s =? 256); [inversion H; subst; cbn [snd] in *; lia|].
      bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
      bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
      bind_in H x Hdistance. destruct x as [distance bits4].
      cbv beta iota in H.
      pose proof (read_table_within _ _ _ _ _ Hrows Hlen) as L258.
      apply read_table_shorter in Hlen. apply read_symbol_shorter in Hd.
      apply read_table_shorter in Hdistance.
      destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
      inversion H; subst. cbn [snd] in *. rewrite copy_length. lia.
    - discriminate.
  Qed.

  (** So with any run of items. *)
  Lemma reads_expands s bits s' rest :
    good s -> Resume.reads ended (item how) s bits s' rest ->
    length (snd s') + 129 * length rest <= length (snd s) + 129 * length bits.
  Proof.
    intros G H. induction H as [|s bits sa ba s1 bits1 E I R IH]; [lia|].
    pose proof (item_expands _ _ _ _ G I).
    pose proof (IH (item_good how r Hfollows Hun _ _ _ _ G I)). lia.
  Qed.

  Variable rl : rules.

  (** The function with room, from any state: read on, with a copy from
      too far back passed over, or after one. *)
  Lemma go_room_expands : forall fuel p out pend far bits room
      stop' p' out' pend' far' bits' room',
    good (p, []) ->
    go_room how rl fuel p out pend far bits room
    = Some (stop', (p', out', pend', far'), bits', room') ->
    length (out' ++ pend') + 129 * length bits'
    <= length (out ++ pend) + 129 * length bits.
  Proof.
    induction fuel as [|f IH];
      intros p out pend far bits room stop' p' out' pend' far' bits' room'
        G H;
      cbn [go_room] in H; cbv zeta in H;
      remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
      pose proof (firstn_skipn k pend) as FS;
      (destruct (skipn k pend) as [|x pend1] eqn:Sk;
       [rewrite app_nil_r in FS; rewrite FS in H
       |inversion H; subst; clear H; rewrite <- app_assoc, FS; lia]);
      (destruct far; [inversion H; subst; rewrite app_nil_r; lia|]);
      (destruct (ended (p, out ++ pend));
       [inversion H; subst; rewrite app_nil_r; lia|]);
      (destruct ((negb (reads_on rl) || (stored_waits rl && is_data p))
                 && (room - k =? 0));
       [inversion H; subst; rewrite app_nil_r; lia|]);
      (destruct (item_z how (p, out ++ pend) bits)
         as [[[p1 out1] bits1]| |] eqn:It;
       [| inversion H; subst; rewrite app_nil_r; lia
        | destruct (far_waits rl && (room - k =? 0));
          [destruct (far_back how (p, out ++ pend) bits)
             as [bits''|] eqn:Fb;
           [destruct (far_back_end how p (out ++ pend) _ _ G Fb) as [used Eu]|]|];
          inversion H; subst; rewrite app_nil_r, ?length_app; lia]).
    - discriminate.
    - apply item_z_ok in It.
      pose proof (item_expands (p, out ++ pend) _ _ _ G It) as X.
      cbn [snd] in X.
      destruct (item_extends _ _ _ _ _ _ _ It) as [more Em].
      assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) out1 = out1).
      { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
        reflexivity. }
      pose proof (IH _ _ _ _ _ _ _ _ _ _ _ _ _
                    (item_good how r Hfollows Hun (p, out ++ pend) _ _ _ G It)
                    H) as Y.
      rewrite Eo in Y. lia.
  Qed.

  (** What is kept from call to call, of a state and the number of bytes
      taken.  [initial] is the length of the data that was there before
      any byte was taken: none for a stream with no dictionary, and the
      dictionary's for one with.  It was carried apart from 2026-12-29,
      on a review's finding, so that the bound after a dictionary needs
      no making up to a multiple of 1,032. *)
  Definition within_from (initial : nat) (c : shaped (K := kept_state))
      (n : nat) : Prop :=
    let '(k, held, failed) := c in
    (failed = false -> fine_kept k) /\
    length (all_data k) + 129 * length held <= initial + 1032 * n.

  Definition within : shaped (K := kept_state) -> nat -> Prop := within_from 0.

  Lemma within_start : within shaped_start 0.
  Proof. split; [intros _; exact fine_start | cbn; lia]. Qed.

  Lemma within_more c n m : within c n -> n <= m -> within c m.
  Proof. destruct c as [[k held] failed]. intros [F B] L. split; [exact F|lia]. Qed.

  Variable exact : bool.

  (** One call keeps it. *)
  Lemma call_expands_from initial c given room stop c' taken room' n :
    call_slow how rl exact c given room = Some (stop, c', taken, room') ->
    within_from initial c n ->
    within_from initial c' (n + Nat.min taken (length given)).
  Proof.
    destruct c as [[k held] failed]. unfold call_slow, shaped_call.
    intros H [F B].
    destruct failed; [injection H as _ <- <- _; split; [discriminate|lia]|].
    specialize (F eq_refl).
    destruct (room_call how rl k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    destruct k as [[[p out] pend] far]. destruct k0 as [[[p0 out0] pend0] far0].
    unfold room_call in Un.
    pose proof (go_room_expands _ _ _ _ _ _ _ _ _ _ _ _ _ _ F Un) as X.
    destruct (go_room_end how r Hfollows Hun rl _ _ _ _ _ _ _ _ _ _ _ F Un)
      as [F0 _].
    rewrite (length_app held), bits_of_bytes_length in X.
    cbv zeta in H.
    unfold all_data, written, pending in *. cbn [fst snd] in *.
    assert (U : 8 * Nat.min (length given) (length rest / 8) <= length rest).
    { pose proof (Nat.Div0.mul_div_le (length rest) 8). lia. }
    set (untaken := Nat.min (length given) (length rest / 8)) in *.
    destruct stop0; injection H as _ <- <- _;
      (split; [intro; try exact F0; discriminate|]);
      unfold all_data, written, pending; cbn [fst snd];
      rewrite ?length_firstn; try change (@length bool []) with 0; lia.
  Qed.

  Lemma call_expands c given room stop c' taken room' n :
    call_slow how rl exact c given room = Some (stop, c', taken, room') ->
    within c n -> within c' (n + Nat.min taken (length given)).
  Proof. exact (call_expands_from 0 c given room stop c' taken room' n). Qed.

  Local Abbreviation Ws := (wrapped (C := shaped (K := kept_state))).

  (** One call of the zlib stream's function keeps it. *)
  Lemma wrapped_expands (w : Ws) given room stop (w' : Ws) taken room' n :
    wrapped_call (call_slow how rl exact) data_s w given room
    = Some (stop, w', taken, room') ->
    within (snd w) n -> within (snd w') (n + Nat.min taken (length given)).
  Proof.
    destruct w as [p c]. cbn [snd]. intros H B.
    assert (Chk : forall c0 got G rm before st (w1 : Ws) t rm',
              check_part data_s c0 got G rm before = Some (st, w1, t, rm') ->
              snd w1 = c0 /\ before <= t).
    { intros c0 got G rm before st w1 t rm'. rewrite check_part_eq.
      destruct (length (got ++ firstn (4 - length got) G) <? 4);
        [|destruct (msb_first (got ++ firstn (4 - length got) G)
                    =? update 1 (data_s c0))%Z];
        intro X; injection X as _ <- <- _; (split; [reflexivity|lia]). }
    assert (Dat : forall c0 G rm before st (w1 : Ws) t rm' m,
              within c0 m ->
              data_part (call_slow how rl exact) data_s c0 G rm before
              = Some (st, w1, t, rm') ->
              within (snd w1) (m + Nat.min (t - before) (length G))).
    { intros c0 G rm before st w1 t rm' m B0. unfold data_part.
      destruct (call_slow how rl exact c0 G rm) as [[[[s c1] tk] rm1]|] eqn:E;
        [|discriminate].
      pose proof (call_expands _ _ _ _ _ _ _ _ E B0) as B1.
      destruct s; intro X.
      - destruct (Chk _ _ _ _ _ _ _ _ _ X) as [-> L].
        apply (within_more _ _ _ B1). lia.
      - injection X as _ <- <- _. apply (within_more _ _ _ B1). lia.
      - injection X as _ <- <- _. apply (within_more _ _ _ B1). lia.
      - injection X as _ <- <- _. apply (within_more _ _ _ B1). lia. }
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call] in H.
    - destruct (head_cases how rl exact _ _ _ _ _ _ _ _ H)
        as [[_ [_ [-> _]]]
           |[cmf [flg [_ [[_ [_ [-> _]]]|[[_ [_ Hi]]|[_ [_ Hd]]]]]]]].
      + apply (within_more _ _ _ B). lia.
      + apply (within_more _ _ _ B). lia.
      + destruct (id_cases _ _ _ _ _ _ _ _ _ Hi) as [_ [-> _]].
        apply (within_more _ _ _ B). lia.
      + pose proof (Dat _ _ _ _ _ _ _ _ _ B Hd) as B1.
        apply (within_more _ _ _ B1).
        rewrite length_skipn, length_firstn. lia.
    - destruct (id_cases _ _ _ _ _ _ _ _ _ H) as [_ [-> _]].
      apply (within_more _ _ _ B). lia.
    - injection H as _ <- _ _. apply (within_more _ _ _ B). lia.
    - pose proof (Dat _ _ _ _ _ _ _ _ _ B H) as B1.
      apply (within_more _ _ _ B1). lia.
    - destruct (Chk _ _ _ _ _ _ _ _ _ H) as [-> _].
      apply (within_more _ _ _ B). lia.
    - injection H as _ <- _ _. apply (within_more _ _ _ B). lia.
    - injection H as _ <- _ _. apply (within_more _ _ _ B). lia.
  Qed.

  (** And so do any calls, one after another. *)
  Lemma calls_expand (w : Ws) T (w' : Ws) T' :
    calls_take (call_slow how rl exact) data_s w T w' T' ->
    within (snd w) (length T) -> within (snd w') (length T').
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intro B; [exact B|].
    apply IH. rewrite length_app, length_firstn.
    exact (wrapped_expands _ _ _ _ _ _ _ _ H B).
  Qed.

  (** **What the calls have written is within 1,032 bytes for each byte
      they took.** *)
  Theorem written_within (w : Ws) T :
    calls_take (call_slow how rl exact) data_s (ZHead [], shaped_start) [] w T ->
    length (data_s (snd w)) <= 1032 * length T.
  Proof.
    intro C. pose proof (calls_expand _ _ _ _ C within_start) as B.
    destruct w as [p [[k held] failed]]. destruct B as [_ B].
    cbn [snd] in *. unfold all_data in B. rewrite length_app in B.
    change (data_s (k, held, failed)) with (written k). lia.
  Qed.
End Expands.
