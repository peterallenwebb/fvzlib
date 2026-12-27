(** * A call that stops for want of room has settled the next byte

    Obligation 24 of the draft obligations
    ([spikes/streamobligations/InflateStream.v]), proven of the step 4
    function for every call.  A draft, like the obligation itself: the
    owner has not read either.

    The obligation says that a call which goes on and leaves input
    unread has settled the next byte of the data.  Either one byte is
    next in every stream that begins with the bytes used, or in every
    such stream the next byte of input is the next byte of data.

    **What is proven.**  The function with zlib's three rules, in the
    decided shape, with the zlib stream around it, in the fast form the
    trial runs.  From its start, whatever bytes and room the caller
    gives at each call: a call that stops for want of room has settled
    the next byte, in the obligation's own words ([next_settled]).  A
    call that wants input has taken all it was given, so no other call
    goes on with input left.

    **How.**  With zlib's rules the function stops for want of room in
    three places only ([go_room_full]).

    - Data is read and waits to be written.  The first byte that waits
      is next in every stream: what is read lies on the way to the end
      of any stream that begins with the bytes taken.
    - A copy from too far back was passed over.  Then no stream begins
      with the bytes taken ([CallRefuse.v]), and the rule holds of
      none.
    - The place is in a stored block.  What is left to read there is
      whole bytes, so no bits are held, and the next byte of input is
      the next byte of data.

    **What is not proven.**  Nothing here is about zlib's C.  That the
    function's stop for want of room is zlib's return of [Z_OK] or
    [Z_BUF_ERROR] with input left is on test only.  A function that
    read further than zlib would meet the rule as well: when a call
    stops is for the function and the differential test. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateCodeFacts
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces
  Fast FastRoom Call CallEnd ZCall ZCallOne Needs CallTook CallRefuse.
Require InflateStream CaseFacts.
Import ListNotations.

(** ** Where the function with room stops for want of room

    With zlib's three rules: data is read and waits to be written; or a
    copy from too far back was passed over; or the place is in a stored
    block and no room is left. *)
Lemma go_room_full how : forall fuel p out pend far bits room k' bits' room',
  go_room how as_zlib fuel p out pend far bits room
  = Some (RFull, k', bits', room') ->
  pending k' <> [] \/ passed_far k' = true \/
  (is_data (place_of k') = true /\ room' = 0).
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (destruct (skipn k pend) as [|x pend1] eqn:Sk;
     [|inversion H; subst; left; cbn; discriminate]);
    (destruct far;
     [destruct (room - k =? 0); inversion H; subst; right; left; reflexivity|]);
    (destruct (ended (p, out ++ firstn k pend)) eqn:En; [discriminate|]);
    cbn [reads_on stored_waits far_waits as_zlib negb orb andb] in H;
    (destruct (is_data p) eqn:Dp;
     [destruct (room - k =? 0) eqn:Rz;
      [inversion H; subst; right; right; split;
       [exact Dp | now apply Nat.eqb_eq in Rz]|]|]);
    cbn [andb] in H;
    (destruct (item_z how (p, out ++ firstn k pend) bits)
       as [[[p1 out1] bits1]| |] eqn:It;
     [| discriminate
      | destruct (room - k =? 0);
        [destruct (far_back how (p, out ++ firstn k pend) bits)
           as [bits''|]; [inversion H; subst; right; left; reflexivity
                         | discriminate]
        | discriminate]]).
  all: try discriminate.
  all: exact (IH _ _ _ _ _ _ _ _ _ H).
Qed.

(** ** In a stored block, what is left to read is whole bytes *)

Lemma app_same_length {A : Type} (a b c d : list A) :
  length a = length c -> a ++ b = c ++ d -> a = c /\ b = d.
Proof.
  revert c. induction a as [|x a IH]; destruct c as [|y c]; cbn;
    intros L H; try discriminate; [now split|].
  injection H as -> H. injection L as L.
  destruct (IH _ L H) as [-> ->]. now split.
Qed.

Lemma is_data_after last : is_data (after last) = false.
Proof. now destruct last. Qed.

Lemma mod8_less k n m : n = 8 * k + m -> n mod 8 = 0 -> m mod 8 = 0.
Proof.
  intros -> H. rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add in H.
  exact H.
Qed.

Lemma aligned_length (bits : list bool) :
  length (skipn (length bits mod 8) bits) mod 8 = 0.
Proof.
  rewrite length_skipn. pose proof (Nat.div_mod_eq (length bits) 8).
  replace (length bits - length bits mod 8) with (length bits / 8 * 8) by lia.
  apply Nat.Div0.mod_mul.
Qed.

Lemma number_uses width bits n rest :
  read_number width bits = Ok (n, rest) -> length bits = width + length rest.
Proof.
  intro H. apply read_number_ok in H. destruct H as [_ ->].
  now rewrite length_app, number_bits_length.
Qed.

(** An item that comes to a byte of a stored block leaves whole bytes,
    if it began at whole bytes where it began in such a block. *)
Lemma item_aligned how p out bits p' out' bits' :
  item how (p, out) bits = Ok ((p', out'), bits') ->
  (is_data p = true -> length bits mod 8 = 0) ->
  is_data p' = true -> length bits' mod 8 = 0.
Proof.
  intros H A D.
  destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
  - destruct bits as [|b bits1]; [discriminate|].
    bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
    destruct btype as [|[|[|btype]]]; inversion H; subst; discriminate D.
  - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
    cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
    cbv beta iota in H.
    destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst.
    apply number_uses in Hx, Hy.
    pose proof (aligned_length bits) as Al. rewrite Hx, Hy in Al.
    apply (mod8_less 4 (16 + (16 + length bits'))); [lia | exact Al].
  - destruct todo as [|todo']; [discriminate|].
    bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
    inversion H; subst. apply number_uses in Hx.
    apply (mod8_less 1 (length bits)); [lia | exact (A eq_refl)].
  - bind_in H x Hx. destruct x as [[ll dl] middle].
    cbv beta iota in H. inversion H; subst. discriminate D.
  - bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
    destruct (s <? 256); [inversion H; subst; discriminate D|].
    destruct (s =? 256);
      [inversion H; subst; rewrite is_data_after in D; discriminate D|].
    bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
    bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
    bind_in H x Hdistance. destruct x as [distance bits4].
    cbv beta iota in H.
    destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
    inversion H; subst. discriminate D.
  - discriminate.
Qed.

Lemma reads_aligned how : forall s bits s' rest,
  Resume.reads ended (item how) s bits s' rest ->
  (is_data (fst s) = true -> length bits mod 8 = 0) ->
  is_data (fst s') = true -> length rest mod 8 = 0.
Proof.
  induction 1 as [s bits|s bits [p1 out1] b1 s2 b2 E I R IH]; intros A D.
  - exact (A D).
  - destruct s as [p out]. apply IH; [|exact D]. cbn [fst]. intro D1.
    exact (item_aligned how _ _ _ _ _ _ I A D1).
Qed.

(** ** What a state settles

    [settled how T O]: with the bytes [T] taken and [O] written, the next
    byte of the data is known, in one of two ways.  Of every Deflate
    stream that begins with [T], as the Milestone 2 decoder decodes it,
    with any bytes after it.

    - One byte is next in every such stream.
    - Or in every such stream a byte follows [T], and it is next. *)
Definition settled (how : checks) (T O : list Z) : Prop :=
  (exists b, forall more d u,
     inflate_as how (T ++ more) = Decoded d u ->
     nth_error d (length O) = Some b) \/
  (forall more d u,
     inflate_as how (T ++ more) = Decoded d u ->
     exists b, hd_error more = Some b /\ nth_error d (length O) = Some b).

Section Settles.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.

  Local Abbreviation reads := (Resume.reads ended (item how)).

  Lemma decoded_bytes bytes d u :
    inflate_as how bytes = Decoded d u -> forallb is_byteb bytes = true.
  Proof.
    unfold inflate_as. destruct (forallb is_byteb bytes); [reflexivity|].
    discriminate.
  Qed.

  (** What has been read of the bytes taken lies on the way to the end
      of any stream that begins with them. *)
  Lemma on_the_way T s held more d u :
    reads (Block, []) (bits_of_bytes T) s held ->
    inflate_as how (T ++ more) = Decoded d u ->
    exists rest0, reads s (held ++ bits_of_bytes more) (End, d) rest0.
  Proof.
    intros R D.
    pose proof (whole_agrees how rd Hfollows Hun _ (decoded_bytes _ _ _ D))
      as W.
    rewrite D in W. destruct W as [rest0 [[R0 St] _]]. cbn [stopped] in St.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes more) Logic.I
                  (whole_bytes more) R) as R'.
    rewrite <- bits_of_bytes_app in R'.
    exists rest0. exact (reads_then_done how _ _ _ _ _ _ R' R0 St).
  Qed.

  (** A byte's bits, read as a number of eight bits, are the byte. *)
  Lemma byte_read (b : Z) (rest : list bool) n bits1 :
    is_byteb b = true ->
    read_number 8 (bits_of_byte b ++ rest) = Ok (n, bits1) ->
    Z.of_nat n = b /\ bits1 = rest.
  Proof.
    intros Hb H. apply read_number_ok in H. destruct H as [Hn E].
    apply app_same_length in E;
      [|now rewrite bits_of_byte_length, number_bits_length].
    destruct E as [E1 E2]. split; [|now symmetry].
    apply is_byteb_ok in Hb. unfold is_byte in Hb. unfold bits_of_byte in E1.
    apply (f_equal value_of) in E1.
    rewrite !value_of_number_bits in E1; [| exact Hn | change (2 ^ 8) with 256; lia].
    rewrite <- E1. apply Z2Nat.id. lia.
  Qed.

  (** **A state where data waits, or a copy from too far back was passed
      over, or the place is in a stored block, settles the next byte.** *)
  Theorem state_settles k held T :
    took2 how (k, held, false) T ->
    pending k <> [] \/ passed_far k = true \/ is_data (place_of k) = true ->
    settled how T (written k).
  Proof.
    intros [[_ [F Tk]] Dm] Sh.
    destruct k as [[[p out] pend] far].
    unfold all_data, pending, passed_far, place_of, written in *.
    cbn [fst snd] in *.
    destruct far.
    { left. exists 0%Z. intros more d u D. exfalso.
      exact (Dm eq_refl more d u D). }
    destruct (Tk eq_refl) as [R Tight]. clear Tk Dm.
    destruct pend as [|x pend].
    - (* a stored block *)
      destruct Sh as [Sh|[Sh|Sh]]; [now contradiction Sh | discriminate|].
      destruct p as [|last|last todo|last|last litlen dist|];
        try discriminate Sh.
      rewrite app_nil_r in R.
      assert (Hheld : held = []).
      { pose proof (reads_aligned how _ _ _ _ R) as A. cbn [fst] in A.
        specialize (A (fun _ => whole_bytes T) eq_refl).
        assert (L : length held < 8).
        { destruct Tight as [L|[_ Sht]]; [exact L|].
          unfold pending, place_of, written in Sht. cbn [fst snd] in Sht.
          cbn [item_z item] in Sht.
          destruct todo as [|todo']; [discriminate|].
          unfold read_number in Sht.
          destruct (length held <? 8) eqn:E; [|discriminate].
          now apply Nat.ltb_lt in E. }
        rewrite Nat.mod_small in A by exact L.
        now apply length_zero_iff_nil. }
      subst held. right. intros more d u D.
      destruct (on_the_way _ _ _ _ _ _ R D) as [rest0 R2]. cbn [app] in R2.
      pose proof (decoded_bytes _ _ _ D) as B.
      inversion R2 as [|? ? [p1 out1] b1 ? ? En It R3]; subst.
      destruct todo as [|todo']; [discriminate|].
      cbn [item] in It. bind_in It y Hy. destruct y as [n bits1].
      cbv beta iota in It. inversion It; subst.
      destruct more as [|m0 more']; [discriminate Hy|].
      cbn [bits_of_bytes flat_map] in Hy.
      rewrite forallb_app in B. apply andb_prop in B. destruct B as [_ B].
      cbn [forallb] in B. apply andb_prop in B. destruct B as [Bm _].
      destruct (byte_read _ _ _ _ Bm Hy) as [En' _].
      exists m0. split; [reflexivity|].
      destruct (reads_extends how _ _ _ _ R3) as [tail Et]. cbn [snd] in Et.
      rewrite Et, En', <- app_assoc. cbn [app].
      rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
    - (* data waits *)
      left. exists x. intros more d u D.
      destruct (on_the_way _ _ _ _ _ _ R D) as [rest0 R2].
      destruct (reads_extends how _ _ _ _ R2) as [tail Et]. cbn [snd] in Et.
      rewrite Et, <- !app_assoc. cbn [app].
      rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  Qed.
End Settles.

(** ** The call in the decided shape *)

Lemma room_call_full how k held given room k' rest room' :
  room_call how as_zlib k held given room = Some (RFull, k', rest, room') ->
  pending k' <> [] \/ passed_far k' = true \/
  (is_data (place_of k') = true /\ room' = 0).
Proof.
  destruct k as [[[p out] pend] far]. unfold room_call.
  apply go_room_full.
Qed.

Section Slow.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable exact : bool.

  (** **A call that stops for want of room has settled the next byte,**
      with zlib's rules, whatever bytes it was given and whatever room. *)
  Theorem full_settles c T given room c' taken room' :
    took2 how c T ->
    call_slow how as_zlib exact c given room = Some (RFull, c', taken, room') ->
    settled how (T ++ firstn taken given) (data_s c').
  Proof.
    intros Tk C.
    pose proof (took2_kept how rd Hfollows Hcovers Hun as_zlib exact _ _ _ _ _
                  _ _ _ Tk C ltac:(discriminate)) as Tk'.
    destruct c as [[k held] failed]. destruct c' as [[k' held'] failed'].
    unfold call_slow, shaped_call in C.
    destruct failed; [inversion C|].
    destruct (room_call how as_zlib k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    destruct stop0; inversion C; subst.
    apply room_call_full in Un.
    cbn [data_s].
    apply (state_settles how rd Hfollows Hun _ _ _ Tk').
    destruct Un as [U|[U|[U _]]]; auto.
  Qed.
End Slow.

(** ** With the zlib stream around it *)

(** [zsettled how T O]: the same of a zlib stream that begins with [T],
    as the Milestone 2 decoder decodes it, with any bytes after it. *)
Definition zsettled (how : checks) (T O : list Z) : Prop :=
  (exists b, forall more d u,
     decode_zlib_as how (T ++ more) = Zlib_decoded d u ->
     nth_error d (length O) = Some b) \/
  (forall more d u,
     decode_zlib_as how (T ++ more) = Zlib_decoded d u ->
     exists b, hd_error more = Some b /\ nth_error d (length O) = Some b).

Lemma zlib_decoded_body how cmf flg rest d u :
  decode_zlib_as how (cmf :: flg :: rest) = Zlib_decoded d u ->
  exists u', inflate_as how rest = Decoded d u'.
Proof.
  unfold decode_zlib_as.
  destruct (forallb is_byteb (cmf :: flg :: rest)); [|discriminate].
  destruct (header_ok cmf flg); [|discriminate].
  destruct (fdict_set flg);
    [destruct (length rest <? 4); discriminate|].
  destruct (inflate_as how rest) as [data used| |]; try discriminate.
  destruct (length (skipn used rest) <? 4); [discriminate|].
  destruct (msb_first (firstn 4 (skipn used rest)) =? update 1 data)%Z;
    [|discriminate].
  intro H. inversion H; subst. now exists used.
Qed.

Lemma settled_past_header how cmf flg Tb O :
  settled how Tb O -> zsettled how (cmf :: flg :: Tb) O.
Proof.
  intros [[b S]|S]; [left; exists b|right]; intros more d u D;
    cbn [app] in D; apply zlib_decoded_body in D; destruct D as [u' D];
    exact (S more d u' D).
Qed.

Section WrappedSettles.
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
  Hypothesis full_settles : forall c T given room c' taken room',
    took c T -> call c given room = Some (RFull, c', taken, room') ->
    settled how (T ++ firstn taken given) (data_of c').

  Lemma check_part_not_full c got given room before w' taken room' :
    check_part data_of c got given room before
    <> Some (ZFull, w', taken, room').
  Proof.
    unfold check_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4); [discriminate|].
    destruct (msb_first got' =? update 1 (data_of c))%Z; discriminate.
  Qed.

  Lemma data_part_full c Tb given room before w' taken room' :
    took c Tb ->
    data_part call data_of c given room before
    = Some (ZFull, w', taken, room') ->
    exists t, taken = before + t /\
      settled how (Tb ++ firstn t given) (data_of (snd w')).
  Proof.
    intros Tk. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    destruct s; intro H.
    - exfalso. exact (check_part_not_full _ _ _ _ _ _ _ _ H).
    - discriminate H.
    - discriminate H.
    - inversion H; subst. exists tk. split; [reflexivity|].
      exact (full_settles _ _ _ _ _ _ _ Tk E).
  Qed.

  (** **A call of the function with the zlib stream around it that
      stops for want of room has settled the next byte.**  [T] is the
      bytes taken before the call. *)
  Theorem wrapped_full_settles w T given room w' taken room' :
    at_place data_of how took w T ->
    wrapped_call call data_of w given room = Some (ZFull, w', taken, room') ->
    zsettled how (T ++ firstn taken given) (data_of (snd w')).
  Proof.
    destruct w as [p c]. intros P H. unfold at_place in P. cbn [fst snd] in P.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - (* in the header *)
      destruct P as [-> [G Tk]]. cbn [snd] in Tk.
      unfold head_part, fill in H.
      set (now := firstn (2 - length got) given) in *.
      assert (N : firstn (length now) given = now)
        by apply firstn_its_length.
      destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E; try discriminate H.
      destruct (header_ok cmf flg); [|discriminate H].
      destruct (fdict_set flg).
      + unfold id_part in H.
        destruct (fill 4 [] (skipn (length now) given)) as [got' n].
        destruct (length got' <? 4); discriminate H.
      + destruct (data_part_full _ [] _ _ _ _ _ _ Tk H) as [t [Et S]].
        subst taken. rewrite firstn_plus, N, app_assoc, E.
        cbn [app] in S. exact (settled_past_header how cmf flg _ _ S).
    - unfold id_part in H. destruct (fill 4 got given) as [got' n].
      destruct (length got' <? 4); discriminate H.
    - discriminate H.
    - destruct P as [cmf [flg [Tb [-> [Hh [Hd Tk]]]]]]. cbn [snd] in Tk.
      destruct (data_part_full _ Tb _ _ _ _ _ _ Tk H) as [t [Et S]].
      cbn [Nat.add] in Et. subst t.
      cbn [app]. exact (settled_past_header how cmf flg _ _ S).
    - exfalso. exact (check_part_not_full _ _ _ _ _ _ _ _ H).
    - discriminate H.
    - discriminate H.
  Qed.

  (** After any calls from the start. *)
  Theorem calls_then_full_settles c0 w T given room w' taken room' :
    took c0 [] ->
    calls_take call data_of (ZHead [], c0) [] w T ->
    wrapped_call call data_of w given room = Some (ZFull, w', taken, room') ->
    zsettled how (T ++ firstn taken given) (data_of (snd w')).
  Proof.
    intros Tk Calls H.
    assert (P : at_place data_of how took (ZHead [], c0) [])
      by (unfold at_place; cbn; repeat split; [lia | exact Tk]).
    pose proof (calls_keep_place call data_of how took took_kept took_end
                  _ _ _ _ Calls P) as P'.
    exact (wrapped_full_settles _ _ _ _ _ _ _ P' H).
  Qed.
End WrappedSettles.

(** ** The function that the trial runs, in the obligation's own words *)

Section SlowWrapped.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable exact : bool.

  Theorem slow_full_settles w T given room w' taken room' :
    calls_take (call_slow how as_zlib exact) data_s (ZHead [], shaped_start) []
      w T ->
    wrapped_call (call_slow how as_zlib exact) data_s w given room
    = Some (ZFull, w', taken, room') ->
    zsettled how (T ++ firstn taken given) (data_s (snd w')).
  Proof.
    exact (calls_then_full_settles (call_slow how as_zlib exact) data_s how
             (took2 how)
             (took2_kept how rd Hfollows Hcovers Hun as_zlib exact)
             (took2_end how rd Hfollows Hcovers Hun as_zlib exact)
             (full_settles how rd Hfollows Hcovers Hun exact)
             shaped_start w T given room w' taken room' (took2_start how)).
  Qed.
End SlowWrapped.

(** What the Milestone 2 decoder settles, the specification's relation
    settles: [next_settled] of the draft obligations, for a zlib stream. *)
Lemma zsettled_is_next_settled T O :
  zsettled zlib_checks T O -> InflateStream.next_settled InflateStream.Zlib_wrapped T O.
Proof.
  assert (D : forall more data, InflateStream.whole InflateStream.Zlib_wrapped (T ++ more) data ->
            decode_zlib_as zlib_checks (T ++ more)
            = Zlib_decoded data (length (T ++ more))).
  { intros more data W. cbn [InflateStream.whole] in W.
    pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 (T ++ more) data
                  [] zlib_checks_cover zlib_unambiguous W ltac:(constructor))
      as X.
    now rewrite app_nil_r in X. }
  intros [[b S]|S]; [left; exists b|right]; intros more data W;
    exact (S more data _ (D more data W)).
Qed.

(** **Obligation 24, of the function.**  From its start, whatever bytes
    and room the caller gives at each call: when a call stops for want
    of room, the next byte of the data is settled, as the draft
    obligations say it.  [T] is the bytes taken before the call, and the
    data is what the function has written by the end of it. *)
Theorem full_call_settles_next exact w T given room w' taken room' :
  calls_take (call_fast zlib_checks as_zlib exact) data_f wrapped_start_f []
    w T ->
  zlib_wrapped_call_f exact w given room = Some (ZFull, w', taken, room') ->
  InflateStream.next_settled InflateStream.Zlib_wrapped (T ++ firstn taken given) (data_f (snd w')).
Proof.
  intros Calls H. unfold wrapped_start_f in Calls.
  destruct (calls_take_same (call_slow zlib_checks as_zlib exact)
              (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
              (call_fast_same zlib_checks as_zlib exact) data_f_same
              _ _ _ _ Calls (ZHead []) shaped_start eq_refl)
    as [c1 [Ew Calls1]].
  unfold zlib_wrapped_call_f in H. rewrite Ew in H.
  rewrite (same_wrapped (call_slow zlib_checks as_zlib exact)
             (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib exact) data_f_same) in H.
  destruct (wrapped_call (call_slow zlib_checks as_zlib exact) data_s
              (fst w, c1) given room) as [[[[s1 [p1 c2]] t1] rm1]|] eqn:E;
    [|discriminate H].
  cbn [option_map answer_same] in H. inversion H; subst.
  cbn [snd]. rewrite data_f_same.
  apply zsettled_is_next_settled.
  exact (slow_full_settles zlib_checks zlib_1_4 zlib_checks_follow
           zlib_checks_cover zlib_unambiguous exact _ _ _ _ _ _ _ Calls1 E).
Qed.

(** A call that goes on is one that stops for want of room or one that
    wants input, and one that wants input has taken all it was given
    ([zlib_wrapped_wants_takes_all] of [ZCall.v]).  So: **a call that
    goes on and leaves input has settled the next byte.** *)
Corollary going_on_with_input_left_settles_next exact w T given room stop w'
    taken room' :
  calls_take (call_fast zlib_checks as_zlib exact) data_f wrapped_start_f []
    w T ->
  well_placed (fst w) ->
  zlib_wrapped_call_f exact w given room = Some (stop, w', taken, room') ->
  stop = ZFull \/ stop = ZWants ->
  taken < length given ->
  InflateStream.next_settled InflateStream.Zlib_wrapped (T ++ firstn taken given) (data_f (snd w')).
Proof.
  intros Calls Wp H [->| ->] L.
  - exact (full_call_settles_next exact _ _ _ _ _ _ _ Calls H).
  - destruct w as [p c]. cbn [fst] in Wp.
    pose proof (zlib_wrapped_wants_takes_all exact p c given room w' taken
                  room' Wp H). lia.
Qed.

(** ** The Deflate data alone

    The same of the function without the zlib stream around it, for a
    raw Deflate stream.  [took2] holds at the start ([took2_start]) and
    is kept by every call that does not refuse ([took2_kept]). *)
Lemma settled_is_next_settled T O :
  settled zlib_checks T O -> InflateStream.next_settled InflateStream.Raw T O.
Proof.
  assert (D : forall more data,
            InflateStream.whole InflateStream.Raw (T ++ more) data ->
            exists u, inflate_as zlib_checks (T ++ more) = Decoded data u).
  { intros more data W.
    apply (CaseFacts.whole_is_decoded InflateStream.Raw) in W.
    cbn [CaseFacts.decode] in W.
    destruct (zlib_inflate (T ++ more)) as [d n| |] eqn:E; try discriminate W.
    injection W as -> _. now exists n. }
  intros [[b S]|S]; [left; exists b|right]; intros more data W;
    destruct (D more data W) as [u E]; exact (S more data u E).
Qed.

Theorem raw_full_call_settles_next exact c T given room c' taken room' :
  took2 zlib_checks c T ->
  call_fast zlib_checks as_zlib exact (shaped_fast c) given room
  = Some (RFull, c', taken, room') ->
  InflateStream.next_settled InflateStream.Raw (T ++ firstn taken given)
    (data_f c').
Proof.
  intros Tk H. rewrite call_fast_same in H.
  destruct (call_slow zlib_checks as_zlib exact c given room)
    as [[[[s1 c1] t1] rm1]|] eqn:E; [|discriminate H].
  cbn [option_map answer_shaped_fast] in H. inversion H; subst.
  rewrite data_f_same. apply settled_is_next_settled.
  exact (full_settles zlib_checks zlib_1_4 zlib_checks_follow
           zlib_checks_cover zlib_unambiguous exact _ _ _ _ _ _ _ Tk E).
Qed.

(** ** That there are such calls

    Run by Rocq's kernel, each from the start in one call: how it
    stopped, the bytes it took, and the data it wrote.  The stream of
    [aa] with no room: four of its ten bytes are taken, and the first
    letter is read and waits.  A stored block of four bytes, with no
    room and with room for two: the call stops in the block, and the
    next byte of the input is the next byte of the data. *)
Definition seen (given : list Z) (room : nat)
  : option (zstop * nat * list Z) :=
  option_map (fun '(s, w, t, _) => (s, t, data_f (snd w)))
    (zlib_wrapped_call_f true wrapped_start_f given room).

Definition of_aa : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z.
Definition of_stored : list Z :=
  [120; 156; 1; 4; 0; 251; 255; 119; 120; 121; 122; 4; 180; 1; 227]%Z.

Example aa_no_room_stops : seen of_aa 0 = Some (ZFull, 4, []).
Proof. vm_compute. reflexivity. Qed.

Example stored_no_room_stops : seen of_stored 0 = Some (ZFull, 7, []).
Proof. vm_compute. reflexivity. Qed.

Example stored_room_for_two_stops :
  seen of_stored 2 = Some (ZFull, 9, [119; 120]%Z).
Proof. vm_compute. reflexivity. Qed.

(** So the theorem says of them, for one: after the first nine bytes of
    the stored stream, with two bytes written, the next byte is
    settled. *)
Example stored_room_for_two_settled :
  InflateStream.next_settled InflateStream.Zlib_wrapped
    (firstn 9 of_stored) [119; 120]%Z.
Proof.
  destruct (zlib_wrapped_call_f true wrapped_start_f of_stored 2)
    as [[[[s w'] t] rm]|] eqn:E; [|vm_compute in E; discriminate E].
  assert (X : (s, t, data_f (snd w')) = (ZFull, 9, [119; 120]%Z)).
  { pose proof stored_room_for_two_stops as S. unfold seen in S.
    rewrite E in S. cbn [option_map] in S. now injection S as -> -> ->. }
  injection X as -> -> Ed. rewrite <- Ed.
  exact (full_call_settles_next true wrapped_start_f [] of_stored 2 w' 9 rm
           (take_none _ _ _ _) E).
Qed.
