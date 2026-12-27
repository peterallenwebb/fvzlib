(** * What is written is bytes

    For the clause of obligation 1 that says so.  The function writes
    three kinds of byte: a literal, which is a symbol under 256; a byte
    of a stored block, which is a number of eight bits; and a copy of a
    byte written before.  So the data a state stands for is bytes, and
    stays so from call to call, whatever the calls are given. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream
  ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne WholeFacts WholeHeader WholeEnd.
Import ListNotations.

Lemma copy_bytes : forall count out distance,
  all_bytes out -> all_bytes (copy out distance count).
Proof.
  induction count as [|c IH]; intros out distance B; cbn [copy]; [exact B|].
  apply IH. apply Forall_app. split; [exact B|].
  constructor; [|constructor].
  destruct (nth_in_or_default (length out - distance) out 0%Z) as [In| ->].
  - exact (proj1 (Forall_forall _ _) B _ In).
  - unfold is_byte. lia.
Qed.

Lemma nat_byte n : n < 256 -> is_byte (Z.of_nat n).
Proof. unfold is_byte. lia. Qed.

(** One item keeps the data bytes. *)
Lemma item_bytes how p out bits p' out' bits' :
  item how (p, out) bits = Ok ((p', out'), bits') ->
  all_bytes out -> all_bytes out'.
Proof.
  intros H B.
  destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
  - destruct bits as [|b bits1]; [discriminate|].
    bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
    destruct btype as [|[|[|btype]]]; inversion H; subst; exact B.
  - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
    cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
    cbv beta iota in H.
    destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst. exact B.
  - destruct todo as [|todo']; [discriminate|].
    bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
    inversion H; subst. apply Forall_app. split; [exact B|].
    constructor; [|constructor].
    apply read_number_ok in Hx. destruct Hx as [Lt _].
    apply nat_byte. exact Lt.
  - bind_in H x Hx. destruct x as [[ll dl] middle].
    cbv beta iota in H. inversion H; subst. exact B.
  - bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
    destruct (s <? 256) eqn:Ls.
    { inversion H; subst. apply Forall_app. split; [exact B|].
      constructor; [|constructor]. apply nat_byte. now apply Nat.ltb_lt. }
    destruct (s =? 256); [inversion H; subst; exact B|].
    bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
    bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
    bind_in H x Hdistance. destruct x as [distance bits4].
    cbv beta iota in H.
    destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
    inversion H; subst. apply copy_bytes. exact B.
  - discriminate.
Qed.

Lemma reads_z_bytes how s bits s' rest :
  reads_z how s bits s' rest -> all_bytes (snd s) -> all_bytes (snd s').
Proof.
  induction 1 as [s bits|[p out] bits [p1 out1] b1 s2 b2 E I R IH];
    intro B; [exact B|].
  apply IH. cbn [snd] in *. apply item_z_ok in I.
  exact (item_bytes _ _ _ _ _ _ _ I B).
Qed.

(** The reading of one call keeps them bytes: it reads items, or it has
    passed a copy from too far back and stands still ([go_room_reads]
    and [far_keeps] of [RoomEnd.v]). *)
Lemma go_room_bytes how r fuel p out pend far bits room stop'
    (s' : kept_state) bits' room' :
  go_room how r fuel p out pend far bits room
  = Some (stop', s', bits', room') ->
  all_bytes (out ++ pend) -> all_bytes (all_data s').
Proof.
  intros H B. destruct far.
  - destruct (far_keeps how r _ _ _ _ _ _ _ _ _ _ H) as [_ [Ea _]].
    rewrite Ea. exact B.
  - destruct s' as [[[p' out'] pend'] far'].
    destruct (go_room_reads how r _ _ _ _ _ _ _ _ _ _ _ _ _ H)
      as [mid [R _]].
    exact (reads_z_bytes _ _ _ _ _ R B).
Qed.

(** The data a state stands for, written or not yet, is bytes. *)
Definition kept_bytes (c : shaped (K := kept_state)) : Prop :=
  let '(k, _, _) := c in all_bytes (all_data k).

Lemma kept_bytes_written c : kept_bytes c -> all_bytes (data_s c).
Proof.
  destruct c as [[k held] failed]. cbn [kept_bytes data_s]. unfold all_data.
  intro B. apply Forall_app in B. exact (proj1 B).
Qed.

Lemma call_bytes how r exact c given room stop c' taken room' :
  call_slow how r exact c given room = Some (stop, c', taken, room') ->
  kept_bytes c -> kept_bytes c'.
Proof.
  destruct c as [[k held] failed]. unfold call_slow, shaped_call.
  cbn [kept_bytes]. intros H B.
  destruct failed; [injection H as _ <- _ _; exact B|].
  destruct (room_call how r k held given room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  assert (B0 : all_bytes (all_data k0)).
  { destruct k as [[[p out] pend] far]. unfold room_call in Un.
    exact (go_room_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ Un B). }
  cbv zeta in H. destruct stop0; injection H as _ <- _ _; exact B0.
Qed.

Local Abbreviation Ws := (wrapped (C := shaped (K := kept_state))).

(** One call of the zlib stream's function keeps them bytes. *)
Lemma wrapped_bytes how r exact (w : Ws) given room stop (w' : Ws) taken
    room' :
  wrapped_call (call_slow how r exact) data_s w given room
  = Some (stop, w', taken, room') ->
  kept_bytes (snd w) -> kept_bytes (snd w').
Proof.
  destruct w as [p c]. cbn [snd]. intros H B.
  assert (Chk : forall c0 got G rm before st (w1 : Ws) t rm',
            check_part data_s c0 got G rm before = Some (st, w1, t, rm') ->
            snd w1 = c0).
  { intros c0 got G rm before st w1 t rm'. rewrite check_part_eq.
    destruct (length (got ++ firstn (4 - length got) G) <? 4);
      [|destruct (msb_first (got ++ firstn (4 - length got) G)
                  =? update 1 (data_s c0))%Z];
      intro X; injection X as _ <- _ _; reflexivity. }
  assert (Dat : forall c0 G rm before st (w1 : Ws) t rm',
            kept_bytes c0 ->
            data_part (call_slow how r exact) data_s c0 G rm before
            = Some (st, w1, t, rm') ->
            kept_bytes (snd w1)).
  { intros c0 G rm before st w1 t rm' B0. unfold data_part.
    destruct (call_slow how r exact c0 G rm) as [[[[s c1] tk] rm1]|] eqn:E;
      [|discriminate].
    pose proof (call_bytes _ _ _ _ _ _ _ _ _ _ E B0) as B1.
    destruct s; intro X;
      [rewrite (Chk _ _ _ _ _ _ _ _ _ X); exact B1
      | injection X as _ <- _ _; exact B1 ..]. }
  destruct p as [got|got|id| |got| |]; cbn [wrapped_call] in H.
  - destruct (head_cases how r exact _ _ _ _ _ _ _ _ H)
      as [[_ [_ [-> _]]]
         |[cmf [flg [_ [[_ [_ [-> _]]]|[[_ [_ Hi]]|[_ [_ Hd]]]]]]]].
    + exact B.
    + exact B.
    + destruct (id_cases _ _ _ _ _ _ _ _ _ Hi) as [_ [-> _]]. exact B.
    + exact (Dat _ _ _ _ _ _ _ _ B Hd).
  - destruct (id_cases _ _ _ _ _ _ _ _ _ H) as [_ [-> _]]. exact B.
  - injection H as _ <- _ _. exact B.
  - exact (Dat _ _ _ _ _ _ _ _ B H).
  - rewrite (Chk _ _ _ _ _ _ _ _ _ H). exact B.
  - injection H as _ <- _ _. exact B.
  - injection H as _ <- _ _. exact B.
Qed.

Lemma calls_bytes how r exact (w : Ws) T (w' : Ws) T' :
  calls_take (call_slow how r exact) data_s w T w' T' ->
  kept_bytes (snd w) -> kept_bytes (snd w').
Proof.
  induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
    intro B; [exact B|].
  exact (IH (wrapped_bytes _ _ _ _ _ _ _ _ _ _ H B)).
Qed.
