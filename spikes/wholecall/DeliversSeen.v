(** * What has been read of the bytes taken

    [took2] of [spikes/shortread] says what the function for the data
    has read of the bytes it took.  It says nothing once a copy from too
    far back has been passed over for want of room: the bits after that
    copy are then kept unread.

    [seen] says it then too: the item reader has read the bits of the
    bytes taken, up to the place kept and the data kept, with some bits
    left in hand.  It holds at the start, and every call that is not
    refused keeps it: [seen_kept]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  CallTook CallRefuse.
Import ListNotations.

Local Abbreviation reads := (Resume.reads Items.ended (item zlib_checks)).

Lemma skipn_its_front {A} (a b : list A) : skipn (length a) (a ++ b) = b.
Proof. now rewrite skipn_app, Nat.sub_diag, skipn_all, skipn_O. Qed.

(** A call that passes over a copy from too far back has read items up
    to it, and the bits it leaves are an end of the bits there. *)
Lemma go_room_far r : forall fuel p out pend bits room stop p' out' pend'
    bits' room',
  good (p, @nil Z) ->
  go_room zlib_checks r fuel p out pend false bits room
  = Some (stop, (p', out', pend', true), bits', room') ->
  exists mid front,
    reads_z zlib_checks (p, out ++ pend) bits (p', out' ++ pend') mid /\
    mid = front ++ bits'.
Proof.
  induction fuel as [|f IH];
    intros p out pend bits room stop p' out' pend' bits' room' G H;
    pose proof H as H0; cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    pose proof (firstn_skipn k pend) as FS;
    (destruct (skipn k pend) as [|x l]; [|discriminate H]);
    rewrite app_nil_r in FS;
    (destruct (Items.ended (p, out ++ firstn k pend)) eqn:En;
     [discriminate H|]);
    match type of H with
    | (if ?c then _ else _) = _ => destruct c; [discriminate H|]
    end;
    (destruct (item_z zlib_checks (p, out ++ firstn k pend) bits)
       as [[[p1 o1] b1]| |] eqn:It; [| discriminate H |]).
  1, 3: shelve.
  all: match type of H with
       | match ?c with _ => _ end = _ => destruct c as [b2|] eqn:Fb;
                                         [|discriminate H]
       end;
       inversion H; subst;
       destruct (go_room_end zlib_checks zlib_1_4 zlib_checks_follow
                   zlib_unambiguous _ _ _ _ _ _ _ _ _ _ _ _ G H0)
         as [_ [used E]];
       exists bits, used; split; [|exact E];
       rewrite app_nil_r, FS; constructor.
  Unshelve.
  - discriminate H.
  - assert (G1 : good (p1, @nil Z)).
    { exact (item_good zlib_checks zlib_1_4 zlib_checks_follow
               zlib_unambiguous (p, out ++ firstn k pend) _ (p1, o1) _ G
               (item_z_ok _ _ _ _ It)). }
    destruct (item_z_extends _ _ _ _ _ _ _ It) as [more Em]. subst o1.
    rewrite skipn_its_front in H.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ G1 H) as [mid [front [Rz Emid]]].
    exists mid, front. split; [|exact Emid].
    rewrite <- FS at 1.
    eapply reads_one; [exact En | exact It | exact Rz].
Qed.

(** A call that wants input has passed over no such copy. *)
Lemma go_room_wants_near r : forall fuel p out pend far bits room k' bits'
    room',
  go_room zlib_checks r fuel p out pend far bits room
  = Some (RWants, k', bits', room') ->
  passed_far k' = false.
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (destruct (skipn k pend) as [|x l]; [|discriminate H]);
    (destruct far;
     [match type of H with
      | context [if ?c then _ else _] => destruct c; discriminate H
      end|]);
    (destruct (Items.ended (p, out ++ firstn k pend)); [discriminate H|]);
    match type of H with
    | (if ?c then _ else _) = _ => destruct c; [discriminate H|]
    end;
    (destruct (item_z zlib_checks (p, out ++ firstn k pend) bits)
       as [[[p1 o1] b1]| |] eqn:It).
  1, 4: shelve.
  1, 3: inversion H; reflexivity.
  1, 2: match type of H with
        | match ?c with _ => _ end = _ => destruct c; discriminate H
        end.
  Unshelve.
  - discriminate H.
  - exact (IH _ _ _ _ _ _ _ _ _ H).
Qed.

(** ** What has been read, whatever was passed over *)
Definition seen (c : shaped (K := kept_state)) (T : list Z) : Prop :=
  took2 zlib_checks c T /\
  let '(k, _, _) := c in
  exists held0,
    reads (Block, []) (bits_of_bytes T) (place_of k, all_data k) held0.

Lemma seen_start : seen shaped_start [].
Proof.
  split; [exact (took2_start zlib_checks)|]. exists []. constructor.
Qed.

Lemma seen_kept exact c T given room stop c' taken room' :
  seen c T ->
  call_slow zlib_checks as_zlib exact c given room
  = Some (stop, c', taken, room') ->
  stop <> RRefused -> seen c' (T ++ firstn taken given).
Proof.
  intros [Tk2 J] C NR.
  pose proof (took2_kept zlib_checks zlib_1_4 zlib_checks_follow
                zlib_checks_cover zlib_unambiguous as_zlib exact _ _ _ _ _ _
                _ _ Tk2 C NR) as Tk2'.
  split; [exact Tk2'|].
  destruct c as [[k held] failed]. destruct c' as [[k' held'] failed'].
  destruct J as [held0 J].
  destruct Tk2 as [[Ef [F Tk]] _]. subst failed.
  destruct Tk2' as [[Ef' [_ Tk']] _]. subst failed'.
  pose proof C as C0. unfold call_slow, shaped_call in C.
  destruct (room_call zlib_checks as_zlib k held given room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  assert (A : stop0 = stop /\ k0 = k').
  { destruct stop0; inversion C; subst; split; reflexivity. }
  destruct A as [-> ->].
  pose proof (slow_nothing_lost zlib_checks zlib_1_4 zlib_checks_follow
                zlib_unambiguous as_zlib exact _ _ _ _ _ _ _ _ _ _ _ F C0 Un)
    as NL.
  destruct k as [[[p out] pend] far]. destruct k' as [[[p' out'] pend'] far'].
  unfold room_call in Un.
  cbn [place_of all_data written pending passed_far fst snd] in *.
  assert (EB : bits_of_bytes T ++ bits_of_bytes given
               = bits_of_bytes (T ++ firstn taken given)
                 ++ bits_of_bytes (skipn taken given)).
  { transitivity (bits_of_bytes T
                  ++ bits_of_bytes (firstn taken given ++ skipn taken given));
      [now rewrite firstn_skipn|].
    rewrite !bits_of_bytes_app. apply app_assoc. }
  destruct far' eqn:Efar'.
  2: { destruct (Tk' eq_refl) as [R _]. exists held'. exact R. }
  destruct far.
  - destruct (far_keeps _ _ _ _ _ _ _ _ _ _ _ _ Un) as [Ep [Ed _]].
    cbn [place_of all_data written pending fst snd] in Ep, Ed. subst p'.
    rewrite Ed, bits_of_bytes_app.
    exists (held0 ++ bits_of_bytes (firstn taken given)).
    exact (reads_kept good Items.ended (item zlib_checks)
             (item_good zlib_checks zlib_1_4 zlib_checks_follow
                zlib_unambiguous) (item_kept zlib_checks)
             (Block, []) _ _ _ _ Logic.I (whole_bytes _) J).
  - destruct (Tk eq_refl) as [R _].
    destruct (go_room_far _ _ _ _ _ _ _ _ _ _ _ _ _ F Un)
      as [mid [front [Rz Emid]]].
    apply reads_z_reads in Rz.
    pose proof (reads_kept good Items.ended (item zlib_checks)
                  (item_good zlib_checks zlib_1_4 zlib_checks_follow
                     zlib_unambiguous) (item_kept zlib_checks)
                  (Block, []) _ _ _ (bits_of_bytes given) Logic.I
                  (whole_bytes given) R) as R'.
    pose proof (Resume.reads_trans _ _ _ _ _ _ _ _ R' Rz) as R2.
    exists (front ++ held').
    refine (reads_without zlib_checks zlib_1_4 zlib_checks_follow
              zlib_checks_cover zlib_unambiguous _
              (whole_bytes (skipn taken given)) _ _ _ _ R2 _ _ Logic.I EB _).
    rewrite Emid, <- NL. now rewrite app_assoc.
Qed.
