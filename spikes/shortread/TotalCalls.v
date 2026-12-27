(** * A call always answers

    The function with room counts down as it reads items, so that it
    is a function at all, and answers nothing if the count runs out.
    Here that never happens: every item read uses a bit, and the count
    starts above the bits there are.

    - [room_has_fuel]: the function with room answers, from any good
      place, with the count above the bits.
    - [reachable_calls_always_answer]: the function that the trial
      runs answers at every state that calls reach from its start,
      whatever bytes it is given and whatever room, none included.

    So the calls that [zok] and the other loops count as a call that
    answered nothing are never made from the start.

    The proofs are the collaborator's, from the review of the branch at
    766f394. *)

From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook CallRefuse CallEnds CallGives CallAny.
Import ListNotations.

Local Abbreviation sc := (call_slow zlib_checks as_zlib true).
Local Abbreviation fc := (call_fast zlib_checks as_zlib true).
Local Abbreviation cs := (shaped (K := kept_state)).
Local Abbreviation ws := (wrapped (C := cs)).

Lemma room_has_fuel : forall fuel p out pend far bits room,
  length bits < fuel -> good (p, []) ->
  go_room zlib_checks as_zlib fuel p out pend far bits room <> None.
Proof.
  induction fuel as [|f IH]; intros p out pend far bits room L G; [lia|].
  cbn [go_room]. cbv zeta.
  remember (Nat.min room (length pend)) as k.
  destruct (skipn k pend); [|discriminate].
  destruct far; [discriminate|].
  destruct (ended (p,out ++ firstn k pend)); [discriminate|].
  destruct ((negb (reads_on as_zlib) || (stored_waits as_zlib && is_data p))
              && (room - k =? 0)); [discriminate|].
  destruct (item_z zlib_checks (p,out ++ firstn k pend) bits)
     as [[[p1 out1] bits1]| |] eqn:E; [|discriminate|].
  - apply item_z_ok in E.
    pose proof (item_shorter zlib_checks zlib_1_4 zlib_checks_follow
                  (p,out ++ firstn k pend) _ _ _ G E) as Shorter.
    apply IH; [lia|].
    exact (item_good zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous
             (p,out ++ firstn k pend) _ (p1,out1) _ G E).
  - destruct (far_waits as_zlib && (room - k =? 0));
      [destruct (far_back zlib_checks (p, out ++ firstn k pend) bits)|];
      discriminate.
Qed.

Definition fine_c (c : cs) := fine_kept (fst (fst c)).
Lemma raw_total c given room :
  fine_c c -> sc c given room <> None.
Proof.
  destruct c as [[[[[p out] pend] far] held] failed]. intro F.
  unfold call_slow, shaped_call. destruct failed; [discriminate|].
  destruct (room_call zlib_checks as_zlib (p,out,pend,far) held given room)
    as [[[[s k] rest] rm]|] eqn:E.
  - destruct s; discriminate.
  - exfalso. unfold room_call in E.
    exact (room_has_fuel _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) F E).
Qed.

Lemma raw_fine c given room st c' n rm :
  fine_c c -> sc c given room = Some (st,c',n,rm) -> fine_c c'.
Proof.
  destruct c as [[k h] f], c' as [[k' h'] f'].
  exact (slow_call_keeps_fine zlib_checks zlib_1_4 zlib_checks_follow
           zlib_unambiguous as_zlib true k h f given room st k' h' f' n rm).
Qed.

Definition adequate (a : option (zstop * ws * nat * nat)) :=
  match a with Some (_, (_, c), _, _) => fine_c c | None => False end.
Lemma body_total c given room before :
  fine_c c -> adequate (data_part sc data_s c given room before).
Proof.
  intro F. unfold data_part.
  destruct (sc c given room) as [[[[st c'] n] rm]|] eqn:E;
    [|exact (raw_total c given room F E)].
  pose proof (raw_fine _ _ _ _ _ _ _ F E) as F'.
  destruct st; try exact F'.
  unfold check_part. destruct (fill 4 [] (skipn n given)) as [got t].
  destruct (length got <? 4);
    [|destruct (msb_first got =? update 1 (data_s c'))%Z]; exact F'.
Qed.

Lemma wrap_total p c given room :
  fine_c c -> adequate (wrapped_call sc data_s (p,c) given room).
Proof.
  intro F. destruct p as [got|got|id| |got| |]; cbn [wrapped_call]; try exact F.
  - unfold head_part. destruct (fill 2 got given) as [b t].
    destruct b as [|a [|b [|d l]]]; try exact F.
    destruct (header_ok a b); [|exact F].
    destruct (fdict_set b); [|now apply body_total].
    unfold id_part. destruct (fill 4 [] (skipn t given)) as [u v].
    destruct (length u <? 4); exact F.
  - unfold id_part. destruct (fill 4 got given) as [b t].
    destruct (length b <? 4); exact F.
  - now apply body_total.
  - unfold check_part. destruct (fill 4 got given) as [b t].
    destruct (length b <? 4);
      [|destruct (msb_first b =? update 1 (data_s c))%Z]; exact F.
Qed.

Lemma reachable_fine w T w' T' :
  calls_take sc data_s w T w' T' -> fine_c (snd w) -> fine_c (snd w').
Proof.
  induction 1 as [w T|[p c] T given room stop [q c'] n rm w' T' E R IH].
  - trivial.
  - intro F. apply IH. pose proof (wrap_total p c given room F) as A.
    rewrite E in A. exact A.
Qed.

Theorem reachable_calls_always_answer w T given room :
  calls_take fc data_f wrapped_start_f [] w T ->
  exists stop w' n rm, zlib_wrapped_call_f true w given room
                         = Some (stop,w',n,rm).
Proof.
  intro R. destruct w as [p c].
  destruct (calls_take_same sc fc data_s data_f shaped_fast
              (call_fast_same zlib_checks as_zlib true) data_f_same
              _ _ _ _ R (ZHead []) shaped_start eq_refl)
    as [c1 [Eq S]].
  cbn [fst] in Eq,S. inversion Eq; subst c.
  pose proof (reachable_fine _ _ _ _ S ltac:(exact I)) as F.
  pose proof (wrap_total p c1 given room F) as A.
  unfold zlib_wrapped_call_f.
  rewrite (same_wrapped sc fc data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib true) data_f_same).
  destruct (wrapped_call sc data_s (p,c1) given room)
    as [[[[st [q c2]] t] rm]|]; [|contradiction].
  exists st, (q,shaped_fast c2), t, rm. reflexivity.
Qed.
