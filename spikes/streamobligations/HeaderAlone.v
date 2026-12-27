(** * A header alone, and what the loop of uncompr.c answers

    Proofs.  Nothing here is to be trusted.

    The source is the two bytes of a header that names no dictionary,
    and nothing more.  zlib's [uncompress2] answers "bad data" with both
    bytes used and nothing written, whatever the room.  The
    collaborator's review of 2026-12-26 found that the text let a
    decoder with no room use neither byte, and the loop then answer
    "buffer error".  Obligation 23 was added for it.

    [plain_header_result]: with obligation 23 in the text, the loop of
    [uncompr.c] over any stream that lives, with memory granted, gives
    zlib's answer.  The proof is the collaborator's, changed to read the
    obligation from the text. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
From fvzlib.api Require Uncompress.
Require Import InflateStream InflateLoop CaseFacts Cases Uncompress2
  Uncompress2Calls UncompressPattern.
Import ListNotations.

Theorem plain_header_result (cmf flg : Z) (cap : nat) (l : life)
    (result : Z) (dest : list Z) (dl sl : nat) :
  all_bytes [cmf; flg] -> zlib_header cmf flg false ->
  lives Zlib_wrapped l -> memory_of l = Granted ->
  uncompress2_calls [cmf; flg] cap l result dest dl sl ->
  result = Uncompress.Z_DATA_ERROR /\ sl = 2 /\ dl = 0.
Proof.
  intros Hb Hh Hl Hg Hc.
  pose proof (calls_strong _ _ _ _ _ _ _ Hl Hc Hb) as HS.
  rewrite Hg in HS.
  destruct HS as [[Hsl _] [[R [S [B _]]] _]].
  unfold lives in Hl. unfold memory_of in Hg. unfold uncompress2_calls in Hc.
  destruct (state_granted l); [|discriminate].
  destruct Hl as (_ & Hm & _).
  destruct Hc as (h & e & E & Hp & Stop & _ & Hused & Hwrote & _).
  rewrite E in *.
  assert (V : forall x, In x (h ++ [e]) -> all_bytes (given (fst x))).
  { intros x Hin. apply in_split in Hin as (u & v & Heq).
    rewrite (proj1 (Hp u x v Heq)). now apply all_bytes_skipn. }
  assert (A : all_used h ++ given (fst e) = [cmf; flg]).
  { destruct (pattern_beginning _ _ _ (pattern_front _ _ _ _ Hp)) as [r Er].
    rewrite (proj1 (Hp h e [] eq_refl)).
    rewrite Er, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (Hm h e [] eq_refl V) as (N & Ha).
  destruct (Ha (run_not_final_before _ _ h e Hp)) as (_ & _ & H20 & _).
  assert (P : 2 <= length (all_used (h ++ [e]))).
  { apply (proj2 (H20 eq_refl)). rewrite A. simpl. lia. }
  change (sl <= 2) in Hsl. assert (sl = 2) by lia.
  pose proof (run_I_first _ _ h e Hp) as HI.
  rewrite <- Hused, H in HI. change ([cmf; flg] = all_used (h ++ [e])) in HI.
  obl N.
  destruct (O15 eq_refl) as [O _]. rewrite <- HI in O.
  assert (D : data_in ([cmf; flg] ++ [3; 0]%Z) [] []).
  { exists cmf, flg, [3; 0]%Z. split; [reflexivity|].
    exact (conj Hh empty_deflate). }
  destruct (O _ _ _ D) as [r Q]. symmetry in Q. apply app_eq_nil in Q as [W _].
  rewrite W in Hwrote. split; [|now split].
  destruct R as [Ok | [Err | Buf]];
    [|assumption | specialize (B Buf); cbn in B; lia].
  destruct (S Ok) as [_ (c & f & comp & tr & Etr & _ & _ & _ & L & _)].
  rewrite H in Etr. apply (f_equal (@length Z)) in Etr.
  rewrite !length_app in Etr. cbn in Etr. lia.
Qed.
