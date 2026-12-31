(** The room a caller of [inflate_table] gives, as the proof of the C
    asks for it, and where it is met.  Of the model only. *)
From Stdlib Require Import List Bool ZArith Lia.
Require Import Table Single Filled Multi Safe Total.
Local Open Scope Z_scope.

(** Every state of the model's loop that is safe, that leads to what
    the function answers, and whose size zlib does not refuse, is
    within [N] entries. *)
Definition room_for (ty : codetype) (lens : list nat) (bits0 : nat)
    (N : Z) : Prop :=
  forall f s,
    safe ty lens (root_of lens bits0) (max_of lens) (S f) s ->
    make (S f) ty lens (sorted lens) (root_of lens bits0)
      (max_of lens) s = inflate_table ty lens bits0 ->
    too_much ty (used s) = false ->
    used s <= N.

(** The model's loop never answers with a refusal. *)
Lemma make_not_invalid ty lens work root max : forall fuel s,
  make fuel ty lens work root max s <> Invalid.
Proof.
  induction fuel as [|fuel IH]; intro s; [discriminate|].
  cbn [make]. cbv zeta.
  repeat match goal with
         | |- (if ?b then _ else _) <> _ => destruct b
         end; try discriminate; apply IH.
Qed.

(** A table the loop returns is no shorter than the table it had. *)
Lemma make_grows fuel ty lens work root mx :
  forall s t r, make fuel ty lens work root mx s = Built t r ->
    (length (tbl s) <= length t)%nat.
Proof.
  induction fuel as [|fuel IH]; intros s t r H; [discriminate|].
  cbn [make] in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c eqn:? in H
  end; try discriminate;
    try (apply IH in H; cbn [tbl] in H;
         rewrite ?set_at_length, ?length_app, ?fill_length, ?repeat_length in H;
         lia).
  all: injection H as <- <-;
       match goal with
       | |- context [length (if ?b then _ else _)] => destruct b
       end; rewrite ?set_at_length, fill_length; lia.
Qed.

(** **Literal and length codes:** zlib's own check is the room. *)
Lemma room_lens lens bits N : 852 <= N -> room_for LENS lens bits N.
Proof.
  intros HN f s _ _ Ht. unfold too_much, ENOUGH_LENS in Ht.
  apply Z.ltb_ge in Ht. lia.
Qed.

(** **Distance codes:** the same. *)
Lemma room_dists lens bits N : 592 <= N -> room_for DISTS lens bits N.
Proof.
  intros HN f s _ _ Ht. unfold too_much, ENOUGH_DISTS in Ht.
  apply Z.ltb_ge in Ht. lia.
Qed.

(** **The code of the code lengths,** which zlib does not check: with
    lengths of 7 at most and a root of 7, as [inflate] calls it, 128
    entries are room. *)
Lemma room_codes lens N :
  Forall (fun l => (l <= 7)%nat) lens -> 128 <= N ->
  room_for CODES lens 7 N.
Proof.
  intros F7 HN f s Hsafe Hmake _.
  assert (F15 : Forall (fun l => (l <= 15)%nat) lens).
  { rewrite Forall_forall in *. intros l Hl. pose proof (F7 l Hl). lia. }
  cbn [safe] in Hsafe. destruct Hsafe as [[Hlen _] _].
  pose proof (model_answers CODES lens 7 F15) as K.
  destruct (inflate_table CODES lens 7) as [t r| | |] eqn:ER.
  - pose proof (make_grows _ _ _ _ _ _ _ _ _ Hmake) as G.
    pose proof (code_lengths_room lens t r F7 ER) as C. lia.
  - exfalso. exact (make_not_invalid _ _ _ _ _ _ _ Hmake).
  - exfalso. destruct K as [_ K]. apply K. reflexivity.
  - contradiction.
Qed.
