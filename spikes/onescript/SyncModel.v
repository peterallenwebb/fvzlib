(** * What [syncsearch] computes

    [syncsearch] of [inflate.c] looks in a buffer for the four bytes 0, 0,
    255, 255.  It keeps a count of how many of them it has seen in order,
    from 0 to 4, and stops when the count is 4 or the buffer ends.

    This is a model of that, written from the C.  It is not a
    specification from the manual: [syncsearch] is not in the manual. *)

From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Local Open Scope Z_scope.

(** One byte [b] read with the count at [got]. *)
Definition sync_step (got b : Z) : Z :=
  if b =? (if got <? 2 then 0 else 255) then got + 1
  else if b =? 0 then 4 - got
  else 0.

(** Reading [bs] with the count at [got]: the count at the end, and how
    many bytes were read. *)
Fixpoint sync_run (got : Z) (bs : list Z) : Z * Z :=
  match bs with
  | [] => (got, 0)
  | b :: rest =>
      if got <? 4
      then let (g, n) := sync_run (sync_step got b) rest in (g, n + 1)
      else (got, 0)
  end.

Definition sync_have (got : Z) (bs : list Z) : Z := fst (sync_run got bs).
Definition sync_read (got : Z) (bs : list Z) : Z := snd (sync_run got bs).

Lemma sync_step_range got b : 0 <= got < 4 -> 0 <= sync_step got b <= 4.
Proof.
  intros. unfold sync_step.
  destruct (b =? _); [lia|]. destruct (b =? 0); lia.
Qed.

(** With the count at 4 or more, nothing is read. *)
Lemma sync_run_done got bs : 4 <= got -> sync_run got bs = (got, 0).
Proof.
  intros. destruct bs as [|b rest]; [reflexivity|].
  simpl. destruct (got <? 4) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity].
Qed.

Lemma sync_run_cons got b rest :
  got < 4 ->
  sync_run got (b :: rest)
  = (sync_have (sync_step got b) rest, sync_read (sync_step got b) rest + 1).
Proof.
  intros. unfold sync_have, sync_read. simpl.
  destruct (got <? 4) eqn:E; [|apply Z.ltb_ge in E; lia].
  destruct (sync_run (sync_step got b) rest). reflexivity.
Qed.

Lemma sync_have_cons got b rest :
  got < 4 -> sync_have got (b :: rest) = sync_have (sync_step got b) rest.
Proof.
  intros. unfold sync_have at 1. rewrite sync_run_cons by lia. reflexivity.
Qed.

Lemma sync_read_cons got b rest :
  got < 4 -> sync_read got (b :: rest) = sync_read (sync_step got b) rest + 1.
Proof.
  intros. unfold sync_read at 1. rewrite sync_run_cons by lia. reflexivity.
Qed.

Lemma sync_have_done got bs : 4 <= got -> sync_have got bs = got.
Proof. intros. unfold sync_have. rewrite sync_run_done by lia. reflexivity. Qed.

Lemma sync_read_done got bs : 4 <= got -> sync_read got bs = 0.
Proof. intros. unfold sync_read. rewrite sync_run_done by lia. reflexivity. Qed.

(** No more is read than there is. *)
Lemma sync_read_range got bs : 0 <= sync_read got bs <= Zlength bs.
Proof.
  revert got. induction bs as [|b rest IH]; intros got.
  - unfold sync_read. simpl. rewrite Zlength_nil. lia.
  - rewrite Zlength_cons. destruct (Z_lt_ge_dec got 4).
    + rewrite sync_read_cons by lia. specialize (IH (sync_step got b)). lia.
    + rewrite sync_read_done by lia. pose proof (Zlength_correct rest). lia.
Qed.

(** A count that begins from 0 to 4 ends from 0 to 4. *)
Lemma sync_have_range got bs : 0 <= got <= 4 -> 0 <= sync_have got bs <= 4.
Proof.
  revert got. induction bs as [|b rest IH]; intros got H.
  - unfold sync_have. simpl. lia.
  - destruct (Z_lt_ge_dec got 4).
    + rewrite sync_have_cons by lia. apply IH. apply sync_step_range. lia.
    + rewrite sync_have_done by lia. lia.
Qed.

(** What the comment above the C function promises: if the count at the
    end is less than 4, the whole buffer was read. *)
Lemma sync_not_found_reads_all got bs :
  sync_have got bs < 4 -> sync_read got bs = Zlength bs.
Proof.
  revert got. induction bs as [|b rest IH]; intros got H.
  - reflexivity.
  - rewrite Zlength_cons. destruct (Z_lt_ge_dec got 4).
    + rewrite sync_have_cons in H by lia. rewrite sync_read_cons by lia.
      rewrite (IH _ H). lia.
    + rewrite sync_have_done in H by lia. lia.
Qed.
