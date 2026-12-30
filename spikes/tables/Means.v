(** The entry that the model of inflate_table makes for a symbol means
    what the specification says the symbol stands for. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode.
Require Import Table Agrees.
Import ListNotations.
Open Scope Z_scope.

(** What a row of the specification's table says of a symbol: the first
    value it stands for, and its number of extra bits. *)
Definition row_meaning (table : list (nat * nat * Z * Z)) (s : nat) : meaning :=
  match find (fun row => (row_code row =? s)%nat) table with
  | Some (_, width, first, _) => Base first (Z.of_nat width)
  | None => Invalid_code
  end.

(** A symbol of the literal and length code: a literal below 256, the
    end of the block at 256, and above that a row of the table of
    lengths, or no meaning. *)
Definition litlen_meaning (s : nat) : meaning :=
  if (s <? 256)%nat then Literal (Z.of_nat s)
  else if (s =? 256)%nat then End_block
  else row_meaning length_table s.

Definition dist_meaning (s : nat) : meaning := row_meaning distance_table s.

Lemma all_below (P : nat -> bool) n :
  forallb P (seq 0 n) = true -> forall s, (s < n)%nat -> P s = true.
Proof.
  intros H s Hs. rewrite forallb_forall in H. apply H. apply in_seq. lia.
Qed.

(** **Literals and lengths:** every symbol from 0 to 287.  The symbols
    286 and 287, which have no row, are an invalid code. *)
Theorem litlen_entries s bits :
  (s < 288)%nat -> means (entry_for LENS s bits) = litlen_meaning s.
Proof.
  intro H. apply meaning_eqb_eq.
  assert (E : means (entry_for LENS s bits) = means (entry_for LENS s 0)).
  { unfold entry_for. destruct (s + 1 <? match_of LENS)%nat; [reflexivity|].
    destruct (match_of LENS <=? s)%nat; reflexivity. }
  rewrite E.
  apply (all_below (fun s => meaning_eqb (means (entry_for LENS s 0))
                               (litlen_meaning s)) 288); [|exact H].
  vm_compute. reflexivity.
Qed.

(** **Distances:** every symbol from 0 to 31.  The symbols 30 and 31,
    which have no row, are an invalid code. *)
Theorem dist_entries s bits :
  (s < 32)%nat -> means (entry_for DISTS s bits) = dist_meaning s.
Proof.
  intro H. apply meaning_eqb_eq.
  assert (E : means (entry_for DISTS s bits) = means (entry_for DISTS s 0)).
  { unfold entry_for. destruct (s + 1 <? match_of DISTS)%nat; [reflexivity|].
    destruct (match_of DISTS <=? s)%nat; reflexivity. }
  rewrite E.
  apply (all_below (fun s => meaning_eqb (means (entry_for DISTS s 0))
                               (dist_meaning s)) 32); [|exact H].
  vm_compute. reflexivity.
Qed.

(** **The code of the code lengths:** every symbol from 0 to 18 is
    itself. *)
Theorem code_length_entries s bits :
  (s < 19)%nat -> means (entry_for CODES s bits) = Literal (Z.of_nat s).
Proof.
  intro H. apply meaning_eqb_eq.
  assert (E : means (entry_for CODES s bits) = means (entry_for CODES s 0)).
  { unfold entry_for. destruct (s + 1 <? match_of CODES)%nat; [reflexivity|].
    destruct (match_of CODES <=? s)%nat; reflexivity. }
  rewrite E.
  apply (all_below (fun s => meaning_eqb (means (entry_for CODES s 0))
                               (Literal (Z.of_nat s))) 19); [|exact H].
  vm_compute. reflexivity.
Qed.
