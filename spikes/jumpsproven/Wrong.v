(** * Functions the removal must refuse

    Four small functions, written by hand as Clight.  Each fails one of
    the four checks of [proofs/lib/Jumps.v] and passes the other three,
    and the removal refuses it.  With each is said what would go wrong
    if it were not refused.

    That is said and not proven.  No function here is run, and no pair
    of programs is shown to behave differently.  What is proven is in
    the other direction: the proof of the theorem fails when any one of
    the four checks is taken out of the removal.  That was tried, and
    the README has it. *)

From compcert Require Import Coqlib Integers AST Ctypes Clight Clightdefs.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Jumps.
Import ListNotations.

Definition L : label := 1%positive.
Definition M : label := 2%positive.
Definition _x : ident := 3%positive.

Definition one : expr := Econst_int (Int.repr 1) tint.
Definition set_x : statement := Sset _x one.
Definition ret_x : statement := Sreturn (Some (Etempvar _x tint)).

(** The four checks, in the order of the removal: the code at the label
    is closed, it returns on every path, no statement before the label
    has a label of that name in it, and no jump is left. *)
Definition checks (body : statement) : option (list bool) :=
  match find_tail L body with
  | Some tail =>
      Some [closed tail; always_returns tail; label_first L body;
            goto_free (drop_label L (subst_goto L tail body))]
  | None => None
  end.

(** A function the removal accepts, to compare with: a loop left by a
    jump to code that returns. *)
Definition good : statement :=
  Ssequence (Sloop (Sgoto L) Sskip) (Slabel L ret_x).

Example good_accepted :
  checks good = Some [true; true; true; true] /\
  remove_jumps_body L good = Some (Ssequence (Sloop ret_x Sskip) ret_x).
Proof. split; reflexivity. Qed.

(** ** A [break] at the label

    The code at the label ends in a [break] that no loop of its own
    takes.  Where it stands, after the loop, Clight has no step for it.
    A copy put inside the loop would leave the loop and go on. *)
Definition leaves : statement :=
  Ssequence (Sloop (Sgoto L) Sskip)
            (Ssequence (Slabel L (Sifthenelse one Sbreak ret_x)) ret_x).

Example leaves_refused :
  checks leaves = Some [false; true; true; true] /\
  remove_jumps_body L leaves = None.
Proof. split; reflexivity. Qed.

(** ** Code at the label that can come to its end

    The code at the label sets a variable and does not return.  In the
    function as written, coming to its end leaves the function.  A copy
    put inside the loop would go round the loop again. *)
Definition runs_on : statement :=
  Ssequence (Sloop (Sgoto L) Sskip) (Slabel L set_x).

Example runs_on_refused :
  checks runs_on = Some [true; false; true; true] /\
  remove_jumps_body L runs_on = None.
Proof. split; reflexivity. Qed.

(** ** Two labels of one name

    A label of the same name stands inside the loop, before the one on
    the body's sequence.  A jump in Clight goes to the first, which sets
    the variable and goes round.  The removal would put in a copy of the
    code at the second, which returns.  C does not allow two labels of
    one name in a function, but Clight's syntax does. *)
Definition twice : statement :=
  Ssequence (Sloop (Ssequence (Slabel L set_x) (Sgoto L)) Sskip)
            (Slabel L ret_x).

Example twice_refused :
  checks twice = Some [true; true; false; true] /\
  remove_jumps_body L twice = None.
Proof. split; reflexivity. Qed.

(** ** A jump to another label

    One jump goes to a second label, which the removal leaves in.  The
    theorem could be made to cover a jump that stays, and is not: VST
    could not prove the function afterwards in any case. *)
Definition another : statement :=
  Ssequence (Sloop (Sifthenelse one (Sgoto L) (Sgoto M)) Sskip)
            (Ssequence (Slabel M set_x) (Slabel L ret_x)).

Example another_refused :
  checks another = Some [true; true; true; false] /\
  remove_jumps_body L another = None.
Proof. split; reflexivity. Qed.
