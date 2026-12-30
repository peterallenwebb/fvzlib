(** The table against the specification's code, as a check to be run. *)
From Stdlib Require Import List ZArith Bool Arith.
From fvzlib.format Require Import Deflate DeflateDecode.
Require Import Table.
Import ListNotations.
Open Scope Z_scope.

Inductive verdict : Type :=
| Same_symbol      (* the specification reads a symbol; the table gives its entry and takes its bits *)
| Same_short       (* both want more bits *)
| Bad_marked       (* the specification says bad; the table gives the invalid marker *)
| Bad_wants_more   (* the specification says bad; zlib would pull another byte first *)
| Differ
| Not_written.     (* the lookup came to an entry no one wrote *)

Definition verdict_of (ty : codetype) (lens : list nat) (t : table)
    (root : nat) (bits : list bool) : verdict :=
  match read_symbol (code_table lens) bits, look t root bits with
  | _, Unwritten => Not_written
  | Ok (s, rest), Found (op, b, val) taken rest' =>
      match entry_for ty s 0 with
      | (op', _, val') =>
          if (op =? op') && (val =? val')
             && (length rest =? length rest')%nat then Same_symbol
          else Differ
      end
  | Short, More => Same_short
  | Bad, Found (op, b, val) _ _ =>
      if (op =? 64) && (val =? 0) then Bad_marked else Differ
  | Bad, More => Bad_wants_more
  | _, _ => Differ
  end.

(** Every code of the specification's table, followed by [tail]: how
    many the lookup does not give the entry of, with exactly the code's
    bits taken. *)
Definition codes_wrong (ty : codetype) (lens : list nat) (t : table)
    (root : nat) (tail : list bool) : nat :=
  length (filter
    (fun e : nat * option (list bool) =>
       match snd e with
       | None => false
       | Some c =>
           match look t root (c ++ tail) with
           | Found (op, b, val) taken _ =>
               match entry_for ty (fst e) 0 with
               | (op', _, val') =>
                   negb ((op =? op') && (val =? val')
                         && (taken =? length c)%nat)
               end
           | _ => true
           end
       end)
    (code_table lens)).

(** The places of a table that no one wrote. *)
Definition unwritten (t : table) : nat :=
  length (filter (fun e : option entry =>
                    match e with None => true | Some _ => false end) t).

(** What the specification's checks say of the lengths. *)
Definition spec_full (lens : list nat) : bool := fullb 15 lens.
Definition spec_single (lens : list nat) : bool := single_codeb lens.
