(** What a caller reads back after a call that built a table.

    The contract says the memory holds [tabv old t]: the model's table
    [t] laid over what was there, entry by entry, with an entry the
    model did not write left as it was.  These say that every entry a
    decoder reads is one the model wrote, and so is in memory as the
    model has it: each entry of the first table, and each entry of a
    second table that a link of the first points to.

    They are about the list [c] of the contract's postcondition, for a
    call that returned a table.  They leave to a caller the split of the
    array in VST, the arithmetic of addresses and the loads.

    The statements are the collaborator's, from the review of
    2027-01-01.  The proof of [written_in_memory] is shorter here: the
    contract now says itself that the table fits. *)
From Stdlib Require Import List ZArith Bool Lia.
Require Bridge WholeDefs Table Written.
Open Scope Z_scope.

(** An entry the model wrote is in memory as the model has it. *)
Lemma read_entry i t old e :
  (length t <= length old)%nat ->
  nth i t None = Some e ->
  nth_error (Bridge.tabv old t) i = Some (Bridge.entry_val e).
Proof.
  revert t old. induction i; intros [|a t] [|v old] L E;
    simpl in L, E; try discriminate; try lia.
  - inversion E. reflexivity.
  - destruct a; simpl; apply IHi; [lia|assumption|lia|assumption].
Qed.

Section Result.
Variables (ty : Table.codetype) (lens : list nat) (bits : nat)
          (t : Table.table) (r : nat) (old c : list Bridge.centry).
Hypothesis F : Forall (fun l => (l <= 15)%nat) lens.
Hypothesis B : Table.inflate_table ty lens bits = Table.Built t r.
Hypothesis S : WholeDefs.shown (Table.Built t r) old c.

Lemma written_in_memory i :
  nth i t None <> None ->
  exists e, nth i t None = Some e /\
            nth_error c i = Some (Bridge.entry_val e).
Proof.
  pose proof S as Sc. cbn [WholeDefs.shown] in Sc. destruct Sc as [Sc Fits].
  rewrite Zlength_correct in Fits.
  destruct (nth i t None) as [e|] eqn:E; [|contradiction].
  intros _. exists e. split; [reflexivity|].
  rewrite Sc. apply read_entry; [lia|exact E].
Qed.

(** **Every entry of the first table.** *)
Theorem first_read i :
  (i < 2 ^ r)%nat ->
  exists e, nth i t None = Some e /\
            nth_error c i = Some (Bridge.entry_val e).
Proof.
  intro Hi. apply written_in_memory.
  exact (Written.first_table_written ty lens bits t r F B i Hi).
Qed.

(** **Every entry of a second table that a link points to.** *)
Theorem linked_read i op bts off j :
  (i < 2 ^ r)%nat ->
  nth i t None = Some (op, bts, off) ->
  (negb (op =? 0) && (Z.land op 240 =? 0))%bool = true ->
  0 <= j < 2 ^ op ->
  let k := Z.to_nat (off + j) in
  exists e, nth k t None = Some e /\
            nth_error c k = Some (Bridge.entry_val e).
Proof.
  intros Hi E L J. apply written_in_memory.
  exact (Written.second_tables_written ty lens bits t r F B i op bts off j Hi E L J).
Qed.
End Result.
