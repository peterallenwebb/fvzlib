(** * What one call of an outside function can bring in

    CompCert asks ten properties of the relation of every outside
    function.  Two of them are that the memory after a call is fixed by
    the call's trace, and that the trace has one event at most.  So a
    call brings in from outside no more than the one value its event
    carries.

    This is why [input.c] reads a byte a call, in a loop: an outside
    function that fills a buffer with bytes from outside in one call
    has no relation with the ten properties, unless the bytes fit in
    one value.  The file needs CompCert only. *)

From compcert Require Import Coqlib AST Values Memory Events Globalenvs.

(** For any relation with the ten properties: two results of the same
    call from the same memory that leave different memories have traces
    of one event each, and the two events differ only in the one value
    that the event carries as its result. *)
Lemma one_value_per_call sem sg :
  extcall_properties sem sg ->
  forall ge args m t1 v1 m1 t2 v2 m2,
    sem ge args m t1 v1 m1 -> sem ge args m t2 v2 m2 -> m1 <> m2 ->
    (exists id a r1 r2, r1 <> r2 /\ eventval_type r1 = eventval_type r2 /\
       t1 = Event_syscall id a r1 :: nil /\ t2 = Event_syscall id a r2 :: nil) \/
    (exists chunk id o r1 r2, r1 <> r2 /\ eventval_type r1 = eventval_type r2 /\
       t1 = Event_vload chunk id o r1 :: nil /\ t2 = Event_vload chunk id o r2 :: nil).
Proof.
  intros OK ge args m t1 v1 m1 t2 v2 m2 S1 S2 N.
  destruct (ec_determ OK _ _ _ _ _ _ _ _ _ S1 S2) as (MT & Eq).
  inversion MT as [| id a r1 r2 V1 V2 Ty | chunk id o r1 r2 V1 V2 Ty | |]; subst;
    try (exfalso; apply N; apply Eq; reflexivity).
  - left. exists id, a, r1, r2. repeat split; auto.
    intros ->. apply N. apply Eq. reflexivity.
  - right. exists chunk, id, o, r1, r2. repeat split; auto.
    intros ->. apply N. apply Eq. reflexivity.
Qed.
