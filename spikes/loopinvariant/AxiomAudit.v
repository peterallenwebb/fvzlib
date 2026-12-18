(** What the result of this spike rests on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    The contract for [memcpy] is not an axiom and is not printed here:
    see [Memcpy.v] of [spikes/storedcopy]. *)

Require ByInvariant.

Print Assumptions ByInvariant.body_inflate_stored_copy_by_invariant.
