(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    The contract for [memcpy] is not an axiom and is not printed here:
    see [Memcpy.v]. *)

Require Arrays StoredCopy.

Print Assumptions Arrays.place_of.
Print Assumptions Arrays.input_split.
Print Assumptions Arrays.output_split.
Print Assumptions Arrays.output_joined.
Print Assumptions Arrays.bytes_next.
Print Assumptions StoredCopy.body_inflate_stored_copy.
