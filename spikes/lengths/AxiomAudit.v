(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require LengthBytes StoredLengths.

Print Assumptions LengthBytes.pulled_next.
Print Assumptions LengthBytes.len_byte.
Print Assumptions LengthBytes.content_at.
Print Assumptions LengthBytes.complement.
Print Assumptions LengthBytes.low_16.
Print Assumptions LengthBytes.high_16.
Print Assumptions LengthBytes.and64_repr.
Print Assumptions LengthBytes.xor64_repr.
Print Assumptions LengthBytes.lengths_agree.
Print Assumptions LengthBytes.length_low.
Print Assumptions StoredLengths.body_inflate_lengths.
