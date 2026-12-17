(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Bits StoredHeaders.

Print Assumptions Bits.shiftr_bounds.
Print Assumptions Bits.land_1_bounds.
Print Assumptions Bits.byte_gone.
Print Assumptions Bits.byte_pulled.
Print Assumptions Bits.bits_shifted.
Print Assumptions Bits.low_bits.
Print Assumptions Bits.sixty_four_headers.
Print Assumptions StoredHeaders.body_inflate_stored_any.
