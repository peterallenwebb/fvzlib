(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require HeaderLink StoredBlock.

Print Assumptions HeaderLink.all_agree.
Print Assumptions HeaderLink.header_in_words.
Print Assumptions HeaderLink.header_has_words.
Print Assumptions HeaderLink.first_block_stored.
Print Assumptions StoredBlock.stored_block_sub.
Print Assumptions StoredBlock.body_inflate_stored_block.
