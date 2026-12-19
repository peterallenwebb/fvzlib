(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    The contract for [memcpy] is not an axiom and is not printed here:
    see [Memcpy.v] of [spikes/storedcopy]. *)

Require Blocks StoredBlocks.

Print Assumptions Blocks.stored_blocks_at.
Print Assumptions Blocks.lens_of_facts.
Print Assumptions Blocks.header_byte_at.
Print Assumptions Blocks.length_byte_at.
Print Assumptions Blocks.input_split3.
Print Assumptions Blocks.output_split3.
Print Assumptions Blocks.output_joined3.
Print Assumptions Blocks.at_block.
Print Assumptions Blocks.one_block.
Print Assumptions Blocks.two_blocks.
Print Assumptions StoredBlocks.body_inflate_stored_blocks.
