(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    The contract for [memcpy] is not an axiom and is not printed here:
    see [Memcpy.v] of [spikes/storedcopy]. *)

Require BlocksStream WholeBlocks.

Print Assumptions BlocksStream.block_bits.
Print Assumptions BlocksStream.blocks_of_stored.
Print Assumptions BlocksStream.stored_blocks_stream.
Print Assumptions BlocksStream.stored_blocks_are_streams.
Print Assumptions BlocksStream.one_block_is_a_stream.
Print Assumptions BlocksStream.two_blocks_are_a_stream.
Print Assumptions WholeBlocks.stream_stands_for.
Print Assumptions WholeBlocks.blocks_stream_sub.
Print Assumptions WholeBlocks.body_inflate_blocks_stream.
