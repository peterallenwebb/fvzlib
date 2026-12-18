(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    The contract for [memcpy] is not an axiom and is not printed here:
    see [Memcpy.v] of [spikes/storedcopy]. *)

Require StoredStream WholeStream.

Print Assumptions StoredStream.two_bytes_number.
Print Assumptions StoredStream.blocks_last_stored.
Print Assumptions StoredStream.stored_stream_bytes.
Print Assumptions StoredStream.number_two_bytes.
Print Assumptions StoredStream.bytes_stored_stream.
Print Assumptions WholeStream.copy_streams_are_streams.
Print Assumptions WholeStream.stored_stream_sub.
Print Assumptions WholeStream.body_inflate_stored_stream.
