(** Assumption audit for the specification of uncompress and uncompress2.

    Every result listed here must be reported as "Closed under the global
    context", meaning it depends on no axiom at all.  The build checks
    this.  See tools/check_assumptions.py. *)

From fvzlib.api Require Import UncompressFacts UncompressTests.

Print Assumptions UncompressFacts.begins_with_decoded.
Print Assumptions UncompressFacts.begins_with_unique.
Print Assumptions UncompressFacts.stream_or_none.
Print Assumptions UncompressFacts.uncompress2_reference_meets_spec.
Print Assumptions UncompressFacts.uncompress_reference_meets_spec.
Print Assumptions UncompressFacts.uncompress2_reference_no_mem_error.
Print Assumptions UncompressFacts.mem_error_meets_spec.
Print Assumptions UncompressFacts.uncompress_ok.
Print Assumptions UncompressFacts.uncompress2_ok.
Print Assumptions UncompressFacts.uncompress_data_error.
Print Assumptions UncompressFacts.uncompress_buf_error.
Print Assumptions UncompressFacts.uncompress_codes.
Print Assumptions UncompressFacts.uncompress2_stream_fits.
Print Assumptions UncompressFacts.uncompress_stream_no_room.
Print Assumptions UncompressFacts.uncompress_no_stream.
Print Assumptions UncompressFacts.uncompress2_spec_deterministic.
Print Assumptions UncompressFacts.same_iff.
Print Assumptions UncompressFacts.uncompress2_check_iff.
Print Assumptions UncompressFacts.common_begins_with.
Print Assumptions UncompressFacts.uncompress_takes_common.
Print Assumptions UncompressTests.hello_begins_with_a_stream.
Print Assumptions UncompressTests.room_for_the_data.
Print Assumptions UncompressTests.one_byte_too_little_room.
Print Assumptions UncompressTests.every_call_decodes_hello.
Print Assumptions UncompressTests.no_call_decodes_a_cut_stream.
Print Assumptions UncompressTests.zlib_only_stream_is_decoded.
Print Assumptions UncompressTests.rfc_only_stream_is_not_decoded.
