(** Assumption audit for the zlib stream and its decoder.

    Every result listed here must be reported as "Closed under the global
    context", meaning it depends on no axiom at all.  The build checks
    this.  See tools/check_assumptions.py. *)

From fvzlib.format Require Import ZlibDecodeFacts ZlibStreamFacts ZlibTests.

Print Assumptions ZlibDecodeFacts.is_cmf_iff.
Print Assumptions ZlibDecodeFacts.is_flg_iff.
Print Assumptions ZlibDecodeFacts.header_ok_iff.
Print Assumptions ZlibDecodeFacts.decode_zlib_as_decoded.
Print Assumptions ZlibDecodeFacts.decode_zlib_as_complete.
Print Assumptions ZlibDecodeFacts.decode_zlib_as_exactly.
Print Assumptions ZlibDecodeFacts.zlib_stream_as_unique.
Print Assumptions ZlibDecodeFacts.decode_zlib_as_dictionary.
Print Assumptions ZlibDecodeFacts.decode_zlib_as_kept.
Print Assumptions ZlibDecodeFacts.invalid_begins_no_zlib_stream_as.
Print Assumptions ZlibDecodeFacts.zlib_stream_beginning_incomplete_as.
Print Assumptions ZlibDecodeFacts.bad_header_invalid.
Print Assumptions ZlibDecodeFacts.cm_not_8_invalid.
Print Assumptions ZlibDecodeFacts.wrong_check_invalid.
Print Assumptions ZlibDecodeFacts.flevel_not_needed.
Print Assumptions ZlibDecodeFacts.decode_zlib_exactly.
Print Assumptions ZlibDecodeFacts.decode_zlib_exactly_all.
Print Assumptions ZlibDecodeFacts.decode_zlib_dictionary.
Print Assumptions ZlibDecodeFacts.zlib_stream_unique.
Print Assumptions ZlibDecodeFacts.decode_zlib_kept.
Print Assumptions ZlibDecodeFacts.invalid_begins_no_zlib_stream.
Print Assumptions ZlibDecodeFacts.zlib_stream_beginning_incomplete.
Print Assumptions ZlibDecodeFacts.decode_zlib_1_4_exactly.
Print Assumptions ZlibDecodeFacts.decode_zlib_1_4_exactly_all.
Print Assumptions ZlibDecodeFacts.zlib_1_4_stream_unique.
Print Assumptions ZlibDecodeFacts.invalid_begins_no_zlib_1_4_stream.
Print Assumptions ZlibDecodeFacts.zlib_1_4_stream_beginning_incomplete.
Print Assumptions ZlibDecodeFacts.zlib_stream_as_more.
Print Assumptions ZlibStreamFacts.zlib_stream_both_is_common.
Print Assumptions ZlibStreamFacts.zlib_stream_common_exactly_both.
Print Assumptions ZlibTests.header_default.
Print Assumptions ZlibTests.no_header_cm_15.
Print Assumptions ZlibTests.stream_of_hello.
Print Assumptions ZlibTests.stream_of_text.
Print Assumptions ZlibTests.common_takes_hello.
Print Assumptions ZlibTests.common_takes_one_distance_code.
Print Assumptions ZlibTests.common_has_no_31_distance_codes.
Print Assumptions ZlibTests.distance_beyond_the_header_window.
Print Assumptions ZlibTests.one_byte_fastest.
Print Assumptions ZlibTests.names_dictionary_16909060.
Print Assumptions ZlibTests.nothing_begins_with_wrong_check.
Print Assumptions ZlibTests.text_cut_anywhere.
Print Assumptions ZlibTests.zlib_1_4_takes_284_for_258.
Print Assumptions ZlibTests.rfc_has_no_284_for_258.
Print Assumptions ZlibTests.zlib_1_4_has_no_31_distance_codes.
