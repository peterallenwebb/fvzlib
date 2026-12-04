(** Assumption audit for the Deflate decoder.

    Every result listed here must be reported as "Closed under the global
    context", meaning it depends on no axiom at all.  The build checks
    this.  See tools/check_assumptions.py. *)

From fvzlib.format Require Import DeflateDecodeFacts DeflateDecodeTests
  DeflateCodeFacts DeflateCodeTests DeflateZlibFacts DeflateZlibTests
  DeflateDecodeComplete.

Print Assumptions DeflateDecodeFacts.inflate_as_decoded.
Print Assumptions DeflateDecodeFacts.rfc_checks_follow.
Print Assumptions DeflateDecodeFacts.inflate_decoded.
Print Assumptions DeflateDecodeFacts.inflate_decoded_all.
Print Assumptions DeflateDecodeFacts.inflate_used.
Print Assumptions DeflateDecodeFacts.blocks_frame.
Print Assumptions DeflateDecodeTests.zlib_text.
Print Assumptions DeflateDecodeTests.zlib_skewed.
Print Assumptions DeflateDecodeTests.beginnings_of_text.
Print Assumptions DeflateZlibFacts.zlib_checks_follow.
Print Assumptions DeflateZlibFacts.zlib_inflate_decoded.
Print Assumptions DeflateZlibFacts.zlib_inflate_decoded_all.
Print Assumptions DeflateZlibFacts.literal_codes_differ.
Print Assumptions DeflateZlibFacts.distance_codes_differ.
Print Assumptions DeflateZlibFacts.most_distance_codes_differ.
Print Assumptions DeflateZlibFacts.length_values_differ.
Print Assumptions DeflateZlibFacts.deflate_as_more.
Print Assumptions DeflateZlibFacts.common_is_both.
Print Assumptions DeflateZlibTests.zlib_reads_text.
Print Assumptions DeflateZlibTests.zlib_takes_284_for_258.
Print Assumptions DeflateZlibTests.zlib_takes_end_only.
Print Assumptions DeflateZlibTests.zlib_takes_two_zero_distances.
Print Assumptions DeflateZlibTests.rfc_takes_31_distance_codes.
Print Assumptions DeflateZlibTests.rfc_takes_32_distance_codes.
Print Assumptions DeflateCodeFacts.code_value_bound.
Print Assumptions DeflateCodeFacts.range_before.
Print Assumptions DeflateCodeFacts.prefix_free.
Print Assumptions DeflateCodeFacts.code_injective.
Print Assumptions DeflateCodeFacts.next_symbol_unique.
Print Assumptions DeflateCodeFacts.rfc_codes_fit.
Print Assumptions DeflateCodeFacts.zlib_codes_fit.
Print Assumptions DeflateCodeTests.fixed_litlen_from_theorem.
Print Assumptions DeflateDecodeComplete.read_number_complete.
Print Assumptions DeflateDecodeComplete.read_numbers_complete.
Print Assumptions DeflateDecodeComplete.read_symbol_complete.
Print Assumptions DeflateDecodeComplete.length_table_rows.
Print Assumptions DeflateDecodeComplete.distance_table_rows.
Print Assumptions DeflateDecodeComplete.zlib_length_table_rows.
Print Assumptions DeflateDecodeComplete.read_table_complete.
Print Assumptions DeflateDecodeComplete.decode_stored_complete.
Print Assumptions DeflateDecodeComplete.rfc_checks_cover.
Print Assumptions DeflateDecodeComplete.zlib_checks_cover.
