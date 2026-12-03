(** Assumption audit for the Deflate decoder.

    Every result listed here must be reported as "Closed under the global
    context", meaning it depends on no axiom at all.  The build checks
    this.  See tools/check_assumptions.py. *)

From fvzlib.format Require Import DeflateDecodeFacts DeflateDecodeTests.

Print Assumptions DeflateDecodeFacts.inflate_decoded.
Print Assumptions DeflateDecodeFacts.inflate_decoded_all.
Print Assumptions DeflateDecodeFacts.inflate_used.
Print Assumptions DeflateDecodeFacts.blocks_frame.
Print Assumptions DeflateDecodeTests.zlib_text.
Print Assumptions DeflateDecodeTests.zlib_skewed.
Print Assumptions DeflateDecodeTests.beginnings_of_text.
