(** * The reference decoders, extracted to OCaml

    This file is test code.  It is not part of any layer and nothing is
    proven from it.

    It has Rocq write out, as an OCaml program, the four decoders:

    - [inflate], Deflate as RFC 1951 has it;
    - [zlib_inflate], Deflate as zlib 1.4 reads it;
    - [decode_zlib], the zlib stream as the RFCs have it;
    - [decode_zlib_1_4], the zlib stream as zlib 1.4 reads it.

    The program is for running the decoders on many inputs.  Inside Rocq
    a decoder takes about a tenth of a second for an input.

    Extraction is trusted for this, and for nothing else.  No theorem is
    about the OCaml program.  What it prints is evidence about the
    decoders only so far as the program does what the Rocq functions do.
    [tools/extracted.py] says how that is tied down: for every input of
    the fixed set, Rocq's kernel checks that the Rocq decoder answers
    exactly what the program printed.

    Nothing is mapped to a type of OCaml.  Numbers, lists and booleans are
    extracted as the data types Rocq defines, so that nothing is trusted
    beyond extraction itself.  [driver.ml] converts at the edges.

    [tools/extracted.py] compiles this file in a directory under [build/],
    where the OCaml files are written. *)

From Corelib Require Extraction.
From fvzlib.format Require Import DeflateDecode DeflateZlibFacts ZlibDecode
  ZlibDecodeFacts.

Extraction Language OCaml.
Set Extraction Output Directory ".".

Extraction "decoders.ml" inflate zlib_inflate decode_zlib decode_zlib_1_4.
