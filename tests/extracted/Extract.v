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

    Four more things are written out, for [tools/campaign.py] only.  The
    two readings of Deflate differ in four fields.  Each of [only_r1a],
    [only_r1b], [only_r2] and [only_r4] is the checks of the RFC's
    reading with one field taken from zlib's.  When zlib and the RFC's
    reading differ on an input, the campaign runs the decoder with each of
    these to say which known difference accounts for it.  Nothing in the
    build runs them, and no check ties them to Rocq.

    [tools/extracted.py] compiles this file in a directory under [build/],
    where the OCaml files are written. *)

From Corelib Require Extraction.
From fvzlib.format Require Import DeflateDecode DeflateZlibFacts ZlibDecode
  ZlibDecodeFacts.

(** Reading note R1a: a literal and length code that is one code of one
    bit. *)
Definition only_r1a : checks :=
  {| check_literal_code := check_literal_code zlib_checks;
     check_distance_code := check_distance_code rfc_checks;
     distance_code_limit := distance_code_limit rfc_checks;
     length_rows := length_rows rfc_checks |}.

(** R1b: more than one distance code length, all of them zero. *)
Definition only_r1b : checks :=
  {| check_literal_code := check_literal_code rfc_checks;
     check_distance_code := check_distance_code zlib_checks;
     distance_code_limit := distance_code_limit rfc_checks;
     length_rows := length_rows rfc_checks |}.

(** R2: at most 30 distance codes. *)
Definition only_r2 : checks :=
  {| check_literal_code := check_literal_code rfc_checks;
     check_distance_code := check_distance_code rfc_checks;
     distance_code_limit := distance_code_limit zlib_checks;
     length_rows := length_rows rfc_checks |}.

(** R4: length code 284 with all its extra bits set. *)
Definition only_r4 : checks :=
  {| check_literal_code := check_literal_code rfc_checks;
     check_distance_code := check_distance_code rfc_checks;
     distance_code_limit := distance_code_limit rfc_checks;
     length_rows := length_rows zlib_checks |}.

Extraction Language OCaml.
Set Extraction Output Directory ".".

Extraction "decoders.ml" inflate zlib_inflate decode_zlib decode_zlib_1_4
  only_r1a only_r1b only_r2 only_r4.
