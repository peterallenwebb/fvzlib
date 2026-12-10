(** * The zlib stream: format specification (Layer 1)

    Source: RFC 1950, "ZLIB Compressed Data Format Specification version
    3.3", section 2.

    This file is trusted reading.  It contains definitions only.  It says
    which sequences of bytes are a zlib stream, and what data each one
    stands for.  It does not say how to decode one.  [zlib_stream], near
    the end, is the definition the rest lead up to.

    A zlib stream is a header of two bytes, a Deflate stream, and the
    Adler-32 checksum of the data.  The Deflate stream is that of
    [Deflate.v] and the checksum that of [Adler32.v].  This file adds the
    header, the order of the checksum's bytes, and how the three are put
    together.

    The definitions come in the order of the RFC, and each quotes the
    sentence it formalizes.

    The relation of [Deflate.v] takes a [reading].  So does this one, and
    passes it on.  The header and the checksum are read in one way only.

    Reading note Z1 of [docs/design/deflate-reading-notes.md]: the header
    names a window size.  Nothing here uses it to limit the distances in
    the compressed data.  The RFC does not say that it does, and zlib 1.4
    as built does not check it.  This was decided on 2026-12-04, and may
    be decided otherwise when windows smaller than 32K are specified.

    Not covered: preset dictionaries.  A header that names one is
    recognized, by [names_dictionary], and what the stream after it
    stands for is not defined.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Numbers of more than one byte (section 2.1)

    "All multi-byte numbers in the format described here are stored with
    the MOST-significant byte first (at the lower memory address)."

    The number that the bytes stand for.  This is the opposite order to
    that of RFC 1951. *)
Definition msb_first (bytes : list Z) : Z :=
  fold_left (fun number byte => number * 256 + byte) bytes 0.

(** ** The header (section 2.2)

    "In the diagrams below, we number the bits of a byte so that bit 0 is
    the least-significant bit".  This is the numbering of RFC 1951, and
    [bits_of_byte] of [Deflate.v] gives the bits of a byte in that order,
    bit 0 first. *)

(** "CMF (Compression Method and flags)  This byte is divided into a 4-bit
    compression method and a 4-bit information field depending on the
    compression method.

<<
            bits 0 to 3  CM     Compression method
            bits 4 to 7  CINFO  Compression info
>>
    " *)
Definition is_cmf (cmf : Z) (cm cinfo : nat) : Prop :=
  (cm < 2 ^ 4)%nat /\ (cinfo < 2 ^ 4)%nat /\
  bits_of_byte cmf = number_bits 4 cm ++ number_bits 4 cinfo.

(** "FLG (FLaGs)  This flag byte is divided as follows:

<<
            bits 0 to 4  FCHECK  (check bits for CMF and FLG)
            bit  5       FDICT   (preset dictionary)
            bits 6 to 7  FLEVEL  (compression level)
>>
    " *)
Definition is_flg (flg : Z) (fcheck : nat) (fdict : bool) (flevel : nat)
  : Prop :=
  (fcheck < 2 ^ 5)%nat /\ (flevel < 2 ^ 2)%nat /\
  bits_of_byte flg = number_bits 5 fcheck ++ [fdict] ++ number_bits 2 flevel.

(** [zlib_header cmf flg fdict]: the two bytes are the header of a zlib
    stream, and its FDICT flag is [fdict].

    "CM = 8 denotes the "deflate" compression method with a window size up
    to 32K."  "CM = 15 is reserved."  Section 2.3 says that "only the
    value 8 is permitted in this version", so only 8 makes a header.

    "For CM = 8, CINFO is the base-2 logarithm of the LZ77 window size,
    minus eight (CINFO=7 indicates a 32K window size).  Values of CINFO
    above 7 are not allowed in this version of the specification."

    "The FCHECK value must be such that CMF and FLG, when viewed as a
    16-bit unsigned integer stored in MSB order (CMF*256 + FLG), is a
    multiple of 31."

    FLEVEL: "The information in FLEVEL is not needed for decompression".
    It is read and nothing is asked of it. *)
Definition zlib_header (cmf flg : Z) (fdict : bool) : Prop :=
  is_byte cmf /\ is_byte flg /\
  exists cinfo fcheck flevel : nat,
    is_cmf cmf 8 cinfo /\
    (cinfo <= 7)%nat /\
    is_flg flg fcheck fdict flevel /\
    (31 | msb_first [cmf; flg]).

(** ** The stream (section 2.2)

    "A zlib stream has the following structure:

<<
           0   1
         +---+---+
         |CMF|FLG|   (more-->)
         +---+---+

      (if FLG.FDICT set)

           0   1   2   3
         +---+---+---+---+
         |     DICTID    |   (more-->)
         +---+---+---+---+

         +=====================+---+---+---+---+
         |...compressed data...|    ADLER32    |
         +=====================+---+---+---+---+
>>
    "

    "For compression method 8, the compressed data is stored in the
    deflate compressed data format".

    "ADLER32 (Adler-32 checksum)  This contains a checksum value of the
    uncompressed data (excluding any dictionary data) computed according
    to Adler-32 algorithm."  "The Adler-32 checksum is stored as
    s2*65536 + s1 in most-significant-byte first (network) order."

    "Any data which may appear after ADLER32 are not part of the zlib
    stream."  So the stream ends with the fourth byte of the checksum.

    [zlib_stream_as r bytes data]: the bytes are a zlib stream with no
    preset dictionary, its compressed data is a Deflate stream under the
    reading [r], and it stands for [data]. *)
Definition zlib_stream_as (r : reading) (bytes data : list Z) : Prop :=
  exists (cmf flg : Z) (compressed trailer : list Z),
    bytes = [cmf; flg] ++ compressed ++ trailer /\
    zlib_header cmf flg false /\
    deflate_as r compressed data /\
    all_bytes trailer /\
    length trailer = 4%nat /\
    msb_first trailer = adler32 data.

(** [zlib_stream bytes data]: the bytes are a zlib stream as RFC 1950 and
    RFC 1951 have it, with no preset dictionary, and it stands for [data]. *)
Definition zlib_stream (bytes data : list Z) : Prop :=
  zlib_stream_as rfc_1951 bytes data.

(** ** A header that names a preset dictionary

    "FDICT (Preset dictionary)  If FDICT is set, a DICT dictionary
    identifier is present immediately after the FLG byte."

    [names_dictionary bytes id]: the bytes begin with the header of a zlib
    stream that has FDICT set, and the identifier after it is [id].
    Nothing is said of the bytes after the identifier. *)
Definition names_dictionary (bytes : list Z) (id : Z) : Prop :=
  exists (cmf flg : Z) (dictid rest : list Z),
    bytes = [cmf; flg] ++ dictid ++ rest /\
    zlib_header cmf flg true /\
    all_bytes dictid /\
    length dictid = 4%nat /\
    msb_first dictid = id.

(** ** What zlib 1.4 takes for a zlib stream

    The source of this definition is not a document.  It is zlib's code
    as read, [inflate.c] of the pinned release, in its default
    configuration and with the window of 32K that [inflateInit] and
    [uncompress] use.

    As read, zlib makes the checks of the header and of the checksum that
    the RFC asks for, and no other.  So what it takes differs from
    [zlib_stream] only in the compressed data, where it follows its own
    reading of Deflate, [zlib_1_4] of [DeflateZlib.v].  That is evidence
    from reading.  It is not a proof, which would have to be about zlib's
    C. *)
Definition zlib_1_4_stream (bytes data : list Z) : Prop :=
  zlib_stream_as zlib_1_4 bytes data.
