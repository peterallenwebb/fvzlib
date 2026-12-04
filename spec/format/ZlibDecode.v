(** * The zlib stream: an executable decoder (Layer 1)

    [ZlibStream.v] says which bytes are a zlib stream and what data they
    stand for.  It is a relation and does not compute.  This file is a
    function that takes bytes and computes the data.

    This file is not trusted reading.  What is claimed of a stream is
    stated with the relation.  [ZlibDecodeFacts.v] proves that this
    decoder answers as the relation says.

    It checks the header, gives what follows it to the decoder of
    [DeflateDecode.v], and compares the four bytes after the Deflate
    stream with the Adler-32 of the data.  Like that decoder it takes
    [checks], which fix the reading of Deflate.

    It answers in one of four ways.

    - [Zlib_decoded data used]: the first [used] bytes of the input are a
      zlib stream that stands for [data].
    - [Zlib_invalid]: something in the bytes read is not as the format
      requires.
    - [Zlib_incomplete]: the input ended before the stream did, and
      nothing wrong was found in the bytes that were there.
    - [Needs_dictionary id]: the header names a preset dictionary, with
      the identifier [id].  The decoder goes no further.

    The checksum is computed with [update] of [Adler32.v], which takes one
    step for each byte.  [update_1] of [Adler32Facts.v] proves that it is
    the checksum the relation names.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  ZlibStream.
Import ListNotations.

(** ** The header *)

(** CM is 8, CINFO is at most 7, and the two bytes as one number are a
    multiple of 31. *)
Definition header_ok (cmf flg : Z) : bool :=
  ((cmf mod 16 =? 8) && (cmf / 16 <=? 7) && ((cmf * 256 + flg) mod 31 =? 0))%Z.

(** Bit 5 of FLG: the six low bits are 32 or more. *)
Definition fdict_set (flg : Z) : bool := (32 <=? flg mod 64)%Z.

(** ** The decoder *)

Inductive zlib_outcome : Type :=
| Zlib_decoded (data : list Z) (used : nat)
| Zlib_invalid
| Zlib_incomplete
| Needs_dictionary (id : Z).

(** Decode a zlib stream at the beginning of [bytes], with the checks
    [how] for its compressed data.  [used] is the number of bytes the
    stream takes up: two of the header, those of the Deflate stream, and
    four of the checksum. *)
Definition decode_zlib_as (how : checks) (bytes : list Z) : zlib_outcome :=
  if forallb is_byteb bytes then
    match bytes with
    | cmf :: flg :: rest =>
        if header_ok cmf flg then
          if fdict_set flg then
            if length rest <? 4 then Zlib_incomplete
            else Needs_dictionary (msb_first (firstn 4 rest))
          else
            match inflate_as how rest with
            | Decoded data used =>
                let after := skipn used rest in
                if length after <? 4 then Zlib_incomplete
                else if (msb_first (firstn 4 after) =? update 1 data)%Z
                then Zlib_decoded data (2 + used + 4)
                else Zlib_invalid
            | Invalid => Zlib_invalid
            | Incomplete => Zlib_incomplete
            end
        else Zlib_invalid
    | _ => Zlib_incomplete
    end
  else Zlib_invalid.

(** The decoder for a zlib stream as RFC 1950 and RFC 1951 have it. *)
Definition decode_zlib (bytes : list Z) : zlib_outcome :=
  decode_zlib_as rfc_checks bytes.
