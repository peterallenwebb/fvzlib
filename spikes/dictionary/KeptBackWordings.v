(** * Two wordings of a rule that are false of zlib

    For the open finding of [DKeptBack.v]: nothing says that a call
    which has used whole blocks writes their data when there is room.
    A rule that says it has to be one that zlib meets for every stream.
    Two short wordings are not.  Each is shown by a stream made by hand;
    [wordings.py] makes the same bytes and runs them on zlib.

    1. **"The bytes used, with an empty last stored block after them,
       are a whole stream; so its data is written."**  The 23 bytes of
       [used1] are an empty block of fixed codes, not the last, and the
       head of a last block with codes of its own.  In those codes the
       five bytes of an empty last stored block read as the literal [b],
       twenty-two of [a], and the end.  So the 28 bytes are a whole
       stream for 23 bytes of data, by the trusted text:
       [one_is_whole].  And zlib, having used the 23 bytes with room,
       has written nothing, rightly: none of the data is in them.

    2. **"Whatever the bytes used settle is written."**  The 14 bytes
       of [used2] are the head of a last block with codes of its own,
       seven literals [a], and a length of three.  The distance code
       has one code, so the bit that follows is forced, and the eighth
       byte of the data is [a] in every stream that begins with these
       bytes.  zlib, having used the 14 bytes with room, has written
       seven bytes: it waits for the bit.  That the stream with its
       last byte is a stream: [two_is_whole].  That the eighth byte is
       settled is tried on zlib with each of the 256 bytes that can
       follow, and is not proven here.

    A rule of blocks that are whole, said with a relation for blocks
    that are not the last, is refused by neither.  It is not written. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
Require Import InflateStream InflateLoop CaseFacts Cases.
Import ListNotations.

(** 1.  Twenty-three bytes: an empty block of fixed codes, not the last,
    and the head of a last block with codes of its own. *)
Definition used1 : list Z :=
  [2; 20; 128; 71; 11; 146; 36; 73; 146; 36; 249; 173; 128; 196; 162; 230;
   145; 213; 179; 247; 255; 111; 7]%Z.
Definition empty_last_stored : list Z := [1; 0; 0; 255; 255]%Z.
Definition data1 : list Z := 98%Z :: repeat 97%Z 22.

(** With an empty last stored block after them they are a whole stream,
    by the trusted text, and it stands for 23 bytes of data. *)
Lemma one_is_whole : zlib_deflate (used1 ++ empty_last_stored) data1.
Proof. apply (decoded_is_whole Raw); [bytes | vm_compute; reflexivity]. Qed.

(** And the bytes used alone are no whole stream. *)
Lemma one_used_is_not_whole : forall d, ~ zlib_deflate used1 d.
Proof.
  intros d H. apply (whole_is_decoded Raw) in H. vm_compute in H. discriminate H.
Qed.

(** 2.  Fourteen bytes: a last block with codes of its own, seven
    literals [a], and a length of three.  The distance code has one
    code. *)
Definition used2 : list Z :=
  [13; 192; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 192]%Z.
Lemma two_is_whole : zlib_deflate (used2 ++ [2]%Z) (repeat 97%Z 10).
Proof. apply (decoded_is_whole Raw); [bytes | vm_compute; reflexivity]. Qed.

