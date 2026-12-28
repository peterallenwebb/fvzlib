(** * Data that may not be kept back: two rules, in draft

    A DRAFT.  Not trusted reading: the owner has not read it in Rocq.
    It is kept apart from [meets] of [InflateStream.v], which is the
    owner's decided text, because the function written out from Rocq
    is not yet proven to meet it.  Until it is, exit criterion 1 of the
    design of Milestone 4 stays open.

    Where it comes from.  A reader with no part in the drafts found on
    2026-12-28 that a decoder could use the bytes of whole blocks, write
    none of their data though it had room, and meet every obligation:
    see [KeptBackPlain.v] of [spikes/dictionary].  The collaborator's
    review of that day proposed rule 25 below, proved that it still let
    by a decoder that keeps back the bytes of a stored block that is
    not yet whole, and proposed rule 26 for that.  The owner decided on
    2026-12-28 that both are to be obligations.

    Both were tried against pristine zlib before they were written
    here: [held.py] of [spikes/dictionary].

    The two rules:

    - 25, whole blocks.  The data of the whole blocks in the bytes used
      is written, or the call filled its room.
    - 26, a stored block so far.  When the bytes used end inside the
      data of a stored block, the bytes of that block that were used
      are written too, or the call filled its room.

    They are said of a call that goes on: one that returns [Z_OK] or
    [Z_BUF_ERROR].  They hold for every flush value.  They say nothing
    of data inside a block with codes that is not whole: there zlib may
    keep back what it has not yet decoded, and how much is not said. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateZlib.
Require Import InflateStream.
Import ListNotations.

(** ** Whole blocks

    [through_block bits before after rest]: the bits begin with one or
    more whole blocks, which with [before] written before them leave
    [after] written; [rest] is the bits after the last of them.  A
    block is followed by another only if it is not marked as the last.

    The bits are all the bits of the bytes used, so that a stored
    block's padding is counted from where the bytes end, as [stored] of
    the trusted text counts it. *)
Inductive through_block
  : list bool -> list Z -> list Z -> list bool -> Prop :=
| cut_here final bt bits before after rest :
    block_body zlib_1_4 bt bits before after rest ->
    through_block (final :: number_bits 2 bt ++ bits) before after rest
| cut_later bt bits before middle rest after tail :
    block_body zlib_1_4 bt bits before middle rest ->
    through_block rest middle after tail ->
    through_block (false :: number_bits 2 bt ++ bits) before after tail.

(** 25.  [H] is what was written before the stream's data: nothing, or
    a dictionary.  [U] is all the Deflate bytes used, this call's among
    them, without the bytes of any header.  [O] is all the data written,
    this call's among it.  For any whole blocks that begin [U], with
    data [D]: what is written and [D] agree as far as both go, and all
    of [D] is written unless the call filled its room. *)
Definition delivered (H U O : list Z) (c : call) (a : answer) : Prop :=
  forall D rest, through_block (bits_of_bytes U) H (H ++ D) rest ->
  firstn (length D) O = firstn (length O) D /\
  (length D <= length O \/ length (written a) = room c).

(** ** A stored block so far

    [stored_so_far bits before after]: the bits are whole blocks, none
    marked as the last, and then a stored block with its two lengths
    and some of its data, but not all.  [after] is [before] with the
    data of the whole blocks and the bytes of the stored block that are
    there.  No bit is missing from any code: the bits end where a byte
    of the stored block's data ends. *)
Inductive stored_so_far : list bool -> list Z -> list Z -> Prop :=
| stored_cut final pad n data before :
    length pad < 8 -> n < 2 ^ 16 -> length data < n -> all_bytes data ->
    stored_so_far
      (final :: number_bits 2 0 ++ pad ++ number_bits 16 n ++
         number_bits 16 (2 ^ 16 - 1 - n) ++ bits_of_bytes data)
      before (before ++ data)
| stored_later bt bits before middle rest after :
    block_body zlib_1_4 bt bits before middle rest ->
    stored_so_far rest middle after ->
    stored_so_far (false :: number_bits 2 bt ++ bits) before after.

(** 26.  As 25, of the data up to the last byte used of a stored block
    that is not whole. *)
Definition stored_delivered (H U O : list Z) (c : call) (a : answer) : Prop :=
  forall D, stored_so_far (bits_of_bytes U) H (H ++ D) ->
  firstn (length D) O = firstn (length O) D /\
  (length D <= length O \/ length (written a) = room c).

(** ** Of a run of calls *)

(** A call that goes on. *)
Definition goes_on (a : answer) : Prop := ret a = Z_OK \/ ret a = Z_BUF_ERROR.

(** The Deflate bytes of what a stream has used.  A zlib stream's
    header is its first two bytes; a header that asks for a dictionary
    is answered [Z_NEED_DICT], and no call after it goes on. *)
Definition deflate_of (k : kind) (U : list Z) : list Z :=
  match k with Zlib_wrapped => skipn 2 U | Raw => U end.

(** [delivers k t]: every call of the run that goes on has kept back
    no data that 25 or 26 says is to be written. *)
Definition delivers (k : kind) (t : list event) : Prop :=
  forall h c a rest, t = h ++ (c, a) :: rest -> goes_on a ->
    delivered [] (deflate_of k (all_used (h ++ [(c, a)])))
      (all_written (h ++ [(c, a)])) c a /\
    stored_delivered [] (deflate_of k (all_used (h ++ [(c, a)])))
      (all_written (h ++ [(c, a)])) c a.

(** ** What this does not say

    - That the function written out from Rocq does this.  It is tried
      against zlib, and against nothing else.
    - Anything of data inside a block with codes that is not whole.
      zlib writes most of it; which bytes it may keep back is not said.
    - Anything of a call that ends the stream or refuses it.  The end
      is in obligations 5 and 16, and a refusal in 6.
    - How far a call reads ahead when it has no room: that is still a
      limit of the text, by the owner's decision of 2026-12-28. *)
