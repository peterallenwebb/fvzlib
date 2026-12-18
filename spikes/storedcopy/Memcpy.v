(** * A contract for [memcpy], which is assumed

    In this build [zmemcpy] is [memcpy], a function from outside zlib.
    The contract below has the shape of the one VST's examples give it,
    and was written here: [n] bytes that can be read at [q], and [n]
    bytes that can be written at [p]; after the call the bytes at [p]
    are those at [q], which are unchanged, and the answer is [p].  The
    two pieces of memory are apart, since they are held separately and
    one can be written.

    **Nothing proves that [memcpy] meets this contract.**  It is not an
    axiom of Rocq, and [Print Assumptions] does not show it: it is one
    of the contracts in [Gprog_copy], against which the contract for
    [inflate] is proven.  What is proven is: if [memcpy] does this, then
    [inflate] does that.

    The contract asks more than [memcpy] needs.  The length is kept to
    32 bits, and the source bytes have to be defined. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts.
Require Import inflate_clight.

Definition memcpy_spec : ident * funspec :=
 DECLARE _memcpy
  WITH shq : share, shp : share, p : val, q : val, n : Z, contents : list int
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (readable_share shq; writable_share shp; 0 <= n <= Int.max_unsigned)
    PARAMS (p; q; Vlong (Int64.repr n))
    SEP (data_at shq (tarray tuchar n) (map Vint contents) q;
         data_at_ shp (tarray tuchar n) p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at shq (tarray tuchar n) (map Vint contents) q;
         data_at shp (tarray tuchar n) (map Vint contents) p).

(** The contracts the proof of [inflate] may use for the functions it
    calls: the one for [inflateStateCheck], which is proven in
    [spikes/inflatestep], and the one for [memcpy], which is not. *)
Definition Gprog_copy : funspecs := [inflateStateCheck_spec; memcpy_spec].
