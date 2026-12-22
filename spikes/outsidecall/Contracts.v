(** * The small program: contracts, and the proofs of its functions

    [outside.c] calls [memcpy], which is not in it.  This file gives each
    function a contract and proves [main] and [refused] against the list
    of them.

    - [memcpy_spec] is the contract of [spikes/storedcopy], which the
      contracts for [inflate] take as given.  Nothing here proves that
      [memcpy] meets it.
    - [never_spec] and [refused_spec] can never be used: each asks for
      what is false.  They are for functions no path reaches.
    - [body_main] is proven from [memcpy_spec].  The branch that calls
      the two other functions is shown not to be taken, and that is known
      only from what the contract says [memcpy] does.
    - [body_refused] is proven although VST refuses to start on the
      function, which copies a structure.  From a precondition that is
      false nothing has to be shown about the body.

    These are statements in VST's logic about one function at a time.
    What can be made of them for the whole program is in [Null.v] and
    [Assumed.v]. *)

Require Import VST.floyd.proofauto.
Require Import outside_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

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

(** A contract that can never be used. *)
Definition never_spec : ident * funspec :=
 DECLARE _never
  WITH u : unit
  PRE [ tint ]
    PROP (False) PARAMS () SEP ()
  POST [ tint ]
    PROP (False) RETURN () SEP ().

Definition refused_spec : ident * funspec :=
 DECLARE _refused
  WITH u : unit
  PRE [ tptr (Tstruct _pair noattr), tptr (Tstruct _pair noattr) ]
    PROP (False) PARAMS () SEP ()
  POST [ tint ]
    PROP () RETURN () SEP ().

Definition main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library prog [memcpy_spec; never_spec; refused_spec; main_spec]).

(** The four bytes [main] writes. *)
Definition four : list int := map Int.repr [1; 2; 3; 4].

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  do 4 forward.
  match goal with
  | |- context [data_at Tsh (tarray tuchar 4) ?c v_src] =>
      replace c with (map Vint four) by reflexivity
  end.
  forward_call (Tsh, Tsh, v_dst, v_src, 4, four).
  unfold four. simpl map.
  forward.
  forward_if.
  - (* the branch that calls the two functions: not taken *)
    discriminate.
  - forward.
    cancel.
Qed.

(** VST's start refuses [refused]: its body copies a structure. *)
Goal semax_body Vprog Gprog f_refused refused_spec.
Proof. Fail start_function. Abort.

(** Its contract is proven all the same, with no step taken in the body:
    the precondition is false. *)
Lemma body_refused : semax_body Vprog Gprog f_refused refused_spec.
Proof.
  split3; [reflexivity | reflexivity |].
  intros Espec ts x.
  eapply semax_pre; [| apply semax_ff].
  intro rho. unfold close_precondition, PROPx. simpl. normalize.
Qed.
