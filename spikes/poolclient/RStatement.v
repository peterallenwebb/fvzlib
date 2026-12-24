(** * zlib's reporting client over the pool: every contract of the
      program

    The program is [client.c]: zlib's [inflate.c] and [zutil.c] as
    zlib ships them, the pool ([pool.h], [poolstd.h]: ours), and a
    [main] that inflates one stored block and calls [report].

    The contracts for [report] and [main] are here.  The others are
    named in [Gr] and stated where they are proven. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Reach.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require prog_clight PoolSize PoolContracts MallocStd.
Require Import InitContracts.
From fvzlib.proofs.lib Require Import OutsideSound.
Require ClientReach.
From fvzlib.proofs.lib Require Declared.
Require Import AllocAPI.
Require Import ZClient ZBoth ZBothKeep.

Notation pool := PoolContracts.pool_allocator (only parsing).
Notation split_prog := ZClient.split_prog (only parsing).

(** It declares the same thirty-six builtins as the client of
    [spikes/initclient].  Computed. *)
Example same_builtins :
  Declared.builtin_names (prog_defs split_prog) = ClientReach.client_builtins.
Proof. vm_compute. reflexivity. Qed.

(** No function of the program is CompCert's builtin for [malloc] or
    [free]: the program defines the two itself.  Computed. *)
Definition is_alloc_builtin (d : ident * globdef (Ctypes.fundef function) type) : bool :=
  match snd d with
  | Gfun (External EF_malloc _ _ _) => true
  | Gfun (External EF_free _ _ _) => true
  | _ => false
  end.

Example no_alloc_builtin :
  existsb is_alloc_builtin (prog_defs split_prog) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** What the client hands to [report]

    [may_refuse]: the pool is one that may refuse a block of the size
    of zlib's state when no block is out.  For the pool that is: it
    has no cell, or a cell is smaller than the state.

    [outcome status out] says what [main] reports.

    - **1, which is [Z_STREAM_END], and the two bytes 72 and 105,**
      the data of the stored block; and then the pool is not one that
      may refuse.
    - **-4, which is [Z_MEM_ERROR], and no bytes;** and then the pool
      is one that may refuse. *)
Definition may_refuse : Prop := refuses pool 0 (sizeof tstate).

Definition outcome (status : Z) (out : list Z) : Prop :=
  (status = 1 /\ out = [72; 105] /\ ~ may_refuse) \/
  (status = -4 /\ out = [] /\ may_refuse).

(** ** The contract for [report]

    [report (status, p, n)] is outside the program.  What it is handed:

    - **The answer and the output,** as [outcome] says, with [n] the
      number of bytes at [p].  This is where the program's result is
      said.
    - **The pool with no block out,** [mgr pool gv 0].  This is where
      "nothing is left allocated" is said.
    - **The outside world's state.**  A contract for an outside
      function that did not hold it could not be shown to hold.

    It gives all of it back as it was. *)
Definition report_spec : ident * funspec :=
 DECLARE prog_clight._report
  WITH sh : share, status : Z, out : list Z, n : Z, p : val, gv : globals
  PRE [ tint, tptr tuchar, tulong ]
    PROP (readable_share sh; outcome status out; n = Zlength out)
    PARAMS (Vint (Int.repr status); p; Vlong (Int64.repr n))
    GLOBALS (gv)
    SEP (has_ext tt;
         data_at sh (tarray tuchar n) (map Vint (map Int.repr out)) p;
         mgr pool gv 0)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (has_ext tt;
         data_at sh (tarray tuchar n) (map Vint (map Int.repr out)) p;
         mgr pool gv 0).

(** ** The contract for [main]

    It returns what it reported: 1 if the pool is not one that may
    refuse the state, and -4 if it is.  It ends with no block of the
    pool out.  [TT] stands for whatever else is left in memory, of
    which nothing is said. *)
Definition main_spec : ident * funspec :=
 DECLARE prog_clight._main
  WITH gv : globals
  PRE [] main_pre split_prog tt gv
  POST [ tint ]
    EX r : Z,
    PROP ((r = 1 /\ ~ may_refuse) \/ (r = -4 /\ may_refuse))
    RETURN (Vint (Int.repr r))
    SEP (mgr pool gv 0; TT).

(** ** zlib's [zcalloc] and [zcfree], and the pool under [malloc]'s and
       [free]'s shapes: the interface's contracts, for the pool *)
Definition zcalloc_own_spec : ident * funspec :=
  DECLARE prog_clight._zcalloc (alloc_funspec pool).
Definition zcfree_own_spec : ident * funspec :=
  DECLARE prog_clight._zcfree (free_funspec pool).
Definition pool_malloc_spec : ident * funspec :=
  DECLARE prog_clight._malloc (MallocStd.malloc_funspec pool).
Definition pool_free_spec : ident * funspec :=
  DECLARE prog_clight._free (MallocStd.mfree_funspec pool).

(** ** Every contract of the program

    Seventeen.
    - Three are assumed: [memcpy], [memset] and [report].
    - Four are the pool's, two of them under [malloc]'s and [free]'s
      shapes: of our own code, proven.
    - Four are for zlib's functions with the interface: [zcalloc],
      [zcfree], [inflateInit2_] with the one contract for both
      branches that keeps four fields on -4, and [inflateEnd].
      Proven, each for any allocator.
    - Five are those of [spikes/initclient], unchanged.
    - [main]. *)
Definition Gr : funspecs :=
  ltac:(with_library split_prog
          [memcpy_spec; memset_spec;
           PoolContracts.my_alloc_spec; PoolContracts.my_free_spec;
           pool_malloc_spec; pool_free_spec;
           zcalloc_own_spec; zcfree_own_spec;
           inflateStateCheck_shares_spec; inflateResetKeep_spec;
           inflateReset_spec; inflateReset2_spec;
           inflateInit2_keep_spec pool pool;
           inflate_raw_stored_spec; inflateEnd_given_spec pool;
           report_spec; main_spec]).

Definition Espec : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog split_prog) Gr.

Definition report_ef : external_function :=
  EF_external "report"
    (mksignature (AST.Xint :: AST.Xptr :: AST.Xlong :: nil) AST.Xvoid cc_default).

(** [report] is declared by the program as [report_ef] names it.
    Computed. *)
Example report_declared :
  In (prog_clight._report,
      Gfun (External report_ef (tint :: tptr tuchar :: tulong :: nil) tvoid cc_default))
     (prog_defs split_prog).
Proof. vm_compute. tauto. Qed.
