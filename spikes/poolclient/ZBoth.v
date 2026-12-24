(** * One contract for both branches of [inflateInit2_]

    zlib's [inflateInit2_] takes one of two branches.  If the stream's
    [zalloc] is null it puts [zcalloc] and [zcfree] in the stream and
    null in [opaque]; otherwise it uses the caller's functions.
    [spikes/initclient] has a contract for the first branch
    ([InitContracts.inflateInit2__spec]) and [ZClient.v] has one for
    the second.  This is one contract for both.

    It has two allocators of the interface.

    - [D] is the default: what [zcalloc] and [zcfree] are.
    - [A] is the caller's, when the caller gives one.

    [in_force fa] is the one the stream will use.

    **zlib's function is not proven against this contract but against
    a stronger one,** [ZBothKeep.inflateInit2_keep_spec], from which
    this one follows.

    Two results, both proven:

    - [given_from_both]: the contract of [ZClient.v] follows from it.
    - [tree_from_both]: the contract of [spikes/initclient] follows
      from it, with [D] the allocator that has that spike's token and
      no memory of its own. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts.
Require Import AllocAPI.
Require Import ZClient.

Section TWO_ALLOCATORS.
Variable D : allocator.
Variable A : allocator.

Definition in_force (fa : val) : allocator :=
  if eq_dec fa nullval then D else A.

(** What the caller hands over for its own functions: nothing if it
    gave none. *)
Definition given (fa ff : val) : mpred :=
  if eq_dec fa nullval then emp
  else (func_ptr' (alloc_funspec A) fa * func_ptr' (free_funspec A) ff)%logic.

(** The stream's [opaque] on entry: anything if the caller gave no
    functions, since zlib then sets it to null. *)
Definition opaque_given (shs : share) (fa opaque strm : val) : mpred :=
  if eq_dec fa nullval
  then field_at_ shs tstream [StructField _opaque] strm
  else field_at shs tstream [StructField _opaque] opaque strm.

Definition or_default (f dflt : val) : val :=
  if eq_dec f nullval then dflt else f.

Definition inflateInit2_both_spec : ident * funspec :=
 DECLARE _inflateInit2_
  WITH strm : val, shs : share, gv : globals, w : Z, nin : val,
       version : val, shv : share, rest : list byte, shl : share,
       fa : val, ff : val, opaque : val, k : Z
  PRE [ tptr tstream, tint, tptr tschar, tint ]
    PROP (writable_share shs; readable_share shv; readable_share shl;
          8 <= w <= 15; is_pointer_or_null opaque;
          fa = nullval <-> ff = nullval)
    PARAMS (strm; Vint (Int.repr (- w)); version;
            Vint (Int.repr (sizeof tstream)))
    GLOBALS (gv)
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] fa strm;
         field_at shs tstream [StructField _zfree] ff strm;
         opaque_given shs fa opaque strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _state] strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _data_type] strm;
         given fa ff;
         mgr (in_force fa) gv k)
  POST [ tint ]
    EX r : Z, EX state : val,
    PROP (r = 0 \/ r = -4)
    RETURN (Vint (Int.repr r))
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc]
           (or_default fa (gv _zcalloc)) strm;
         field_at shs tstream [StructField _zfree]
           (or_default ff (gv _zcfree)) strm;
         field_at shs tstream [StructField _opaque]
           (if eq_dec fa nullval then nullval else opaque) strm;
         field_at shs tstream [StructField _msg] nullval strm;
         func_ptr' (alloc_funspec (in_force fa)) (or_default fa (gv _zcalloc));
         func_ptr' (free_funspec (in_force fa)) (or_default ff (gv _zcfree));
         if Z.eq_dec r 0
         then (field_at shs tstream [StructField _state] state strm *
               field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm *
               state_made strm w state *
               tok (in_force fa) gv state (sizeof tstate) *
               mgr (in_force fa) gv (k + 1))%logic
         else (!! refuses (in_force fa) k (sizeof tstate) &&
               (field_at_ shs tstream [StructField _state] strm *
                field_at_ shs tstream [StructField _total_in] strm *
                field_at_ shs tstream [StructField _total_out] strm *
                field_at_ shs tstream [StructField _data_type] strm *
                mgr (in_force fa) gv k))%logic).

(** The contract of [ZClient.v], for a caller that gave its functions,
    follows from it. *)
Lemma given_from_both :
  funspec_sub (snd inflateInit2_both_spec) (snd (inflateInit2_given_spec A)).
Proof.
  do_funspec_sub.
  destruct w as ((((((((((((strm & shs) & gv) & w) & nin) & version) & shv)
    & rest) & shl) & fa) & ff) & opaque) & k).
  Exists (strm, shs, gv, w, nin, version, shv, rest, shl, fa, ff, opaque, k) emp.
  simpl.
  unfold in_force, given, opaque_given, or_default.
  destruct (eq_dec fa nullval) as [Ea | Na].
  { subst fa. entailer!. }
  destruct (eq_dec ff nullval) as [Ef | Nf].
  { subst ff. entailer!. }
  entailer!.
  split; [ | tauto ].
  intros.
  destruct (EqDec_val fa nullval) as [E | _]; [ contradiction | ].
  rewrite emp_sepcon. apply andp_left2. apply derives_refl.
Qed.

End TWO_ALLOCATORS.

(** ** The tree's contract follows from it

    The default allocator is one that has the tree's token and no
    memory of its own.  The count means nothing for it. *)
Section TOKEN.
Variable token : val -> Z -> mpred.
Variable A : allocator.

Definition token_allocator : allocator :=
  {| mgr := fun _ _ => emp;
     tok := fun _ => token;
     refuses := fun _ _ => True |}.

Lemma tree_from_both :
  funspec_sub (snd (inflateInit2_both_spec token_allocator A))
              (snd (inflateInit2__spec token)).
Proof.
  do_funspec_sub.
  destruct w as ((((((((strm & shs) & gv) & w) & nin) & version) & shv)
    & rest) & shl).
  Exists (strm, shs, gv, w, nin, version, shv, rest, shl, nullval, nullval,
          nullval, 0) emp.
  simpl.
  unfold in_force, given, opaque_given, or_default.
  destruct (eq_dec nullval nullval) as [_ | N]; [ | contradiction ].
  entailer!.
  intros rho Hve Hret.
  match goal with
  | H : ?r = 0 \/ ?r = -4 |- context [state_made strm w ?s] =>
      Exists r s
  end.
  sep_apply (alloc_ptr_any token_allocator (gv _zcalloc)).
  sep_apply (free_ptr_any token_allocator (gv _zcfree)).
  entailer!.
Qed.

(** The tree's assumed contracts for [zcalloc] and [zcfree] give the
    interface's contracts for that allocator.  So what is assumed of
    the two would not change. *)
Lemma tree_zcalloc_gives :
  funspec_sub (snd (zcalloc_spec token)) (alloc_funspec token_allocator).
Proof.
  do_funspec_sub.
  destruct w as ((((opaque & items) & size) & k) & gv).
  Exists (opaque, items, size) emp. simpl. entailer!.
  intros rho Hve Hret.
  Exists (eval_id ret_temp rho).
  destruct (EqDec_val (eval_id ret_temp rho) nullval); entailer!.
Qed.

Lemma tree_zcfree_gives :
  funspec_sub (snd (zcfree_spec token)) (free_funspec token_allocator).
Proof.
  do_funspec_sub.
  destruct w as ((((opaque & p) & n) & k) & gv).
  Exists (opaque, p, n) emp. simpl. entailer!.
Qed.

End TOKEN.
