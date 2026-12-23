(** * Which outside functions a specification made from contracts speaks of

    [add_funspecs_pre_names]: where the precondition of such a
    specification holds for an outside function, the function is one
    that has a contract in the list: its name links to the contract's
    identifier and its signature is the contract's.

    [ext_link_names]: and a name links only to an outside function that
    the program declares. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem.
Require Import VST.veric.juicy_mem_lemmas.
Require Import VST.veric.juicy_mem_ops.
Require Import VST.sepcomp.extspec.
Require Import VST.veric.juicy_extspec.
Require Import VST.veric.tycontext.
Require Import VST.veric.expr2.
Require Import VST.veric.semax.
Require Import VST.veric.semax_call.
Require Import VST.veric.res_predicates.
Require Import compcert.cfrontend.Clight.
Require Import compcert.export.Clightdefs.
Require Import VST.veric.semax_ext.
Require Import VST.veric.SeparationLogic.
Require VST.veric.NullExtension.

Lemma add_funspecs_pre_names (ext_link : Strings.String.string -> ident)
    {Z Espec} fs ef :
  forall (x : ext_spec_type (add_funspecs_rec ext_link Z Espec fs) ef)
         ge_s tys args z m,
  ext_spec_pre (add_funspecs_rec ext_link Z Espec fs) ef x ge_s tys args z m ->
  (exists id sig cc A P Q NEP NEQ,
      In (id, mk_funspec sig cc A P Q NEP NEQ) fs /\
      ef_id_sig ext_link ef = Some (id, typesig2signature sig cc))
  \/ (exists x0, ext_spec_pre Espec ef x0 ge_s tys args z m).
Proof.
  induction fs as [| a fs IH]; simpl.
  - intros. right. eauto.
  - destruct a as [i f]. destruct f. destruct t. simpl.
    unfold funspec2pre. simpl.
    if_tac [e | e].
    + intros. left. do 8 eexists. split; [left; reflexivity |].
      symmetry. exact e.
    + intros x ge_s tys args z m H.
      destruct (IH x ge_s tys args z m H) as [L | R]; [| right; exact R].
      left. destruct L as (id' & sig' & cc' & A' & P' & Q' & NEP' & NEQ' & Hin & E).
      do 8 eexists. split; [right; exact Hin | exact E].
Qed.

(** The outside functions a list of definitions declares, each with the
    name by which it is linked. *)
Fixpoint ext_names (dl : list (ident * globdef Clight.fundef type))
    : list (ident * Strings.String.string) :=
  match dl with
  | (id, Gfun (Ctypes.External EF_malloc _ _ _)) :: dl' =>
      (id, "_malloc"%string) :: ext_names dl'
  | (id, Gfun (Ctypes.External EF_free _ _ _)) :: dl' =>
      (id, "_free"%string) :: ext_names dl'
  | (id, Gfun (Ctypes.External (EF_external s' _) _ _ _)) :: dl' => (id, s') :: ext_names dl'
  | (id, Gfun (Ctypes.External (EF_builtin s' _) _ _ _)) :: dl' => (id, s') :: ext_names dl'
  | _ :: dl' => ext_names dl'
  | nil => nil
  end.

Lemma ext_link_names dl s id :
  ext_link_prog' dl s = Some id -> In (id, s) (ext_names dl).
Proof.
  induction dl as [| [i g] dl IH]; simpl; intro H; [discriminate |].
  destruct g as [[f | ef targs tres cc] | v]; try (apply IH; exact H).
  destruct ef; try (apply IH; exact H);
    match type of H with
    | (if ?d then _ else _) = _ =>
        destruct d as [E | N]; [inv H; left; reflexivity | right; apply IH; exact H]
    end.
Qed.

(** Together, for a specification that has nothing but the contracts:
    where its precondition holds, the function is an outside function
    by some name, the name links to a contract of the list, and the
    signature is the contract's. *)
Lemma pre_names (ext_link : Strings.String.string -> ident) fs ef
    (x : ext_spec_type
           (add_funspecs_rec ext_link unit (@OK_spec NullExtension.Espec) fs) ef)
    ge_s tys args z m :
  ext_spec_pre (add_funspecs_rec ext_link unit (@OK_spec NullExtension.Espec) fs)
    ef x ge_s tys args z m ->
  exists name f,
    In (ext_link name, f) fs /\
    ef = EF_external name
           (typesig2signature (typesig_of_funspec f)
              (callingconvention_of_funspec f)).
Proof.
  intro H.
  destruct (add_funspecs_pre_names ext_link fs ef x ge_s tys args z m H)
    as [(id & sig & cc & A & P & Q & NEP & NEQ & Hin & E) | (x0 & F)].
  - destruct ef; try discriminate E. simpl in E. inversion E; subst.
    exists name, (mk_funspec sig cc A P Q NEP NEQ).
    split; [exact Hin | reflexivity].
  - contradiction F.
Qed.

(** The name of an identifier in such a list. *)
Fixpoint name_of (i : ident) (l : list (ident * Strings.String.string))
    : option Strings.String.string :=
  match l with
  | nil => None
  | (j, s) :: l' => if Pos.eqb i j then Some s else name_of i l'
  end.

Lemma name_of_in i s l :
  list_norepet (map fst l) -> In (i, s) l -> name_of i l = Some s.
Proof.
  induction l as [| [j t] l IH]; simpl; intros NR H; [contradiction |].
  inv NR. destruct H as [H | H].
  - inv H. rewrite Pos.eqb_refl. reflexivity.
  - destruct (Pos.eqb i j) eqn:E.
    + apply Pos.eqb_eq in E. subst j. exfalso.
      match goal with N : ~ In i (map fst l) |- _ => apply N end.
      change i with (fst (i, s)). apply in_map. exact H.
    + apply IH; assumption.
Qed.
