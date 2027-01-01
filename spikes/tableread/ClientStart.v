(** * What the two clients' proofs share

    Four things that are of no one program: a variable of a program
    left as it is given when [main] starts, a function of a program
    that is given a contract no caller can use, that a program whose
    variables are laid out in order and hold no address starts in some
    memory, and a way to give up one part of what is held.

    The three are as in [../tableproven/DistMain.v] and
    [../tableproven/DistWhole.v], where they are part of one client's
    proof.  Here they stand apart, for two clients. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Globalenvs.

(** A variable of the program that [main] has no use for is left as it
    is given. *)
Lemma leave_globvar : forall {CS : compspecs} Delta done gz i gv al,
  ENTAIL Delta, globvars_in_process gz done emp ((i, gv) :: al) |--
    globvars_in_process gz (globvar2pred gz (i, gv) :: done) emp al.
Proof.
  intros. apply andp_left2. unfold globvars_in_process. intro rho.
  apply andp_derives; auto.
  rewrite !globvars2pred_unfold.
  cbn [map fold_right fold_right_sepcon].
  cancel.
Qed.

(** In an entailment whose left side is a product, one part [D] is
    replaced by what it entails, by [G].  The parts are told apart by
    how they are written, so nothing is compared with anything else.
    VST's own [cancel] takes minutes to turn an array of hundreds of
    entries into an array of which nothing is said, and this does it at
    once. *)
Ltac weaken_conjunct D G :=
  lazymatch goal with
  | |- (?A * ?B)%logic |-- _ =>
      apply sepcon_derives; [ weaken_conjunct D G | weaken_conjunct D G ]
  | |- ?A |-- _ => first [ constr_eq A D; exact G | apply derives_refl ]
  end.

(** A function of the program that was given no contract. *)
Ltac vac :=
  eapply semax_func_cons_int_vacuous;
  [ reflexivity | reflexivity | LookupID | LookupB
  | repeat apply Forall_cons; try apply Forall_nil; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
  | ].

(** ** The memory the program starts in *)
Fixpoint aligned_b (p : Z) (il : list init_data) : bool :=
  match il with
  | nil => true
  | i :: rest =>
      andb (Z.eqb (p mod Genv.init_data_alignment i) 0)
           (aligned_b (p + init_data_size i) rest)
  end.

Lemma aligned_b_sound il : forall p,
  aligned_b p il = true -> Genv.init_data_list_aligned p il.
Proof.
  induction il as [| i rest IH]; simpl; intros p H; auto.
  apply andb_true_iff in H. destruct H as (A & B). split; auto.
  apply Z.eqb_eq in A. apply Z.mod_divide; auto.
  destruct i; vm_compute; intro X; discriminate X.
Qed.

Definition no_address (il : list init_data) : bool :=
  forallb (fun i => match i with Init_addrof _ _ => false | _ => true end) il.

Definition variables_start (p : Clight.program) : bool :=
  forallb (fun d : ident * globdef Clight.fundef type =>
             match snd d with
             | Gvar v => andb (aligned_b 0 (gvar_init v)) (no_address (gvar_init v))
             | Gfun _ => true
             end) (AST.prog_defs p).

Lemma starts p : variables_start p = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intros H. apply Genv.init_mem_exists. intros id v Hin.
  unfold variables_start in H. rewrite forallb_forall in H.
  specialize (H _ Hin). simpl in H.
  apply andb_true_iff in H. destruct H as (A & N). split.
  - apply aligned_b_sound. exact A.
  - intros i o Hio. unfold no_address in N. rewrite forallb_forall in N.
    specialize (N _ Hio). discriminate.
Qed.
