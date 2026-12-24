(** * A program whose variables hold addresses has a memory to start in

    A program has a memory to start in when each of its variables is
    laid out at the alignments its data ask, and each address a
    variable holds is the address of something the program defines.

    The lemma of [spikes/initclient/CarriedInit.v] ([starts]) asks that
    no variable hold an address.  zlib's [zutil.c] has one that does:
    [z_errmsg], a table of pointers to strings.  This is that lemma
    with addresses allowed. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Globalenvs.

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

(** The program defines something of this name. *)
Definition named (p : Clight.program) (s : ident) : bool :=
  existsb (fun d : ident * globdef Clight.fundef type => Pos.eqb (fst d) s)
          (AST.prog_defs p).

Definition addresses_named (p : Clight.program) (il : list init_data) : bool :=
  forallb (fun i => match i with Init_addrof s _ => named p s | _ => true end) il.

Definition variables_start (p : Clight.program) : bool :=
  forallb (fun d : ident * globdef Clight.fundef type =>
             match snd d with
             | Gvar v => andb (aligned_b 0 (gvar_init v))
                              (addresses_named p (gvar_init v))
             | Gfun _ => true
             end) (AST.prog_defs p).

Lemma starts p : variables_start p = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intros H. apply Genv.init_mem_exists. intros id v Hin.
  unfold variables_start in H. rewrite forallb_forall in H.
  specialize (H _ Hin). simpl in H.
  apply andb_true_iff in H. destruct H as (A & N). split.
  - apply aligned_b_sound. exact A.
  - intros i o Hio. unfold addresses_named in N. rewrite forallb_forall in N.
    specialize (N _ Hio). simpl in N. unfold named in N.
    apply existsb_exists in N. destruct N as ((s & g) & Hd & E).
    apply Pos.eqb_eq in E. simpl in E. subst s.
    eapply Genv.find_symbol_exists. exact Hd.
Qed.
