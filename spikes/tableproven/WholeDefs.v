(** [inflate_table] whole: what its contract is said with, and what the
    proof of its start needs. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General Total Sort InOrder Accepts RoomFor.
Require Import CountsZ.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail SetUp Pre SortV.

(** zlib's tables of base values and extra bits, for the kind of code. *)
Definition base_ptr (ty : Table.codetype) (gv : globals) : val :=
  match ty with
  | Table.CODES => nullval | Table.LENS => gv _lbase | Table.DISTS => gv _dbase
  end.
Definition extra_ptr (ty : Table.codetype) (gv : globals) : val :=
  match ty with
  | Table.CODES => nullval | Table.LENS => gv _lext | Table.DISTS => gv _dext
  end.
Definition kind_tables (ty : Table.codetype) (shr : share) (gv : globals)
  : mpred :=
  match ty with
  | Table.CODES => emp
  | _ => (data_at shr (tarray tushort (Zlength (Table.base_of ty)))
            (zsv (Table.base_of ty)) (base_ptr ty gv)
          * data_at shr (tarray tushort (Zlength (Table.extra_of ty)))
              (zsv (Table.extra_of ty)) (extra_ptr ty gv))%logic
  end.

(** What the caller reads, by what the model answers. *)
Definition ret_of (R : Table.built) : Z :=
  match R with
  | Table.Built _ _ => 0 | Table.Invalid => -1 | Table.Not_enough => 1
  | Table.Stuck => 0
  end.
Definition table_after (R : Table.built) (tab : val) : val :=
  match R with
  | Table.Built t _ => offset_val (4 * Z.of_nat (length t)) tab
  | _ => tab
  end.
Definition bits_after (R : Table.built) (bits0 : nat) : val :=
  match R with Table.Built _ r => nv r | _ => nv bits0 end.
Definition shown (R : Table.built) (old c : list centry) : Prop :=
  match R with
  | Table.Built t _ => c = tabv old t /\ Z.of_nat (length t) <= Zlength old
  | Table.Invalid => c = old
  | Table.Not_enough => Zlength c = Zlength old
  | Table.Stuck => False
  end.

Ltac proj_E :=
  cbn [e_ty e_lens e_root e_max e_lensp e_shl e_table e_sht e_tab e_shc e_N
       e_old e_bits e_shb e_bitsv e_work e_shw e_wn e_rest e_basep e_extrap
       e_shr e_v_offs e_v_count e_v_here].

(** The function's start: what is in scope, and the memory. *)
Abbreviation fr gv v_offs v_count v_here ty lensp lens table bits work :=
  (temp _match (zv 0) :: temp _extra nullval :: temp _base nullval ::
   lvar _offs (tarray tushort 16) v_offs ::
   lvar _count (tarray tushort 16) v_count ::
   lvar _here tcode v_here :: gvars gv ::
   temp _type (zv (code_of ty)) :: temp _lens lensp ::
   temp _codes (zv (Zlength lens)) :: temp _table table ::
   temp _bits bits :: temp _work work :: nil).
Abbreviation mm v_offs v_count v_here ov cv wv shl lens lensp shw work0 work
    sht tab table shb bits0 bits ty shr gv shc old :=
  (data_at Tsh (tarray tushort 16) ov v_offs ::
   data_at Tsh (tarray tushort 16) cv v_count ::
   data_at_ Tsh tcode v_here ::
   data_at shl (tarray tushort (Zlength lens)) (lenv lens) lensp ::
   data_at shw (tarray tushort (Zlength work0)) wv work ::
   data_at sht (tptr tcode) tab table ::
   data_at shb tuint (nv bits0) bits ::
   kind_tables ty shr gv ::
   data_at shc (tarray tcode (Zlength old)) old tab :: nil).

Lemma sublist_past2 {A : Type} (a b a' b' : A) l n :
  sublist 2 n (a :: b :: l) = sublist 2 n (a' :: b' :: l).
Proof.
  unfold sublist. change (Z.to_nat 2) with 2%nat.
  destruct (Z.to_nat n) as [|[|k]]; reflexivity.
Qed.

Lemma tabv_nil (old : list centry) : tabv old [] = old.
Proof. destruct old; reflexivity. Qed.

Lemma min_from_range count mx : forall f l,
  (l <= mx)%nat ->
  (l <= Table.min_from count mx l f <= mx)%nat.
Proof.
  induction f as [|f IH]; intros l Hl; cbn [Table.min_from]; [lia|].
  destruct (Nat.leb_spec mx l); [lia|].
  destruct (nth l count 0%nat =? 0)%nat; [|lia].
  specialize (IH (S l) ltac:(lia)). lia.
Qed.

Lemma flat_filter_cons (f : nat -> nat) x xs : forall ls,
  length (flat_map (fun l => filter (fun s => f s =? l)%nat (x :: xs)) ls)
  = (count_occ Nat.eq_dec ls (f x)
     + length (flat_map (fun l => filter (fun s => f s =? l)%nat xs) ls))%nat.
Proof.
  induction ls as [|a ls IH]; [reflexivity|].
  cbn [flat_map count_occ]. rewrite !List.length_app, IH. cbn [filter].
  destruct (Nat.eqb_spec (f x) a) as [E|E];
    destruct (Nat.eq_dec a (f x)) as [E'|E']; try congruence;
    cbn [length]; lia.
Qed.

Lemma flat_filter_le (f : nat -> nat) ls : NoDup ls -> forall xs,
  (length (flat_map (fun l => filter (fun s => f s =? l)%nat xs) ls)
   <= length xs)%nat.
Proof.
  intros ND. induction xs as [|x xs IH].
  - replace (flat_map (fun l => filter (fun s => f s =? l)%nat []) ls)
      with (@nil nat); [cbn; lia|].
    clear ND. induction ls as [|a ls IHl]; [reflexivity|].
    cbn [flat_map filter app]. exact IHl.
  - rewrite flat_filter_cons.
    pose proof (proj1 (NoDup_count_occ Nat.eq_dec ls) ND (f x)).
    cbn [length]. lia.
Qed.

(** No more symbols are sorted than there are symbols. *)
Lemma sorted_le lens : (length (Table.sorted lens) <= length lens)%nat.
Proof.
  pose proof (flat_filter_le (fun s => nth s lens 0%nat) (seq 1 15)
                (seq_NoDup 15 1) (seq 0 (length lens))) as K.
  rewrite List.length_seq in K. exact K.
Qed.

Lemma occ_chunk lens l :
  0 <= l < 16 ->
  occ (lenz lens) l = Z.of_nat (length (InOrder.chunk lens (Z.to_nat l))).
Proof.
  intro H. rewrite occ_count by lia. rewrite Accepts.counts_nth by lia.
  rewrite InOrder.length_chunk. reflexivity.
Qed.

Lemma Znth_lenz_nth lens k :
  0 <= k < Zlength lens ->
  Znth k (lenz lens) = Z.of_nat (nth (Z.to_nat k) lens 0%nat).
Proof.
  intro H. unfold lenz. rewrite <- nth_Znth by (rewrite Zlength_map; lia).
  exact (map_nth Z.of_nat lens 0%nat (Z.to_nat k)).
Qed.

Lemma counts_fit lens :
  Zlength lens <= 65535 ->
  Forall (fun c => Z.of_nat c <= 65535) (Table.counts lens).
Proof.
  intro H. apply Forall_forall. intros c Hin. unfold Table.counts in Hin.
  apply in_map_iff in Hin. destruct Hin as (l & <- & _).
  pose proof (count_occ_bound Nat.eq_dec l lens).
  rewrite Zlength_correct in H. lia.
Qed.

(** VST's start of a function's proof, without its last step: that
    step forgets that the function is proven with no other function's
    contract, which the pieces' statements say. *)
Ltac start_function_keep :=
 start_function1;
 start_function2;
 simpl app;
 simplify_func_tycontext;
 repeat match goal with
 | |- context [Sloop (Ssequence (Sifthenelse ?e Sskip Sbreak) ?s) Sskip] =>
       fold (Swhile e s)
 | |- context [Ssequence ?s1 (Sloop (Ssequence (Sifthenelse ?e Sskip Sbreak) ?s2) ?s3) ] =>
      match s3 with
      | Sset ?i _ => match s1 with Sset ?i' _ => unify i i' | Sskip => idtac end
      end;
      fold (Sfor s1 e s2 s3)
 end;
 try expand_main_pre;
 process_stackframe_of;
 repeat change_mapsto_gvar_to_data_at;
 repeat rewrite <- data_at__offset_zero;
 try simple apply start_function_aux1;
 repeat (apply semax_extract_PROP;
              match goal with
              | |- _ ?sh -> _ =>
                 match type of sh with
                 | share => intros ?SH
                 | Share.t => intros ?SH
                 | _ => intro
                 end
               | |- _ => intro
               end);
 abbreviate_semax;
 lazymatch goal with
 | |- semax ?Delta (PROPx _ (LOCALx ?L _)) _ _ => check_parameter_vals Delta L
 | _ => idtac
 end.

Lemma left_stop count l L c :
  1 <= l <= 15 -> c = Z.of_nat (nth (Z.to_nat l) count 0%nat) ->
  2 * L - c < 0 ->
  Table.left_from count (Z.to_nat l) (Z.to_nat (16 - l)) L = None.
Proof.
  intros Hl Hc Hneg.
  replace (Z.to_nat (16 - l)) with (S (Z.to_nat (15 - l))) by lia.
  rewrite left_step. rewrite <- Hc.
  destruct (Z.ltb_spec (2 * L - c) 0); [reflexivity | lia].
Qed.
