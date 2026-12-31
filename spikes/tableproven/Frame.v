(** What every piece of the loop's body is stated with. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe.
Require Import Loop Bridge.

(** What is fixed through the loop: the model's arguments, and where the
    C keeps things. *)
Record env := {
  e_ty : Table.codetype; e_lens : list nat; e_root : nat; e_max : nat;
  e_lensp : val; e_shl : share; e_table : val; e_sht : share;
  e_tab : val; e_shc : share; e_N : Z; e_old : list centry;
  e_bits : val; e_shb : share; e_bitsv : val;
  e_work : val; e_shw : share; e_wn : Z; e_rest : list val;
  e_basep : val; e_extrap : val; e_shr : share;
  e_v_offs : val; e_v_count : val; e_v_here : val }.

(** The tables of base values and extra bits, for lengths and distances. *)
Definition tables_sep_of (E : env) : mpred :=
  match e_ty E with
  | Table.CODES => emp
  | _ => (data_at (e_shr E) (tarray tushort (Zlength (Table.base_of (e_ty E))))
            (zsv (Table.base_of (e_ty E))) (e_basep E)
          * data_at (e_shr E) (tarray tushort (Zlength (Table.extra_of (e_ty E))))
              (zsv (Table.extra_of (e_ty E))) (e_extrap E))%logic
  end.

Lemma tables_sep_unfold E :
  e_ty E <> Table.CODES ->
  tables_sep_of E
  = (data_at (e_shr E) (tarray tushort (Zlength (Table.base_of (e_ty E))))
       (zsv (Table.base_of (e_ty E))) (e_basep E)
     * data_at (e_shr E) (tarray tushort (Zlength (Table.extra_of (e_ty E))))
         (zsv (Table.extra_of (e_ty E))) (e_extrap E))%logic.
Proof.
  unfold tables_sep_of. destruct (e_ty E); [contradiction | reflexivity | reflexivity].
Qed.

Section Fixed.
Variable E : env.
Abbreviation ty := (e_ty E).
Abbreviation lens := (e_lens E).
Abbreviation root := (e_root E).
Abbreviation max := (e_max E).
Abbreviation lensp := (e_lensp E).
Abbreviation shl := (e_shl E).
Abbreviation table := (e_table E).
Abbreviation sht := (e_sht E).
Abbreviation tab := (e_tab E).
Abbreviation shc := (e_shc E).
Abbreviation N := (e_N E).
Abbreviation old := (e_old E).
Abbreviation bits := (e_bits E).
Abbreviation shb := (e_shb E).
Abbreviation bitsv := (e_bitsv E).
Abbreviation work := (e_work E).
Abbreviation shw := (e_shw E).
Abbreviation wn := (e_wn E).
Abbreviation rest := (e_rest E).
Abbreviation basep := (e_basep E).
Abbreviation extrap := (e_extrap E).
Abbreviation shr := (e_shr E).
Abbreviation v_offs := (e_v_offs E).
Abbreviation v_count := (e_v_count E).
Abbreviation v_here := (e_v_here E).
Abbreviation tables_sep := (tables_sep_of E).
Abbreviation locs L D C H sy NXp LW U :=
  (temp _len (nv L) :: temp _drop (nv D) :: temp _curr (nv C) ::
   temp _huff (zv H) :: temp _sym (nv sy) :: temp _next NXp ::
   temp _low (zv LW) :: temp _used (zv U) ::
   temp _mask (zv (2 ^ Z.of_nat root - 1)) ::
   temp _root (nv root) :: temp _max (nv max) ::
   temp _match (nv (Table.match_of ty)) ::
   temp _base basep :: temp _extra extrap ::
   lvar _offs (tarray tushort 16) v_offs ::
   lvar _count (tarray tushort 16) v_count ::
   lvar _here tcode v_here ::
   temp _type (zv (code_of ty)) :: temp _lens lensp ::
   temp _codes (zv (Zlength lens)) :: temp _table table ::
   temp _bits bits :: temp _work work :: nil).
Abbreviation seps HERE cnt tabs :=
  (data_at_ Tsh (tarray tushort 16) v_offs ::
   data_at Tsh (tarray tushort 16) (natv cnt) v_count ::
   HERE ::
   data_at shl (tarray tushort (Zlength lens)) (natv lens) lensp ::
   data_at shw (tarray tushort wn) (natv (Table.sorted lens) ++ rest) work ::
   data_at sht (tptr tcode) tab table ::
   data_at shb tuint bitsv bits ::
   tables_sep :: tabs).

(** At the head of the loop, with the model's state [s]. *)
Definition at_head_in (P : Prop) (s : Table.state) : environ -> mpred :=
  PROPx (P :: nil)
  (LOCALx (locs (Table.len s) (Table.drop s) (Table.curr s) (Table.huff s)
             (Table.sym s) (offset_val (4 * Table.next s) tab)
             (Table.low s) (Table.used s))
  (SEPx (seps (data_at_ Tsh tcode v_here) (Table.count s)
           (data_at shc (tarray tcode N) (tabv old (Table.tbl s)) tab :: nil)))).

(** Between the pieces of the body: [min] is set, and [here] holds an
    entry. *)
Definition mid_in (P : Prop) (L D C : nat) (H : Z) (sy : nat) (NX LW U : Z)
    (cnt : list nat) (hv : centry) (t : Table.table) : environ -> mpred :=
  PROPx (P :: nil)
  (LOCALx (temp _min (zv (2 ^ Z.of_nat C)) ::
           locs L D C H sy (offset_val (4 * NX) tab) LW U)
  (SEPx (seps (data_at Tsh tcode hv v_here) cnt
           (data_at shc (tarray tcode N) (tabv old t) tab :: nil)))).

(** What holds of the model's state each time the loop's head is reached:
    the model's loop goes on safely from it to the result [R]; the table
    is within the room; each count fits its place; [low] is the root
    index last linked, or -1 before any. *)
Definition inv_in (R : Table.built) (fuel : nat) (s : Table.state) : Prop :=
  Safe.safe ty lens root max fuel s
  /\ Table.make fuel ty lens (Table.sorted lens) root max s = R
  /\ Table.used s <= N
  /\ Forall (fun c => Z.of_nat c <= 65535) (Table.count s)
  /\ -1 <= Table.low s < 65536.

(** The room: a state the model goes on from, whose size zlib has not
    refused, is within the table. *)
Definition room_in (R : Table.built) : Prop :=
  forall f s,
    Safe.safe ty lens root max (S f) s ->
    Table.make (S f) ty lens (Table.sorted lens) root max s = R ->
    Table.too_much ty (Table.used s) = false ->
    Table.used s <= N.

(** Where the function returns 1: the result is "not enough room", and
    the table holds whatever was written. *)
Definition at_ret_in (P : Prop) : environ -> mpred :=
  (EX cnt : list nat, EX hv : centry, EX c : list centry,
   PROPx (P :: (Zlength c = N) :: nil)
   (LOCALx (lvar _offs (tarray tushort 16) v_offs ::
            lvar _count (tarray tushort 16) v_count ::
            lvar _here tcode v_here :: nil)
   (SEPx (seps (data_at Tsh tcode hv v_here) cnt
            (data_at shc (tarray tcode N) c tab :: nil)))))%assert.

(** Where the loop is left: the last code of the longest length has its
    entry.  The model's result is the table in hand, with one more entry
    where the code is incomplete. *)
Definition at_break_in (R : Table.built) : environ -> mpred :=
  (EX L : nat, EX D : nat, EX C : nat, EX H : Z, EX sy : nat, EX NX : Z,
   EX LW : Z, EX U : Z, EX cnt : list nat, EX hv : centry, EX t : Table.table,
   mid_in
     (R = Table.Built
            (if H =? 0 then t
             else Table.set_at (Z.to_nat (NX + H))
                    (Some (64, Z.of_nat (L - D), 0)) t) root
      /\ (H = 0 \/ 0 <= NX + H < Z.of_nat (length t))
      /\ Z.of_nat (length t) = U /\ U <= N /\ 0 <= NX
      /\ 0 <= H <= Int.max_unsigned /\ (D <= L <= 15)%nat)
     L D C H sy NX LW U cnt hv t)%assert.

(** Where the function returns 0: the model has built a table, the C's
    table holds it, and the two values the caller reads are set. *)
Definition at_done_in (R : Table.built) : environ -> mpred :=
  (EX cnt : list nat, EX hv : centry, EX t : Table.table,
   PROPx ((R = Table.Built t root) :: (Z.of_nat (length t) <= N) :: nil)
   (LOCALx (lvar _offs (tarray tushort 16) v_offs ::
            lvar _count (tarray tushort 16) v_count ::
            lvar _here tcode v_here :: nil)
   (SEPx (data_at_ Tsh (tarray tushort 16) v_offs ::
          data_at Tsh (tarray tushort 16) (natv cnt) v_count ::
          data_at Tsh tcode hv v_here ::
          data_at shl (tarray tushort (Zlength lens)) (natv lens) lensp ::
          data_at shw (tarray tushort wn) (natv (Table.sorted lens) ++ rest) work ::
          data_at sht (tptr tcode)
            (offset_val (4 * Z.of_nat (length t)) tab) table ::
          data_at shb tuint (nv root) bits ::
          tables_sep ::
          data_at shc (tarray tcode N) (tabv old t) tab :: nil))))%assert.

(** What is asked of the fixed things. *)
Record ok_in : Prop := {
  ok_shl : readable_share shl; ok_shw : readable_share shw;
  ok_shr : readable_share shr; ok_shc : writable_share shc;
  ok_sht_r : readable_share sht; ok_sht : writable_share sht;
  ok_shb : writable_share shb;
  ok_lens : Forall (fun l => (l <= 15)%nat) lens;
  ok_syms : (length lens <= Safe.syms ty)%nat;
  ok_root : (root <= 15)%nat; ok_max : (1 <= max <= 15)%nat;
  ok_old : Zlength old = N;
  ok_work : Zlength (natv (Table.sorted lens) ++ rest) = wn;
  ok_wn : wn <= Int.max_unsigned;
  ok_N : N <= 65536 }.
End Fixed.

(* A load of work[sym]. *)
Ltac load_work :=
  match goal with
  | Ew : Znth _ (natv (Table.sorted _) ++ _) = _ |- _ =>
      forward;
      [ entailer!;
        change (@Znth val Vundef) with (@Znth val Inhabitant_val);
        rewrite Ew; simpl;
        rewrite Int.unsigned_repr by rep_lia; rep_lia
      | change (@Znth val Vundef) with (@Znth val Inhabitant_val);
        rewrite Ew ]
  end.

(* A load from an array of numbers, by what is at the place. *)
Ltac load_by Ec :=
  forward;
  [ try change (@Znth val Vundef) with (@Znth val Inhabitant_val);
    rewrite Ec; entailer!; simpl;
    rewrite ?Int.unsigned_repr by rep_lia; rep_lia
  | change (@Znth val Vundef) with (@Znth val Inhabitant_val);
    rewrite Ec ].

(* A shift by fewer than 32 bits is defined. *)
Ltac shift_ok :=
  entailer!; change (Int.unsigned Int.iwordsize) with 32; lia.

(* A load of a field of [here]. *)
Ltac load_here := forward; [ entailer!; rep_lia | ].

(* The place written is in the part of the table that [next] points at. *)
Ltac idx_ok Hidx :=
  entailer!; rewrite Hidx, Int.unsigned_repr by rep_lia; lia.

(* A place is within a list that has been written to. *)
Ltac zl := first [ assumption | rewrite upd_Znth_Zlength by zl; zl ].

(* The fixed things' facts, each by its own name. *)
Ltac take_ok Hok :=
  destruct Hok as [Rl Rw Rr Wc Rt Wt Wb Hall Hsyms Hroot Hmax HN Hwn Hwnm HN16].
