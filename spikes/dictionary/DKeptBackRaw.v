(** * Data kept back in the middle of a raw stream: a run that the raw draft still lets by

    As [DKeptBack.v], for a raw stream given one dictionary before the
    first call, and the draft [DRawObligations.v].  The reader's proof,
    built again by the assistant.

    The stream is zlib's, made with the dictionary [XYZ]: the data
    [XYZXYZ], then a sync flush, then more and the end.  The call is
    given the nine bytes up to the flush with room for 64 bytes and
    [Z_SYNC_FLUSH].  zlib, and the function, write [XYZXYZ]:
    [raw_zlib_writes_it].  The run here uses the nine bytes and writes
    nothing, and then does nothing for ever; and the draft is met:
    [raw_flushed_data_is_withheld].  Nothing admitted. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 DeflateZlib ZlibStream.
Require InflateStream.
Require Import DWhole DStream DHistory DObligations DRawObligations DMeets
  DRawMeets DOfZlib.
Require Import DKeptBack.
Import ListNotations.
Import InflateStream.

Definition frun_r ops := frun (dstart Raw) ops.

Lemma frun_rmeets ops t : frun_r ops = Some t -> rmeets t.
Proof.
  intro H. destruct (frun_druns _ _ _ H) as [s R].
  exact (the_function_meets_the_raw_draft _ _ R).
Qed.

Lemma rmeets_snoc t d :
  rmeets t ->
  ((forall d', In d' (t ++ [d]) -> given_bytes d') -> rrule (rstands t) d) ->
  (plain (rstands (t ++ [d])) -> meets Raw (calls_of (t ++ [d]))) ->
  rmeets (t ++ [d]).
Proof.
  intros [M1 M2] R N. split.
  - intros h d0 rest E B.
    destruct (snoc_split _ _ _ _ _ (eq_sym E)) as [[E1 [E2 E3]]|[r' [E1 E2]]]; subst.
    + exact (R B).
    + exact (M1 h d0 r' eq_refl B).
  - intros h rest E Nt.
    destruct (prefix_split _ _ _ _ (eq_sym E)) as [[E1 _]|[r' E1]]; subst.
    + exact (N Nt).
    + exact (M2 h r' eq_refl Nt).
Qed.

Lemma r_at_the_last t d :
  rmeets (t ++ [d]) -> (forall d', In d' (t ++ [d]) -> given_bytes d') ->
  rrule (rstands t) d.
Proof. intros [H _] B. exact (H t d [] eq_refl B). Qed.

Lemma rstands_app t l : rstands (t ++ l) = fold_left rnext l (rstands t).
Proof. unfold rstands. apply fold_left_app. Qed.

Definition rwithheld (W0 : list Z) (a : answer) (r : Z) : answer :=
  {| ret := r; used := used a; written := []; asked := false;
     total_in := total_in a; total_out := length W0; adler := 0 |}.

Lemma raw_may_withhold h U0 W0 c a r :
  in_raw_data h U0 W0 c a ->
  ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
  used a = length (given c) ->
  (forall data, ~ raw_after_dict h U0 data) ->
  match how c with
  | Finish => r = Z_BUF_ERROR
  | _ => r = Z_OK /\ 0 < used a
  end ->
  in_raw_data h U0 W0 c (rwithheld W0 a r).
Proof.
  unfold in_raw_data, rwithheld, taken. cbv zeta.
  cbn [ret used written asked fst snd].
  intros (Ha & Hr & Hu & Hw & Hb & D6 & He & Hx & Hn & Hf & Hs & Hall & H13 & H24)
    Er St N0 F.
  assert (R : r = Z_OK \/ r = Z_BUF_ERROR) by (destruct (how c); tauto).
  assert (NE : ret a <> Z_STREAM_END) by (destruct Er as [E|E]; rewrite E; zne).
  split; [reflexivity|].
  split; [tauto|].
  split; [exact Hu|].
  split; [cbn; lia|].
  split; [constructor|].
  split.
  { intros more data B. destruct (D6 more data B) as [rest X].
    exists (written a ++ rest). rewrite app_nil_r, X, <- app_assoc. reflexivity. }
  split. { intro X. exfalso. destruct R as [R|R]; rewrite R in X; zne. }
  split. { intro X. exfalso. destruct R as [R|R]; rewrite R in X; zne. }
  split; [exact Hn|].
  split.
  { destruct (how c).
    - destruct F as [F1 F2]. split; [intros _; left; exact F2|].
      intro X. exfalso. rewrite F1 in X. zne.
    - destruct F as [F1 F2]. split; [intros _; left; exact F2|].
      intro X. exfalso. rewrite F1 in X. zne.
    - rewrite F. zne. }
  split. { intros _. left. exact St. }
  split.
  { intros rest extra data Eg Bd Ld.
    destruct (Hall rest extra data Eg Bd Ld) as [X _]. exfalso. exact (NE X). }
  split.
  { destruct (how c);
      [intros data B; exfalso; exact (N0 data B) ..| exact I]. }
  intros _ L. exfalso. lia.
Qed.

Lemma rwithheld_counts U0 W0 c a r :
  the_raw_counters U0 W0 c a -> the_raw_counters U0 W0 c (rwithheld W0 a r).
Proof.
  unfold the_raw_counters, rwithheld, taken.
  cbn [ret used written asked total_in total_out adler fst snd].
  intros (A & _). rewrite !app_nil_r. split; [exact A | reflexivity].
Qed.

Definition rstall_ans (U W : list Z) : answer :=
  {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
     total_in := length U; total_out := length W; adler := 0 |}.

Definition rstall (U W : list Z) (rm : nat) (f : flush) : did :=
  Inflated (cl [] rm f) (rstall_ans U W).

Lemma raw_may_stall h U W rm f :
  (forall more data, raw_after_dict h (U ++ more) data -> exists rest, data = W ++ rest) ->
  (forall n data, n <= length U -> raw_after_dict h (firstn n U) data -> n = length U) ->
  (forall data, ~ raw_after_dict h U data) ->
  in_raw_data h U W (cl [] rm f) (rstall_ans U W) /\
  the_raw_counters U W (cl [] rm f) (rstall_ans U W).
Proof.
  intros D6 Hn N.
  unfold in_raw_data, the_raw_counters, taken, cl, rstall_ans. cbv zeta.
  cbn [ret used written asked total_in total_out adler fst snd given room how
       firstn].
  rewrite !app_nil_r.
  split.
  - split; [reflexivity|].
    split; [right; left; reflexivity|].
    split; [cbn; lia|].
    split; [cbn; lia|].
    split; [constructor|].
    split; [exact D6|].
    split; [intro X; exfalso; zne|].
    split; [intro X; exfalso; zne|].
    split; [exact Hn|].
    split.
    { destruct f; [split; [intro X; exfalso; zne | intros _; now split] ..| zne]. }
    split; [intros _; left; reflexivity|].
    split.
    { intros rest extra data Eg Bd Ld. exfalso.
      symmetry in Eg. apply app_eq_nil in Eg. destruct Eg as [Eg _]. subst rest.
      rewrite app_nil_r in Bd. exact (N data Bd). }
    split.
    { destruct f; [intros data B; exfalso; exact (N data B) ..| exact I]. }
    intros _ L. exfalso. cbn in L. lia.
  - split; reflexivity.
Qed.

Lemma rgoes_stalled h U W rm f :
  rgoes h U W (cl [] rm f) (rstall_ans U W) = RGoing h U W.
Proof. unfold rgoes, taken, rstall_ans, cl. cbn. now rewrite !app_nil_r. Qed.

Lemma rstalls_for_ever t h U W rm f n :
  rmeets t -> rstands t = RGoing h U W ->
  in_raw_data h U W (cl [] rm f) (rstall_ans U W) /\
  the_raw_counters U W (cl [] rm f) (rstall_ans U W) ->
  rmeets (t ++ repeat (rstall U W rm f) n) /\
  rstands (t ++ repeat (rstall U W rm f) n) = RGoing h U W.
Proof.
  intros M St R. induction n as [|n [IHm IHs]].
  - cbn [repeat]. rewrite app_nil_r. split; assumption.
  - assert (E : t ++ repeat (rstall U W rm f) (S n)
                = (t ++ repeat (rstall U W rm f) n) ++ [rstall U W rm f]).
    { cbn [repeat]. rewrite repeat_cons. now rewrite app_assoc. }
    rewrite E.
    assert (S' : rstands ((t ++ repeat (rstall U W rm f) n) ++ [rstall U W rm f])
                 = RGoing h U W).
    { rewrite rstands_app, IHs. cbn [fold_left]. unfold rstall. cbn [rnext].
      apply rgoes_stalled. }
    split; [|exact S'].
    apply rmeets_snoc; [exact IHm | intros _; rewrite IHs; exact R |].
    intro N. rewrite S' in N. contradiction N.
Qed.

(** ** The stream: zlib's raw [deflate] with the dictionary [XYZ], the
    data [XYZXYZ], a sync flush, then [abc] and the end. *)
Definition xyz : list Z := [88; 89; 90]%Z.
Definition rpart1 : list Z := [138; 0; 35; 0; 0; 0; 0; 255; 255]%Z.
Definition rtail5 : list Z := [75; 76; 74; 6; 0]%Z.
Definition xyzxyz : list Z := [88; 89; 90; 88; 89; 90]%Z.

Definition rgave : did := Gave xyz true Z_OK true.
Definition rpre : list did := [rgave].
Definition rpre_ops : list op := [OGive xyz true].

Definition rfans (ops : list op) : answer :=
  match frun_r ops with
  | Some t => match last t rgave with
              | Inflated _ a => a
              | Gave _ _ _ _ => dummy
              end
  | None => dummy
  end.

Lemma rpre_meets : rmeets rpre.
Proof. apply (frun_rmeets rpre_ops). vm_compute. reflexivity. Qed.

Lemma rpre_stands : rstands rpre = RGoing xyz [] [].
Proof. vm_compute. reflexivity. Qed.

Lemma xyz_bytes : all_bytes xyz.
Proof. unfold xyz. repeat constructor; lia. Qed.

Lemma r_of_the_function c a :
  frun_r (rpre_ops ++ [OInf c]) = Some (rpre ++ [Inflated c a]) ->
  all_bytes (given c) ->
  in_raw_data xyz [] [] c a /\ the_raw_counters [] [] c a.
Proof.
  intros H B. pose proof (frun_rmeets _ _ H) as M.
  apply r_at_the_last in M.
  - rewrite rpre_stands in M. exact M.
  - intros d' I'. apply in_app_or in I'. destruct I' as [[<-|[]]|[<-|[]]].
    + exact xyz_bytes.
    + exact B.
Qed.

Definition rc_end : call := cl (rpart1 ++ rtail5) 64 No_flush.
Definition ra_end : answer := Eval vm_compute in rfans (rpre_ops ++ [OInf rc_end]).

Lemma r_whole : raw_after_dict xyz (rpart1 ++ rtail5) (written ra_end).
Proof.
  assert (R : in_raw_data xyz [] [] rc_end ra_end /\ the_raw_counters [] [] rc_end ra_end)
    by (apply r_of_the_function; [vm_compute; reflexivity | some_bytes]).
  destruct R as [(_ & _ & _ & _ & _ & _ & He & _) _].
  exact (He eq_refl).
Qed.

Lemma r_not_all_in P Q :
  P ++ Q = rpart1 -> forall data, ~ raw_after_dict xyz P data.
Proof.
  intros EP data A.
  assert (E' : P ++ (Q ++ rtail5) = (rpart1 ++ rtail5) ++ []).
  { rewrite app_nil_r, <- EP, <- !app_assoc. reflexivity. }
  destruct (two_after xyz _ _ _ _ _ _ xyz_bytes A r_whole E') as [Ec _].
  pose proof (f_equal (@length Z) EP) as L1.
  pose proof (f_equal (@length Z) Ec) as L3.
  rewrite length_app in L1.
  change (length rpart1) with 9 in L1.
  change (length (rpart1 ++ rtail5)) with 14 in L3. lia.
Qed.

Definition rc1 : call := cl rpart1 64 Sync_flush.
Definition ra1 : answer := Eval vm_compute in rfans (rpre_ops ++ [OInf rc1]).

Example raw_zlib_writes_it : (ret ra1, used ra1, written ra1) = (Z_OK, 9, xyzxyz).
Proof. reflexivity. Qed.

Lemma r_rule_1 : in_raw_data xyz [] [] rc1 ra1 /\ the_raw_counters [] [] rc1 ra1.
Proof. apply r_of_the_function; [vm_compute; reflexivity | some_bytes]. Qed.

Definition rholds : did := Inflated rc1 (rwithheld [] ra1 Z_OK).

Lemma rholds_rule : rrule (rstands rpre) rholds.
Proof.
  rewrite rpre_stands. unfold rholds. cbn [rrule].
  destruct r_rule_1 as [R C]. split.
  - apply raw_may_withhold.
    + exact R.
    + left. reflexivity.
    + reflexivity.
    + exact (r_not_all_in [] rpart1 eq_refl).
    + split; [reflexivity | apply Nat.ltb_lt; reflexivity].
  - apply rwithheld_counts. exact C.
Qed.

Lemma rholds_stands : rstands (rpre ++ [rholds]) = RGoing xyz rpart1 [].
Proof. vm_compute. reflexivity. Qed.

Lemma rholds_meets : rmeets (rpre ++ [rholds]).
Proof.
  apply rmeets_snoc; [exact rpre_meets | intros _; apply rholds_rule |].
  intro N. rewrite rholds_stands in N. contradiction N.
Qed.

Theorem raw_flushed_data_is_withheld (rm n : nat) (f : flush) :
  rmeets (rpre ++ [rholds] ++ repeat (rstall rpart1 [] rm f) n).
Proof.
  rewrite app_assoc.
  apply (rstalls_for_ever _ xyz rpart1 [] rm f n);
    [exact rholds_meets | exact rholds_stands |].
  destruct r_rule_1 as [(_ & _ & _ & _ & _ & _ & _ & _ & Hn & _) _].
  apply raw_may_stall.
  - intros more data _. exists data. reflexivity.
  - exact Hn.
  - exact (r_not_all_in rpart1 [] (app_nil_r _)).
Qed.

