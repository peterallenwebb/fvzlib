(** * A stream of stored blocks, and where its bytes are

    The contracts of the spikes before say a stream that is one stored
    block by fixed places: the header is the first byte and the data
    starts at the sixth.  In a stream of several blocks each block
    starts where the ones before end.

    Here a stream is given by a list of blocks, each a header byte and
    its data.  [stream_of] is the bytes of the stream and [data_of] the
    data it stands for.  The facts say where the bytes of one block are
    when the list is split around it, and how the two arrays are split
    in three for the copy.

    This is the contract's own wording.  Nothing here relates it to the
    specification. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays.
Require Import inflate_clight.

(** ** The stream

    A block is its header byte and its data. *)
Abbreviation block := (Z * list Z)%type (only parsing).
(* The four bytes after the header: the length, low byte first, and
   its one's complement, for a length that fits in 16 bits. *)
Definition lens_of (n : Z) : list Z :=
  lens (n mod 256) (n / 256) (255 - n mod 256) (255 - n / 256).
(* The bytes of a block, and of a stream of blocks. *)
Definition block_bytes (blk : block) : list Z :=
  fst blk :: lens_of (Zlength (snd blk)) ++ snd blk.
Definition stream_of (bs : list block) : list Z := concat (map block_bytes bs).
(* The data of a stream of blocks. *)
Definition data_of (bs : list block) : list Z := concat (map snd bs).
(* Numbers as the bytes that memory holds. *)
Abbreviation vals l := (map Vint (map Int.repr l)) (only parsing).

(** A block is in order when its header is a byte that says a stored
    block, and its data is not empty and fits a length of 16 bits. *)
Definition block_ok (blk : block) : Prop :=
  0 <= fst blk < 256 /\ stored_header (fst blk) /\ 0 < Zlength (snd blk) <= 65535.
(** A stream of stored blocks: there is at least one block, each is in
    order, and the last-block flag, bit 0 of the header, is set on the
    last block and on no other. *)
Fixpoint stored_blocks (bs : list block) : Prop :=
  match bs with
  | [] => False
  | blk :: rest =>
      block_ok blk /\
      match rest with
      | [] => Z.land (fst blk) 1 = 1
      | _ :: _ => Z.land (fst blk) 1 = 0 /\ stored_blocks rest
      end
  end.

(** ** Lists of blocks *)
Lemma stream_app a b : stream_of (a ++ b) = stream_of a ++ stream_of b.
Proof. unfold stream_of. rewrite map_app, concat_app. reflexivity. Qed.
Lemma data_app a b : data_of (a ++ b) = data_of a ++ data_of b.
Proof. unfold data_of. rewrite map_app, concat_app. reflexivity. Qed.
Lemma stream_cons blk rest :
  stream_of (blk :: rest) = block_bytes blk ++ stream_of rest.
Proof. reflexivity. Qed.
Lemma data_cons blk rest : data_of (blk :: rest) = snd blk ++ data_of rest.
Proof. reflexivity. Qed.
Lemma vals_app a b : vals (a ++ b) = vals a ++ vals b.
Proof. rewrite !map_app. reflexivity. Qed.
Lemma Zlength_vals l : Zlength (vals l) = Zlength l.
Proof. rewrite !Zlength_map. reflexivity. Qed.
Lemma Zlength_block_bytes blk : Zlength (block_bytes blk) = 5 + Zlength (snd blk).
Proof.
  unfold block_bytes, lens_of, lens. cbn [app]. rewrite !Zlength_cons. lia.
Qed.
Lemma Zlength_stream_at pre blk post :
  Zlength (stream_of (pre ++ blk :: post))
  = Zlength (stream_of pre) + 5 + Zlength (snd blk) + Zlength (stream_of post).
Proof.
  rewrite stream_app, stream_cons, !Zlength_app, Zlength_block_bytes. lia.
Qed.
Lemma Zlength_data_at pre blk post :
  Zlength (data_of (pre ++ blk :: post))
  = Zlength (data_of pre) + Zlength (snd blk) + Zlength (data_of post).
Proof. rewrite data_app, data_cons, !Zlength_app. lia. Qed.

(** ** A stream split around one block

    The block is in order, and its flag says whether blocks follow. *)
Lemma stored_blocks_tail x rest :
  rest <> [] -> stored_blocks (x :: rest) -> stored_blocks rest.
Proof.
  intros NE H. destruct rest; [ contradiction | ].
  destruct H as [_ [_ H]]. exact H.
Qed.
Lemma stored_blocks_at pre blk post :
  stored_blocks (pre ++ blk :: post) ->
  block_ok blk /\ (post = [] -> Z.land (fst blk) 1 = 1)
  /\ (post <> [] -> Z.land (fst blk) 1 = 0).
Proof.
  induction pre as [|x pre IH]; intro H.
  - cbn [app] in H. destruct H as [OK R]. split; [ exact OK | ].
    destruct post.
    + split; [ intros _; exact R | intros C; exfalso; apply C; reflexivity ].
    + destruct R as [R _]. split; [ intro C; discriminate C | intros _; exact R ].
  - apply IH. apply (stored_blocks_tail x); [ destruct pre; discriminate | exact H ].
Qed.

(** The four bytes of the lengths are bytes, the two numbers add up to
    65535, and the first is the length. *)
Lemma lens_of_facts n : 0 < n <= 65535 ->
  0 <= n mod 256 < 256 /\ 0 <= n / 256 < 256
  /\ 0 <= 255 - n mod 256 < 256 /\ 0 <= 255 - n / 256 < 256
  /\ n mod 256 + 256 * (n / 256) + (255 - n mod 256 + 256 * (255 - n / 256))
     = 65535
  /\ n = n mod 256 + 256 * (n / 256).
Proof.
  intro H.
  pose proof (Z.div_mod n 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound n 256 ltac:(lia)).
  assert (0 <= n / 256 < 256)
    by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  lia.
Qed.

(** ** Arrays split in three

    VST's fact, with the places of the second and third pieces said as
    the pointer moved on. *)
Lemma split3 sh (a b c : Z) (xs ys zs : list val) p :
  Zlength xs = a -> Zlength ys = b -> Zlength zs = c ->
  field_compatible (tarray tuchar (a + b + c)) [] p ->
  data_at sh (tarray tuchar (a + b + c)) (xs ++ ys ++ zs) p
  = (data_at sh (tarray tuchar a) xs p
     * (data_at sh (tarray tuchar b) ys (offset_val a p)
        * data_at sh (tarray tuchar c) zs (offset_val (a + b) p)))%logic.
Proof.
  intros A B C F.
  pose proof (Zlength_nonneg xs). pose proof (Zlength_nonneg ys).
  pose proof (Zlength_nonneg zs).
  unfold tarray.
  rewrite (split3_data_at_Tarray_tuchar sh (a + b + c) a (a + b)) by list_solve.
  fold (tarray tuchar (a + b + c)).
  rewrite !place_of by (assumption || lia).
  replace (a + b - a) with b by lia.
  replace (a + b + c - (a + b)) with c by lia.
  rewrite sepcon_assoc.
  f_equal; [ | f_equal ]; f_equal; list_solve.
Qed.

(** The input: what is before the data of a block, the data, and what
    is after. *)
Lemma input_split3 sh nin bs pre b d post I n R p :
  bs = pre ++ (b, d) :: post -> nin = Zlength (stream_of bs) ->
  I = Zlength (stream_of pre) -> n = Zlength d -> R = Zlength (stream_of post) ->
  field_compatible (tarray tuchar nin) [] p ->
  data_at sh (tarray tuchar nin) (vals (stream_of bs)) p
  = (data_at sh (tarray tuchar (I + 5)) (vals (stream_of pre ++ b :: lens_of n)) p
     * (data_at sh (tarray tuchar n) (vals d) (offset_val (I + 5) p)
        * data_at sh (tarray tuchar R) (vals (stream_of post))
            (offset_val (I + 5 + n) p)))%logic.
Proof.
  intros BS NIN EI EN ER F. subst bs.
  rewrite Zlength_stream_at in NIN. cbn [snd] in NIN.
  assert (nin = I + 5 + n + R) as E by lia.
  rewrite E in F |- *.
  replace (vals (stream_of (pre ++ (b, d) :: post)))
    with (vals (stream_of pre ++ b :: lens_of n) ++ vals d ++ vals (stream_of post)).
  - apply split3; try assumption.
    + rewrite Zlength_vals, Zlength_app, Zlength_cons. unfold lens_of, lens.
      rewrite !Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_vals. lia.
    + rewrite Zlength_vals. lia.
  - rewrite <- !vals_app. f_equal.
    rewrite stream_app, stream_cons. unfold block_bytes. cbn [fst snd].
    rewrite <- EN. rewrite <- !app_assoc. reflexivity.
Qed.

(** The output: what is known, room for the data of a block, and the
    rest.  And together again, once the data is there. *)
Lemma output_split3 sh m O n (known : list val) p :
  Zlength known = O -> 0 <= n -> O + n <= m ->
  field_compatible (tarray tuchar m) [] p ->
  data_at sh (tarray tuchar m) (known ++ Zrepeat Vundef (m - O)) p
  = (data_at sh (tarray tuchar O) known p
     * (data_at sh (tarray tuchar n) (Zrepeat Vundef n) (offset_val O p)
        * data_at sh (tarray tuchar (m - O - n)) (Zrepeat Vundef (m - O - n))
            (offset_val (O + n) p)))%logic.
Proof.
  intros K N M F.
  remember (m - O - n) as c eqn:EC.
  assert (0 <= c) as C by lia.
  replace (m - O) with (n + c) by lia.
  assert (m = O + n + c) as E by lia. clear EC. subst m.
  rewrite <- Zrepeat_app by lia.
  apply split3; try assumption; rewrite Zlength_Zrepeat; lia.
Qed.

Lemma output_joined3 sh m O n (known new : list val) p :
  Zlength known = O -> Zlength new = n -> O + n <= m ->
  field_compatible (tarray tuchar m) [] p ->
  (data_at sh (tarray tuchar O) known p
   * (data_at sh (tarray tuchar n) new (offset_val O p)
      * data_at sh (tarray tuchar (m - O - n)) (Zrepeat Vundef (m - O - n))
          (offset_val (O + n) p)))%logic
  = data_at sh (tarray tuchar m) ((known ++ new) ++ Zrepeat Vundef (m - O - n)) p.
Proof.
  intros K N M F.
  pose proof (Zlength_nonneg new).
  remember (m - O - n) as c eqn:EC.
  assert (0 <= c) as C by lia.
  assert (m = O + n + c) as E by lia. clear EC. subst m.
  rewrite <- app_assoc.
  symmetry. apply split3; try assumption. rewrite Zlength_Zrepeat; lia.
Qed.

(** Everything the proof uses about the block the loop is at. *)
Lemma at_block bs pre b d post nin nout :
  stored_blocks bs -> bs = pre ++ (b, d) :: post ->
  nin = Zlength (stream_of bs) -> nout = Zlength (data_of bs) ->
  (0 <= b < 256 /\ stored_header b /\ 0 < Zlength d <= 65535)
  /\ (post = [] -> Z.land b 1 = 1) /\ (post <> [] -> Z.land b 1 = 0)
  /\ 0 <= Zlength (stream_of pre) /\ 0 <= Zlength (data_of pre)
  /\ 0 <= Zlength (stream_of post) /\ 0 <= Zlength (data_of post)
  /\ nin = Zlength (stream_of pre) + 5 + Zlength d + Zlength (stream_of post)
  /\ nout = Zlength (data_of pre) + Zlength d + Zlength (data_of post).
Proof.
  intros SB BS NIN NOUT. subst bs.
  destruct (stored_blocks_at pre (b, d) post SB) as (OK & L1 & L0).
  rewrite Zlength_stream_at in NIN. rewrite Zlength_data_at in NOUT.
  cbn [fst snd] in *.
  pose proof (Zlength_nonneg (stream_of pre)).
  pose proof (Zlength_nonneg (data_of pre)).
  pose proof (Zlength_nonneg (stream_of post)).
  pose proof (Zlength_nonneg (data_of post)).
  repeat split; try assumption; apply OK.
Qed.

(** Once a block is done it joins the blocks before. *)
Lemma stream_snoc pre b d :
  Zlength (stream_of (pre ++ [(b, d)])) = Zlength (stream_of pre) + 5 + Zlength d.
Proof.
  rewrite Zlength_stream_at. cbn [snd].
  change (Zlength (stream_of [])) with 0. lia.
Qed.
Lemma data_snoc pre b d : data_of (pre ++ [(b, d)]) = data_of pre ++ d.
Proof. rewrite data_app. cbn. rewrite app_nil_r. reflexivity. Qed.

(** A stream has a first block. *)
Lemma stored_blocks_first bs :
  stored_blocks bs -> exists b d post, bs = (b, d) :: post.
Proof.
  destruct bs as [| [b d] post]; intro H; [ destruct H | eauto ].
Qed.

(** Where the header byte of the block is, and the four bytes of its
    lengths. *)
Lemma header_byte_at bs pre b d post :
  bs = pre ++ (b, d) :: post ->
  Znth (Zlength (stream_of pre)) (stream_of bs) = b.
Proof.
  intros ->. rewrite stream_app, app_Znth2 by lia.
  rewrite Z.sub_diag. reflexivity.
Qed.
Lemma length_byte_at bs pre b d post j :
  bs = pre ++ (b, d) :: post -> 0 <= j < 4 ->
  Znth (Zlength (stream_of pre) + (1 + j)) (stream_of bs)
  = Znth j (lens_of (Zlength d)).
Proof.
  intros -> J. rewrite stream_app, app_Znth2 by lia.
  replace (Zlength (stream_of pre) + (1 + j) - Zlength (stream_of pre))
    with (1 + j) by lia.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as C by lia.
  destruct C as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

(** ** Two streams

    One block of two bytes, and two blocks of three bytes and one.  The
    first shows that a stream as said here can exist, and the second
    that one of several blocks can. *)
Example one_block :
  stored_blocks [(1, [72; 105])]
  /\ stream_of [(1, [72; 105])] = [1; 2; 0; 253; 255; 72; 105]
  /\ data_of [(1, [72; 105])] = [72; 105].
Proof.
  repeat split; try reflexivity; try (cbn; lia).
Qed.
Example two_blocks :
  stored_blocks [(0, [1; 2; 3]); (1, [4])]
  /\ stream_of [(0, [1; 2; 3]); (1, [4])]
     = [0; 3; 0; 252; 255; 1; 2; 3; 1; 1; 0; 254; 255; 4]
  /\ data_of [(0, [1; 2; 3]); (1, [4])] = [1; 2; 3; 4].
Proof.
  repeat split; try reflexivity; try (cbn; lia).
Qed.
