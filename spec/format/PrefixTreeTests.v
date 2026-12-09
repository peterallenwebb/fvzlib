(** * A prefix code as a binary tree, on examples (Layer 1)

    [PrefixTree.v] writes down the tree by which RFC 1951, section 3.2.1,
    defines a prefix code, and [PrefixTreeFacts.v] proves that the codes of
    a full list of code lengths are the codes of such a tree, and that
    the lengths of the codes of such a tree are full.  This file
    looks at particular trees and lists.  Rocq checks each example when it
    compiles the file.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateTests DeflateDecode
  DeflateCodeFacts PrefixTree PrefixTreeFacts.
Import ListNotations.

(** ** The example of section 3.2.1

<<
                          /\              Symbol    Code
                         0  1             ------    ----
                        /    \                A      00
                       /\     B               B       1
                      0  1                    C     011
                     /    \                   D     010
                    A     /\
                         0  1
                        /    \
                       D      C
>>
    The symbols A, B, C and D are 0, 1, 2 and 3. *)
Definition rfc_tree : tree :=
  Node (Node (Leaf 0) (Node (Leaf 3) (Leaf 2))) (Leaf 1).

(** The codes of the tree, computed, are those of the RFC's table. *)
Example rfc_tree_codes :
  tree_codes rfc_tree
  = [(0, [false; false]);
     (3, [false; true; false]);
     (2, [false; true; true]);
     (1, [true])].
Proof. reflexivity. Qed.

(** The same by the definition, with no function between. *)
Example rfc_tree_code_of_each :
  tree_code rfc_tree 0 [false; false] /\
  tree_code rfc_tree 1 [true] /\
  tree_code rfc_tree 2 [false; true; true] /\
  tree_code rfc_tree 3 [false; true; false].
Proof. repeat split; repeat constructor. Qed.

(** Its leaves correspond one-for-one with the four symbols. *)
Example rfc_tree_is_for_four : tree_for (fun s => s < 4) rfc_tree.
Proof.
  split.
  - repeat constructor; cbn; lia.
  - intro s. cbn. lia.
Qed.

(** ** The same lengths, as the format codes them

    The tree above is a prefix code, and it is not the code that the
    format gives to its lengths, which are 2, 1, 3 and 3.  Section 3.2.2
    says so: "Following this rule, we would recode the tree above as
    follows, assuming that the order of the alphabet is ABCD":

<<
            Symbol  Code
            ------  ----
            A       10
            B       0
            C       110
            D       111
>>
*)
Example recoded_lengths_are_full : full 3 [2; 1; 3; 3].
Proof. split; [repeat constructor | reflexivity]. Qed.

Example recoded :
  map (code [2; 1; 3; 3]) [0; 1; 2; 3]
  = [Some [true; false]; Some [false];
     Some [true; true; false]; Some [true; true; true]].
Proof. vm_compute. reflexivity. Qed.

(** The tree that the proof of the theorem makes for these lengths has
    those codes. *)
Example recoded_tree :
  tree_from [2; 1; 3; 3] 3 0 0
  = Node (Leaf 1) (Node (Leaf 0) (Node (Leaf 2) (Leaf 3))).
Proof. vm_compute. reflexivity. Qed.

Example recoded_tree_codes :
  tree_codes (tree_from [2; 1; 3; 3] 3 0 0)
  = [(1, [false]); (0, [true; false]);
     (2, [true; true; false]); (3, [true; true; true])].
Proof. vm_compute. reflexivity. Qed.

(** ** Codes of the format

    The tree for the fixed distance code has 32 leaves, and the code of
    each in the tree is the code [Deflate.code] gives it.  Computed,
    without the theorem.  The same for the example of section 3.2.2. *)
Definition same_code (lens : list nat) (p : nat * list bool) : bool :=
  match code lens (fst p) with
  | Some c => (length c =? length (snd p)) && starts_with c (snd p)
  | None => false
  end.

Example fixed_dist_tree :
  let codes := tree_codes (tree_from fixed_dist 15 0 0) in
  length codes = 32 /\ forallb (same_code fixed_dist) codes = true.
Proof. vm_compute. split; reflexivity. Qed.

Example example_tree :
  let codes := tree_codes (tree_from example_lengths 4 0 0) in
  length codes = 8 /\ forallb (same_code example_lengths) codes = true.
Proof. vm_compute. split; reflexivity. Qed.

(** The fixed literal and length code has 288 symbols.  For it the tree
    is not computed here, which takes a minute.  The theorem gives it. *)
Example fixed_litlen_is_a_tree :
  exists t,
    tree_for (fun n => nth n fixed_litlen 0 <> 0) t /\
    forall n c, tree_code t n c <-> code fixed_litlen n = Some c.
Proof. apply (full_code_is_a_tree 15), fixed_litlen_full. Qed.

(** ** Lengths that leave a code unused have no tree

    Reading note R1.  The RFC allows a distance code that is a single code
    of one bit, "with one unused code".  Those lengths fit, so the code is
    a prefix code in the sense of [prefix_free].  It is not the code of
    any tree of section 3.2.1, where a node that is not a leaf has two
    edges below it.  So the theorem needs [full]. *)
Lemma node_has_two_labels (zero one : tree) :
  2 <= length (labels (Node zero one)).
Proof.
  assert (H : forall t, 1 <= length (labels t)).
  { induction t as [s|a IHa b IHb]; cbn [labels length];
      [|rewrite length_app]; lia. }
  cbn [labels]. rewrite length_app.
  pose proof (H zero). pose proof (H one). lia.
Qed.

Example one_code_of_one_bit : code [1] 0 = Some [false].
Proof. reflexivity. Qed.

Example one_code_of_one_bit_is_a_distance_code : distance_code [1].
Proof.
  right. left. exists 0. split; [reflexivity|].
  intros [|m] H; [contradiction | destruct m; reflexivity].
Qed.

Example one_code_of_one_bit_fits : fits 15 [1].
Proof. apply distance_code_fits, one_code_of_one_bit_is_a_distance_code. Qed.

Example one_code_of_one_bit_has_no_tree (t : tree) :
  ~ (tree_for (fun n => nth n [1] 0 <> 0) t /\
     forall n c, tree_code t n c <-> code [1] n = Some c).
Proof.
  intros [[Hnodup Hlabels] Hcodes].
  destruct t as [s|zero one].
  - (* a single leaf: its code has no bits *)
    assert (H : tree_code (Leaf s) s []) by constructor.
    apply Hcodes in H. destruct s as [|[|s]]; discriminate.
  - (* a node: two leaves, and one symbol for them *)
    pose proof (node_has_two_labels zero one) as Hlen.
    destruct (labels (Node zero one)) as [|a [|b rest]] eqn:E;
      cbn [length] in Hlen; try lia.
    assert (Ha : a = 0).
    { assert (H : nth a [1] 0 <> 0) by (apply Hlabels; now left).
      destruct a as [|[|a]]; [reflexivity | |]; now contradiction H. }
    assert (Hb : b = 0).
    { assert (H : nth b [1] 0 <> 0) by (apply Hlabels; right; now left).
      destruct b as [|[|b]]; [reflexivity | |]; now contradiction H. }
    subst a b. inversion Hnodup as [|x l Hnotin _]. apply Hnotin. now left.
Qed.

(** ** The lengths of the codes of a tree are full

    The other direction, [tree_lengths_are_full].  The tree of section
    3.2.1 does not have the codes that the format gives its lengths, as
    seen above.  Its lengths are full all the same: the theorem asks for
    the lengths of the codes of a tree, and not for the codes. *)
Example rfc_tree_lengths :
  forall n c, tree_code rfc_tree n c -> length c = nth n [2; 1; 3; 3] 0.
Proof.
  intros n c H. apply tree_codes_ok in H. cbn in H.
  destruct H as [E|[E|[E|[E|[]]]]]; injection E as <- <-; reflexivity.
Qed.

Example rfc_tree_lengths_are_full : full 3 [2; 1; 3; 3].
Proof.
  apply (tree_lengths_are_full 3 [2; 1; 3; 3] rfc_tree).
  - repeat constructor.
  - split.
    + repeat constructor; cbn; lia.
    + intro s. destruct s as [|[|[|[|[|s]]]]]; cbn; lia.
  - exact rfc_tree_lengths.
Qed.

(** A tree that is one leaf gives its symbol a code of no bits.  No list
    of lengths says that of a symbol that has a code, so the theorem has
    nothing to say of such a tree. *)
Example one_leaf_has_no_lengths (s : nat) (lens : list nat) :
  ~ (tree_for (fun n => nth n lens 0 <> 0) (Leaf s) /\
     forall n c, tree_code (Leaf s) n c -> length c = nth n lens 0).
Proof.
  intros [[_ Hlabels] Hlen].
  assert (H : nth s lens 0 <> 0) by (apply Hlabels; now left).
  apply H. symmetry. exact (Hlen s [] (code_leaf s)).
Qed.

(** With both directions, that a list is not full says that it has no
    tree.  The single code of one bit again, this time from the count of
    its space. *)
Example one_code_of_one_bit_is_not_full (max : nat) : ~ full max [1].
Proof.
  intros [Hall H]. inversion Hall as [|l ls Hle _]. subst.
  unfold space_used in H. cbn [map list_sum fold_right] in H.
  destruct max as [|m]; [lia|].
  replace (S m - 1) with m in H by lia. rewrite Nat.pow_succ_r' in H.
  pose proof (Nat.pow_nonzero 2 m ltac:(discriminate)). lia.
Qed.

Example one_code_of_one_bit_has_no_tree_again :
  ~ exists t,
      tree_for (fun n => nth n [1] 0 <> 0) t /\
      forall n c, tree_code t n c <-> code [1] n = Some c.
Proof.
  intro H. apply (one_code_of_one_bit_is_not_full 15).
  apply (full_exactly_a_tree 15 [1]); [repeat constructor | exact H].
Qed.
