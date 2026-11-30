(** Folding lists without a unit

    [fold_tree op u l] combines the elements of [l] with [op], nested to the
    right, and returns [u] only for the empty list, so a one-element list
    folds to its element on the nose.  It is the fold behind the evaluation
    functions of the free structures ([MSet.eval], [SMS.eval], [Poly.eval],
    [Frac.eval], [FFun.eval], [Vec.eval]), which must send a generator to its
    image exactly.

    A map that turns [op] into [op'] commutes with the fold on the nose
    ([fold_tree_hom]).  Up to an equivalence [R] for which [op] is a
    commutative monoid operation with unit [u], the fold agrees with [foldr]
    ([fold_tree_foldr]), turns concatenation into [op] ([fold_tree_app]) and
    ignores the order of the elements ([fold_tree_perm]).

    The file also gathers the abelian-group facts up to an equivalence used
    by the laws of these evaluations ([RightInv], [inv_op], [op_cancel]). *)

From mathcomp Require Import ssreflect.
From stdpp Require Import list.
From Stdlib Require Import Setoid Morphisms.

Section FoldTree.

Context {A : Type}.

Implicit Types (op : A → A → A) (u x y : A) (l : list A).

Fixpoint fold_tree_ne op x l : A :=
  if l is y :: l then op x (fold_tree_ne op y l) else x.

Definition fold_tree op u l : A :=
  if l is x :: l then fold_tree_ne op x l else u.

Lemma fold_tree_nil op u : fold_tree op u [] = u.
Proof. by []. Qed.

Lemma fold_tree_singleton op u x : fold_tree op u [x] = x.
Proof. by []. Qed.

Lemma fold_tree_cons_cons op u x y l :
  fold_tree op u (x :: y :: l) = op x (fold_tree op u (y :: l)).
Proof. by []. Qed.

Lemma fold_tree_ind (P : A → Prop) op u l :
  P u → (∀ x, x ∈ l → P x) → (∀ a b, P a → P b → P (op a b)) →
  P (fold_tree op u l).
Proof.
move=> Pu Pl Pop; case: l Pl => [|x l] //= Pl.
elim: l x Pl => [|y l IH] x Pl /=.
  by apply: Pl; exact: list_elem_of_here.
apply: Pop; first by apply: Pl; exact: list_elem_of_here.
by apply: IH => z zl; apply: Pl; exact: list_elem_of_further.
Qed.

End FoldTree.

Lemma fold_tree_hom {A B} (h : A → B) (op : A → A → A) (op' : B → B → B) u l :
  (∀ a b, h (op a b) = op' (h a) (h b)) →
  h (fold_tree op u l) = fold_tree op' (h u) (h <$> l).
Proof.
move=> hop; case: l => [|x l] //=.
by elim: l x => [|y l IH] x //=; rewrite hop IH.
Qed.

(** ** Commutative monoids up to an equivalence *)

Section Monoid.

Context {A : Type}.

Context {R : relation A} `{!Equivalence R}.
Context {op : A → A → A} {u : A}.
Context `{!Proper (R ==> R ==> R) op}.
Context `{!Assoc R op, !Comm R op, !LeftId R u op}.

Local Infix "≈" := R (at level 70).

#[local] Instance op_right_id : RightId R u op.
Proof. by move=> x; rewrite (comm op) (left_id u op). Qed.

Lemma fold_tree_ne_foldr x l : fold_tree_ne op x l ≈ op x (foldr op u l).
Proof.
elim: l x => [|y l IH] x /=; first by rewrite (right_id u op).
by rewrite IH.
Qed.

Lemma fold_tree_foldr l : fold_tree op u l ≈ foldr op u l.
Proof. by case: l => [|x l] //=; exact: fold_tree_ne_foldr. Qed.

Lemma fold_tree_cons x l : fold_tree op u (x :: l) ≈ op x (fold_tree op u l).
Proof. by rewrite !fold_tree_foldr. Qed.

Lemma fold_tree_app l1 l2 :
  fold_tree op u (l1 ++ l2) ≈ op (fold_tree op u l1) (fold_tree op u l2).
Proof.
rewrite !fold_tree_foldr.
elim: l1 => [|x l1 IH] /=; first by rewrite (left_id u op).
by rewrite IH (assoc op).
Qed.

Lemma fold_tree_perm l1 l2 : l1 ≡ₚ l2 → fold_tree op u l1 ≈ fold_tree op u l2.
Proof.
rewrite !fold_tree_foldr.
elim=> {l1 l2} [|x l1 l2 _ IH|x y l|l1 l2 l3 _ IH1 _ IH2] /=.
- done.
- by rewrite IH.
- by rewrite !(assoc op) (comm op x y).
- by rewrite IH1 IH2.
Qed.

Lemma op_interchange a b c d : op (op a b) (op c d) ≈ op (op a c) (op b d).
Proof.
rewrite -!(assoc op) (assoc op b c d) (comm op b c).
by rewrite -(assoc op c b d).
Qed.

Lemma fold_tree_ext {B} (f g : B → A) (l : list B) :
  (∀ x, x ∈ l → f x ≈ g x) →
  fold_tree op u (f <$> l) ≈ fold_tree op u (g <$> l).
Proof.
rewrite !fold_tree_foldr; elim: l => [|x l IH] //= h.
have hl : ∀ y, y ∈ l → f y ≈ g y.
  by move=> y yl; apply: h; exact: list_elem_of_further.
by rewrite (h x (list_elem_of_here _ _)) (IH hl).
Qed.

Lemma fold_tree_unit l : (∀ x, x ∈ l → x ≈ u) → fold_tree op u l ≈ u.
Proof.
rewrite fold_tree_foldr; elim: l => [|x l IH] //= h.
have hl : ∀ y, y ∈ l → y ≈ u.
  by move=> y yl; apply: h; exact: list_elem_of_further.
by rewrite (h x (list_elem_of_here _ _)) (IH hl) (left_id u op).
Qed.

Lemma fold_tree_op {B} (f g : B → A) (l : list B) :
  fold_tree op u ((λ x, op (f x) (g x)) <$> l) ≈
  op (fold_tree op u (f <$> l)) (fold_tree op u (g <$> l)).
Proof.
rewrite !fold_tree_foldr; elim: l => [|x l IH] /=.
  by rewrite (left_id u op).
by rewrite IH op_interchange.
Qed.

End Monoid.

Lemma fold_tree_hom_equiv {A B} (R' : relation B) `{!Equivalence R'}
    (h : A → B) (op : A → A → A) (op' : B → B → B) (u : A) (u' : B)
    `{!Proper (R' ==> R' ==> R') op'} (l : list A) :
  (∀ a b, R' (h (op a b)) (op' (h a) (h b))) → R' (h u) u' →
  R' (h (fold_tree op u l)) (fold_tree op' u' (h <$> l)).
Proof.
move=> hop hu; case: l => [|x l] //=.
elim: l x => [|y l IH] x /=; first reflexivity.
by rewrite hop (IH y).
Qed.

(** ** Abelian groups up to an equivalence

    [RightInv R u i op] states that [i x] is an inverse of [x] for [op], up
    to [R]; together with [Assoc], [Comm] and [LeftId] it makes [op] an
    abelian group operation up to [R]. *)

Class RightInv {A} (R : relation A) (u : A) (i : A → A) (op : A → A → A) :
    Prop :=
  right_inv x : R (op x (i x)) u.

Section Group.

Context {A : Type} {R : relation A} `{!Equivalence R}.
Context {op : A → A → A} {u : A} {i : A → A}.
Context `{!Proper (R ==> R ==> R) op, !Proper (R ==> R) i}.
Context `{!Assoc R op, !Comm R op, !LeftId R u op, !RightInv R u i op}.

Local Infix "≈" := R (at level 70).

Lemma group_right_id x : op x u ≈ x.
Proof. by rewrite (comm op) (left_id u op). Qed.

Lemma inv_unique x y : op x y ≈ u → y ≈ i x.
Proof.
move=> e; transitivity (op y (op x (i x))).
  by rewrite right_inv group_right_id.
by rewrite (assoc op) (comm op y) e (left_id u op).
Qed.

Lemma inv_unit : i u ≈ u.
Proof. by symmetry; apply: inv_unique; rewrite (left_id u op). Qed.

Lemma inv_inv x : i (i x) ≈ x.
Proof. by symmetry; apply: inv_unique; rewrite (comm op) right_inv. Qed.

Lemma inv_op x y : i (op x y) ≈ op (i x) (i y).
Proof.
symmetry; apply: inv_unique.
by rewrite op_interchange !right_inv (left_id u op).
Qed.

Lemma op_cancel x y z : op (op x z) (i (op y z)) ≈ op x (i y).
Proof.
rewrite inv_op op_interchange right_inv.
exact: group_right_id.
Qed.

End Group.
