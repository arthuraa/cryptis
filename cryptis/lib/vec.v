(** Vectors over rational functions

    [vec T V] is the vector space over the rational functions [Frac.frac V]
    with basis [T]: a finite map from basis elements to coordinates.  [add],
    [opp] and [scale] act coordinatewise, multiplying coordinates by scalars
    on the right ([lookup_add], [lookup_opp], [lookup_scale]); [basis k] is
    the coordinate vector of [k], and [ssum g s] adds up [g x] over a signed
    multiset [s] ([lookup_ssum]).

    [eval op u act f v] lifts [f] to the vector space: it combines
    [act r (f k)] over the coordinates [r] of [v], using [f k] itself for a
    coordinate [1], so that [eval op u act f (basis k) = f k] on the nose.
    Up to an equivalence for which [op] is an abelian group operation, and
    for coordinates on which [act] satisfies the laws of a scalar action, it
    is linear ([eval_add], [eval_opp], [eval_scale]).  Evaluating in [vec]
    itself, with [f := basis], is the identity ([eval_basis]). *)

From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From stdpp Require Import gmap list.
From Stdlib Require Import ZArith Ring Setoid Morphisms.
From cryptis.lib Require Import fold fmap mset sms poly poly_gcd frac.

Module Vec.

Abbreviation vec T V := (FMap.fmap T (Frac.frac V) Frac.zero).

Section Vec.

Context {T V : Type}.
Context `{EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}.
Context `{EqDecision V, Lexico V}
  `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)}.

Add Ring frac_ring : (Frac.frac_ring_theory (T := V)).

Implicit Types (k : T) (r : Frac.frac V) (v w : vec T V).

lock Definition add v w : vec T V :=
  FMap.cast (left_id Frac.zero Frac.add Frac.zero) (FMap.merge Frac.add v w).
lock Definition opp v : vec T V :=
  FMap.cast Frac.opp_zero (FMap.map Frac.opp v).
lock Definition scale r v : vec T V :=
  FMap.cast (Frac.mul_zero_l r) (FMap.map (λ f, Frac.mul f r) v).
Definition basis k : vec T V := {[k := Frac.one]}.

Lemma addE v w :
  add v w =
  FMap.cast (left_id Frac.zero Frac.add Frac.zero) (FMap.merge Frac.add v w).
Proof. by rewrite [add]unlock. Qed.

Lemma oppE v : opp v = FMap.cast Frac.opp_zero (FMap.map Frac.opp v).
Proof. by rewrite [opp]unlock. Qed.

Lemma scaleE r v :
  scale r v = FMap.cast (Frac.mul_zero_l r) (FMap.map (λ f, Frac.mul f r) v).
Proof. by rewrite [scale]unlock. Qed.

Lemma lookup_add v w k : add v w !!! k = Frac.add (v !!! k) (w !!! k).
Proof. by rewrite addE FMap.lookup_cast FMap.lookup_merge. Qed.

Lemma lookup_opp v k : opp v !!! k = Frac.opp (v !!! k).
Proof. rewrite oppE FMap.lookup_cast; exact: FMap.lookup_map. Qed.

Lemma lookup_scale r v k : scale r v !!! k = Frac.mul (v !!! k) r.
Proof.
rewrite scaleE FMap.lookup_cast.
exact: (FMap.lookup_map (λ f, Frac.mul f r)).
Qed.

Lemma lookup_basis k k' :
  basis k' !!! k = if bool_decide (k = k') then Frac.one else Frac.zero.
Proof. exact: FMap.lookup_singleton. Qed.

Lemma lookup_add_neq0 v w k :
  add v w !!! k ≠ Frac.zero → v !!! k ≠ Frac.zero ∨ w !!! k ≠ Frac.zero.
Proof.
rewrite lookup_add.
case: (decide (v !!! k = Frac.zero)) => [->|]; last by left.
by move=> nz; right=> e2; apply: nz; rewrite e2; ring.
Qed.

#[global] Instance add_assoc : Assoc (=@{vec T V}) add.
Proof. by move=> u v w; apply/FMap.fmap_eq => k; rewrite !lookup_add; ring. Qed.

#[global] Instance add_comm : Comm (=@{vec T V}) add.
Proof. by move=> v w; apply/FMap.fmap_eq => k; rewrite !lookup_add; ring. Qed.

#[global] Instance add_left_id : LeftId (=@{vec T V}) ∅ add.
Proof.
by move=> v; apply/FMap.fmap_eq => k; rewrite lookup_add FMap.lookup_empty;
  ring.
Qed.

#[global] Instance add_right_inv : RightInv (=@{vec T V}) ∅ opp add.
Proof.
move=> v; apply/FMap.fmap_eq => k.
by rewrite lookup_add lookup_opp FMap.lookup_empty; ring.
Qed.

Lemma scale_zero v : scale Frac.zero v = ∅.
Proof.
by apply/FMap.fmap_eq => k; rewrite lookup_scale FMap.lookup_empty; ring.
Qed.

Lemma scale_one v : scale Frac.one v = v.
Proof. by apply/FMap.fmap_eq => k; rewrite lookup_scale; ring. Qed.

Lemma scale_add_l a b v : scale (Frac.add a b) v = add (scale a v) (scale b v).
Proof.
by apply/FMap.fmap_eq => k; rewrite lookup_add !lookup_scale; ring.
Qed.

Lemma scale_add_r r v w : scale r (add v w) = add (scale r v) (scale r w).
Proof.
by apply/FMap.fmap_eq => k; rewrite !(lookup_scale, lookup_add); ring.
Qed.

Lemma scale_scale a r v : scale r (scale a v) = scale (Frac.mul a r) v.
Proof. by apply/FMap.fmap_eq => k; rewrite !lookup_scale; ring. Qed.

Lemma scale_singleton r k (x : Frac.frac V) :
  scale r {[k := x]} = {[k := Frac.mul x r]}.
Proof.
apply/FMap.fmap_eq => k'; rewrite lookup_scale !FMap.lookup_singleton.
by case: bool_decide => //; ring.
Qed.

End Vec.

Section SSum.

Context {A T V : Type}.
Context `{EqDecision A, Lexico A}
  `{!StrictOrder (@lexico A _), !TrichotomyT (@lexico A _)}.
Context `{EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}.
Context `{EqDecision V, Lexico V}
  `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)}.

Implicit Types (g : A → vec T V) (s : SMS.sms A).

Definition ssum g s : vec T V := SMS.eval add ∅ opp g s.

Lemma ssum_empty g : ssum g ∅ = ∅.
Proof. exact: SMS.eval_empty. Qed.

Lemma ssum_singleton g x : ssum g {[+ x +]} = g x.
Proof. exact: SMS.eval_singleton. Qed.

Lemma ssum_disj_union g s1 s2 : ssum g (s1 ⊎ s2) = add (ssum g s1) (ssum g s2).
Proof. exact: (SMS.eval_disj_union (R := eq)). Qed.

Lemma ssum_inv g s : ssum g (SMS.inv s) = opp (ssum g s).
Proof. exact: (SMS.eval_inv (R := eq)). Qed.

Lemma lookup_ssum g s k : ssum g s !!! k = Frac.ssum (λ x, g x !!! k) s.
Proof.
rewrite Frac.ssum_eval /ssum.
pose proof (SMS.eval_hom (λ v : vec T V, v !!! k) add Frac.add ∅ opp Frac.opp
  g (λ x, g x !!! k) s) as E.
rewrite E ?FMap.lookup_empty //.
- by move=> v w; rewrite lookup_add.
- by move=> v; rewrite lookup_opp.
Qed.

End SSum.

(** ** Evaluation

    [IsAction R op u act Q] says that [act] is an action of the scalars
    satisfying [Q] on [op], up to [R]; it is what [eval]'s linear laws need
    of the target. *)

Class IsAction {V : Type} `{EqDecision V, Lexico V}
    `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)} {U : Type}
    (R : relation U) (op : U → U → U) (u : U)
    (act : Frac.frac V → U → U) (Q : Frac.frac V → Prop) : Prop := {
  act_zero x : R (act Frac.zero x) u;
  act_one x : R (act Frac.one x) x;
  act_add a b x : Q a → Q b → R (act (Frac.add a b) x) (op (act a x) (act b x));
  act_op r x y : Q r → R (act r (op x y)) (op (act r x) (act r y));
  act_mul a r x : Q a → Q r → R (act r (act a x)) (act (Frac.mul a r) x);
  act_Q_opp r : Q r → Q (Frac.opp r);
}.

Section Eval.

Context {T V U : Type}.
Context `{EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}.
Context `{EqDecision V, Lexico V}
  `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)}.

Implicit Types (k : T) (r : Frac.frac V) (v w : vec T V).

lock Definition eval (op : U → U → U) (u : U) (act : Frac.frac V → U → U)
    (f : T → U) v : U :=
  FMap.eval op u
    (λ k r, if bool_decide (r = Frac.one) then f k else act r (f k)) v.

Lemma evalE op u act f v :
  eval op u act f v =
  FMap.eval op u
    (λ k r, if bool_decide (r = Frac.one) then f k else act r (f k)) v.
Proof. by rewrite [eval]unlock. Qed.

Lemma eval_empty op u act f : eval op u act f ∅ = u.
Proof. by rewrite evalE FMap.eval_empty. Qed.

Lemma eval_basis op u act f k : eval op u act f (basis k) = f k.
Proof.
pose proof (Frac.one_neq0 (T := V)) as n1.
rewrite evalE /basis (FMap.eval_singleton op u _ k _ n1).
by rewrite bool_decide_eq_true_2.
Qed.

Lemma eval_ind (P : U → Prop) op u act f v :
  P u → (∀ k r, (k, r) ∈ FMap.to_list v → P (f k)) →
  (∀ k r, (k, r) ∈ FMap.to_list v → P (act r (f k))) →
  (∀ a b, P a → P b → P (op a b)) →
  P (eval op u act f v).
Proof.
move=> Pu Pf Pa Pop; rewrite evalE; apply: FMap.eval_ind => // k r kr.
by case: bool_decide; [exact: Pf kr|exact: Pa kr].
Qed.

Section Linear.

Context {R : relation U} `{!Equivalence R}.
Context {op : U → U → U} {u : U} {i : U → U}.
Context `{!Proper (R ==> R ==> R) op, !Proper (R ==> R) i}.
Context `{!Assoc R op, !Comm R op, !LeftId R u op, !RightInv R u i op}.
Context {act : Frac.frac V → U → U} `{!∀ r, Proper (R ==> R) (act r)}.
Context {f : T → U} {Q : Frac.frac V → Prop}.
Context `{!IsAction R op u act Q}.

Local Infix "≈" := R (at level 70).

#[local] Lemma eval_act v :
  eval op u act f v ≈ FMap.eval op u (λ k r, act r (f k)) v.
Proof.
rewrite evalE; apply: FMap.eval_ext => k r _.
by case: bool_decide_reflect => [->|_]; [rewrite act_one|].
Qed.

#[local] Lemma act_opp r x : Q r → act (Frac.opp r) x ≈ i (act r x).
Proof.
move=> Qr; apply: inv_unique.
rewrite -(act_add r (Frac.opp r) x Qr (act_Q_opp r Qr)).
by rewrite Frac.add_opp_r act_zero.
Qed.

#[local] Lemma act_unit r : Q r → act r u ≈ u.
Proof.
move=> Qr; set a := act r u.
have e : a ≈ op a a by rewrite /a -act_op // (left_id u op).
transitivity (op (op a a) (i a)).
  by rewrite -(assoc op) right_inv group_right_id.
by rewrite -e right_inv.
Qed.

#[local] Lemma Q_lookup v k r : (∀ k, Q (v !!! k)) →
  (k, r) ∈ FMap.to_list v → Q r.
Proof. by move=> hv /FMap.elem_of_to_list [<- _]. Qed.

Lemma eval_add v w :
  (∀ k, Q (v !!! k)) → (∀ k, Q (w !!! k)) →
  eval op u act f (add v w) ≈ op (eval op u act f v) (eval op u act f w).
Proof.
move=> hv hw; rewrite !eval_act addE FMap.eval_cast.
apply: FMap.eval_merge => k.
- exact: act_zero.
- exact: act_zero.
- by rewrite (left_id Frac.zero Frac.add) act_zero.
- exact: act_add (hv k) (hw k).
Qed.

Lemma eval_opp v :
  (∀ k, Q (v !!! k)) → eval op u act f (opp v) ≈ i (eval op u act f v).
Proof.
move=> hv.
have hd : ∀ k, act (Frac.opp Frac.zero) (f k) ≈ u.
  by move=> k; rewrite Frac.opp_zero act_zero.
rewrite !eval_act oppE FMap.eval_cast.
rewrite (FMap.eval_map Frac.opp (λ k r, act r (f k)) v hd).
transitivity (FMap.eval op u (λ k r, i (act r (f k))) v).
  apply: FMap.eval_ext => k r kr; apply: act_opp.
  exact: (Q_lookup _ _ _ hv kr).
symmetry; apply: FMap.eval_hom_equiv; first by move=> a b; exact: inv_op.
exact: inv_unit.
Qed.

Lemma eval_scale r v :
  Q r → (∀ k, Q (v !!! k)) →
  eval op u act f (scale r v) ≈ act r (eval op u act f v).
Proof.
move=> Qr hv.
have hd : ∀ k, act (Frac.mul Frac.zero r) (f k) ≈ u.
  by move=> k; rewrite Frac.mul_zero_l act_zero.
rewrite !eval_act scaleE FMap.eval_cast.
rewrite (FMap.eval_map (λ a, Frac.mul a r) (λ k a, act a (f k)) v hd).
transitivity (FMap.eval op u (λ k a, act r (act a (f k))) v).
  apply: FMap.eval_ext => k a ka; symmetry; apply: act_mul => //.
  exact: (Q_lookup _ _ _ hv ka).
symmetry; apply: FMap.eval_hom_equiv; first by move=> a b; exact: act_op.
exact: act_unit.
Qed.

End Linear.

End Eval.

Lemma eval_hom {T V U U' : Type} `{EqDecision T, Lexico T}
    `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}
    `{EqDecision V, Lexico V}
    `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)}
    (h : U → U') (op : U → U → U) (op' : U' → U' → U') (u : U)
    (act : Frac.frac V → U → U) (act' : Frac.frac V → U' → U')
    (f : T → U) (g : T → U') (v : vec T V) :
  (∀ a b, h (op a b) = op' (h a) (h b)) →
  (∀ k r, (k, r) ∈ FMap.to_list v → h (f k) = g k) →
  (∀ k r, (k, r) ∈ FMap.to_list v → h (act r (f k)) = act' r (g k)) →
  h (eval op u act f v) = eval op' (h u) act' g v.
Proof.
move=> hop hf ha; rewrite !evalE; apply: FMap.eval_hom => // k r kr.
by case: bool_decide; [exact: hf kr|exact: ha kr].
Qed.

Section BasisId.

Context {T V : Type} `{EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}
  `{EqDecision V, Lexico V}
  `{!StrictOrder (@lexico V _), !TrichotomyT (@lexico V _)}.

Add Ring frac_ring_V : (Frac.frac_ring_theory (T := V)).

Lemma eval_basis_id (v : vec T V) : eval add ∅ scale basis v = v.
Proof.
have ? : Assoc (=@{Frac.frac V}) Frac.add by move=> ???; ring.
have ? : Comm (=@{Frac.frac V}) Frac.add by move=> ??; ring.
have ? : LeftId (=@{Frac.frac V}) Frac.zero Frac.add by move=> ?; ring.
apply/FMap.fmap_eq => k'; rewrite evalE.
have hop : ∀ w1 w2 : vec T V,
    add w1 w2 !!! k' = Frac.add (w1 !!! k') (w2 !!! k').
  by move=> w1 w2; exact: lookup_add.
have hg : ∀ k r, (k, r) ∈ FMap.to_list v →
    (if bool_decide (r = Frac.one) then basis k else scale r (basis k)) !!! k' =
    (if bool_decide (k' = k) then r else Frac.zero).
  move=> k r _; case: bool_decide_reflect => [->|_];
    rewrite ?lookup_scale lookup_basis; by case: bool_decide; ring.
rewrite (FMap.eval_hom (λ w : vec T V, w !!! k') add Frac.add ∅
  (λ k r, if bool_decide (r = Frac.one) then basis k else scale r (basis k))
  (λ k r, if bool_decide (k' = k) then r else Frac.zero) v hop hg).
rewrite FMap.lookup_empty.
exact: (FMap.eval_indicator (R := eq) (λ r, r)).
Qed.

End BasisId.

End Vec.
