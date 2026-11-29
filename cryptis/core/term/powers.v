From cryptis Require Import lib.
From mathcomp Require Import ssreflect.
From stdpp Require Import gmap.
From Stdlib Require Import ZArith Lia Field.
From cryptis.lib Require Import fmap mset sms poly poly_gcd frac.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Group factors of DH terms.

   The group factors of [t] are the powers [k ^ (ν / D)] for the monomials
   [ν] of the numerator of the logarithm at [k], whose denominator is [D]
   ([gfactor_of], [elem_of_gfactors_log], [gfactors_of_log] in [base.v]).
   Such a factor has base [k] ([base_gfactor_of]), and the count of an atom
   in its exponent is its count in [ν] minus its count in the monomial
   content of [D] ([count_expo_gfactor]). *)

Implicit Types (t u v e f : term).

#[local] Lemma count_expo u y M :
  Frac.num (frac_of (expo u)) = Poly.mono M →
  count y (expo u) =
  (Z.of_nat (MSet.count y M) -
   Z.of_nat (MSet.count y
     (PolyGcd.content (Frac.den (frac_of (expo u))) ⊎
      unit_atoms (Frac.den (frac_of (expo u))))))%Z.
Proof.
move=> eM; rewrite /count factorsE eM PolyGcd.content_mono unit_atoms_mono.
rewrite (right_id ∅ (⊎)); exact: SMS.count_make.
Qed.

(** ** Group factors *)

#[local] Lemma gfactor_expo t u k ν :
  gfactor_of t u k ν →
  negb (is_gmul u) ∧ base u = k ∧
  frac_of (expo u) = Frac.make (Poly.mono ν) (Frac.den (frac_of (log k t))).
Proof.
case=> νr ->; have nr := Frac.num_car_neq0 _ _ νr.
have [kX kG] := log_neq0_base nr.
set r := frac_of (log k t) in νr nr *.
have nD := Frac.den_neq0 r.
have [h [_ [en _]]] := Frac.make_mono_canon ν _ nD (Frac.den_first_neg r).
set r' := Frac.make (Poly.mono ν) (Frac.den r) in en *.
have A := Frac.all_vars_make_mono _ _ _ νr (all_vars_frac_of (log k t)).
have er' : frac_of (TFrac r') = r' := frac_of_TFrac _ A.
have mr : Frac.mono_num (Frac.mul (frac_of (expo k)) (frac_of (TFrac r'))).
  rewrite expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul) er'.
  by exists (ν ∖ h).
have [N [B X]] := TExp_Ngmul_frac kG mr.
split=> //; split; first by rewrite B base_expN.
by rewrite X expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul) er'.
Qed.

Lemma base_gfactor_of t u k ν : gfactor_of t u k ν → base u = k.
Proof. by case/gfactor_expo => _ []. Qed.

Lemma count_expo_gfactor t u k ν y :
  gfactor_of t u k ν → negb (is_mod y) →
  count y (expo u) =
  (Z.of_nat (MSet.count y ν) -
   Z.of_nat (MSet.count y (PolyGcd.content (Frac.den (frac_of (log k t))))))%Z.
Proof.
move=> G ny; have [Nu [_ lu]] := gfactor_expo G.
have [νr _] := G.
set r := frac_of (log k t) in νr lu *.
have nD := Frac.den_neq0 r.
have [h [hν [en eD]]] := Frac.make_mono_canon ν _ nD (Frac.den_first_neg r).
set r' := Frac.make (Poly.mono ν) (Frac.den r) in en eD lu *.
have nden := Frac.den_neq0 r'.
have CD : PolyGcd.content (Frac.den r) = h ⊎ PolyGcd.content (Frac.den r').
  rewrite -[in LHS]eD (PolyGcd.content_mul _ _ (PolyGcd.mono_neq0 _) nden).
  by rewrite PolyGcd.content_mono.
have A' : ∀ m x, m ∈ Poly.car (Frac.den r') → x ∈ m → negb (is_mod x).
  move=> m x; rewrite -lu => mD.
  exact: (all_vars_frac_of (expo u) m x (or_intror mD)).
rewrite (@count_expo u y (ν ∖ h)); last by rewrite lu en.
rewrite lu MSet.count_difference MSet.count_disj_union CD MSet.count_disj_union.
have -> : MSet.count y (unit_atoms (Frac.den r')) = 0.
  apply/MSet.not_elem_of_count => /(unit_atoms_mod A').
  by move: ny; case: (is_mod y).
have := proj1 (MSet.subseteq_count _ _) hν y; lia.
Qed.
