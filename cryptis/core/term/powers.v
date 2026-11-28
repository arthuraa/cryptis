From cryptis Require Import lib.
From mathcomp Require Import ssreflect.
From stdpp Require Import gmap.
From Stdlib Require Import ZArith Lia Field.
From cryptis.lib Require Import fmap mset sms poly poly_gcd frac.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base algebra tsize.
From cryptis.lib Require Import poly_restrict.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Powers and their group factors.

   A power [u] (a term that is not a group product) has an exponent
   [expo u] whose fraction has a monomial numerator.  The unit part of its
   denominator, as an exponent, is [den_unit u], and
   [laurent_part u = TExp u (den_unit u)] is its Laurent part: a power whose
   logarithm is a Laurent monomial ([laurent_part_spec],
   [laurent_expo_laurent_part]).  Stripping a signed atom other than
   [TInv (den_unit u)] keeps the unit part ([strip_den_unit]) and the signed
   atom of the Laurent part ([satoms_laurent_part]), and stripping any signed
   atom keeps the positive count of every other atom ([count_strip]).

   The group factors of [t] are the powers [k ^ (ν / D)] for the monomials
   [ν] of the numerator of the logarithm at [k], whose denominator is [D]
   ([gfactor_of], [elem_of_gfactors_log], [gfactors_of_log] in [base.v]).
   Their unit
   parts are the unit part of [D], and their Laurent parts are
   [k ^ (ν / C)] for the monomial content [C] of [D] ([gfactor_of_spec]).
   Two Laurent powers of [k] whose monomials have the same secret part
   ([PolyRestrict.secret_part]) differ by a Laurent monomial over the public
   atoms and their denominators ([laurent_shift]). *)

Implicit Types (t u v e f : term).

Definition den_unit u : term :=
  TFrac (Frac.of_poly (PolyGcd.unit_part (Frac.den (frac_of (expo u))))).

Definition laurent_part u := TExp u (den_unit u).

#[local] Lemma all_vars_den u :
  ∀ m x, m ∈ Poly.car (Frac.den (frac_of (expo u))) → x ∈ m →
  negb (is_mod x).
Proof. by move=> m x mD; apply: (all_vars_frac_of (expo u) m x); right. Qed.

#[local] Lemma all_vars_unit_part u :
  Frac.all_vars (λ x, negb (is_mod x))
    (Frac.of_poly (PolyGcd.unit_part (Frac.den (frac_of (expo u))))).
Proof.
move=> m x; rewrite Frac.num_of_poly Frac.den_of_poly Poly.oneE Poly.car_mono.
case=> [mU|/SMS.elem_of_singleton ->] xm; last first.
  by case: (MSet.not_elem_of_empty _ xm).
have [m' [m'D xm']] := PolyGcd.elem_of_unit_part x _ m mU xm.
exact: all_vars_den m'D xm'.
Qed.

Lemma frac_of_den_unit u :
  frac_of (den_unit u) =
  Frac.of_poly (PolyGcd.unit_part (Frac.den (frac_of (expo u)))).
Proof. exact: (frac_of_TFrac _ (@all_vars_unit_part u)). Qed.

Lemma den_unit_frac_neq0 u : frac_of (den_unit u) ≠ Frac.zero.
Proof.
rewrite frac_of_den_unit => /(f_equal Frac.num).
rewrite Frac.num_zero Frac.num_of_poly.
exact: PolyGcd.unit_part_neq0 _ (Frac.den_neq0 _).
Qed.

Lemma den_unit_one u :
  PolyGcd.unit_part (Frac.den (frac_of (expo u))) = Poly.one →
  den_unit u = TMul ∅.
Proof.
move=> E; apply: frac_of_inj.
by rewrite frac_of_den_unit E -Frac.oneE frac_of_TMul_empty.
Qed.

Lemma is_mod_den_unit u : is_mod (den_unit u).
Proof. exact: is_mod_TFrac_unit_part (@all_vars_den u). Qed.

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

Lemma den_unit_neg u :
  negb (is_gmul u) →
  PolyGcd.unit_part (Frac.den (frac_of (expo u))) ≠ Poly.one →
  is_exp u ∧ den_unit u ∈ SMS.neg (exps u) ∧ is_mod (den_unit u).
Proof.
move=> Nu U1.
have [M eM] := mono_num_expo Nu.
have uU : den_unit u ∈ unit_atoms (Frac.den (frac_of (expo u))).
  rewrite /unit_atoms bool_decide_eq_false_2 //.
  exact/MSet.elem_of_singleton.
have Mu := is_mod_den_unit u.
split.
  case Ex: (is_exp u) => //; exfalso; apply: U1.
  rewrite expo_expN ?Ex // frac_of_TMul_empty Frac.den_one Poly.oneE.
  by rewrite PolyGcd.unit_part_mono Poly.oneE.
split=> //; apply/count_lt0; rewrite (count_expo _ eM).
have c0 : MSet.count (den_unit u) M = 0.
  apply/MSet.not_elem_of_count => uM.
  have mM : M ∈ Poly.car (Frac.num (frac_of (expo u))).
    by rewrite eM Poly.car_mono; exact/SMS.elem_of_singleton.
  have := all_vars_frac_of (expo u) M _ (or_introl mM) uM.
  by move: Mu; case: (is_mod (den_unit u)).
have c1 : 0 < MSet.count (den_unit u)
                (PolyGcd.content (Frac.den (frac_of (expo u))) ⊎
                 unit_atoms (Frac.den (frac_of (expo u)))).
  by apply/MSet.elem_of_count; apply/MSet.elem_of_disj_union; right.
lia.
Qed.

#[local] Lemma count_unit_atoms_den_unit u y :
  y ≠ den_unit u →
  MSet.count y (unit_atoms (Frac.den (frac_of (expo u)))) = 0.
Proof.
move=> ne; apply/MSet.not_elem_of_count; rewrite /unit_atoms.
case: bool_decide => [|/MSet.elem_of_singleton //].
exact: MSet.not_elem_of_empty.
Qed.

Lemma laurent_part_spec u :
  negb (is_gmul u) →
  negb (is_gmul (laurent_part u)) ∧ base (laurent_part u) = base u ∧
  Frac.num (frac_of (expo (laurent_part u))) = Frac.num (frac_of (expo u)) ∧
  Frac.den (frac_of (expo (laurent_part u))) =
    Poly.mono (PolyGcd.content (Frac.den (frac_of (expo u)))).
Proof.
move=> Nu; have [M eM] := mono_num_expo Nu.
have [en ed] := Frac.mul_unit_part_canon (frac_of (expo u)) M eM.
have mr : Frac.mono_num (Frac.mul (frac_of (expo u)) (frac_of (den_unit u))).
  by exists M; rewrite frac_of_den_unit en.
have [N [B L]] := TExp_Ngmul_frac Nu mr.
rewrite /laurent_part L frac_of_den_unit en ed eM.
by do !split.
Qed.

Lemma laurent_expo_laurent_part u :
  negb (is_gmul u) → laurent (expo (laurent_part u)).
Proof.
move=> Nu; have [_ [_ [en ed]]] := laurent_part_spec Nu.
have [M eM] := mono_num_expo Nu.
apply/laurent_frac.
by exists M, (PolyGcd.content (Frac.den (frac_of (expo u)))); rewrite en ed eM.
Qed.

#[local] Lemma count_expo_laurent_part u y :
  negb (is_gmul u) →
  count y (expo (laurent_part u)) =
  (count y (expo u) +
   Z.of_nat (MSet.count y (unit_atoms (Frac.den (frac_of (expo u))))))%Z.
Proof.
move=> Nu; have [M eM] := mono_num_expo Nu.
have [_ [_ [en ed]]] := laurent_part_spec Nu.
rewrite (count_expo _ eM) (@count_expo (laurent_part u) y M);
  last by rewrite en.
rewrite ed PolyGcd.content_mono unit_atoms_mono (right_id ∅ (⊎)).
rewrite MSet.count_disj_union; lia.
Qed.

Lemma elem_of_satoms_count f e :
  f ∈ satoms (factors e) ↔
  (0 < count f e)%Z ∨ ∃ x, f = TInv x ∧ (count x e < 0)%Z.
Proof.
rewrite /satoms elem_of_app list_elem_of_fmap MSet.elem_of_elements -count_gt0.
split; case=> [h|[x [-> h]]]; [left|right|left|right] => //.
- by exists x; split=> //; apply/count_lt0; apply/MSet.elem_of_elements.
- by exists x; split=> //; apply/MSet.elem_of_elements; apply/count_lt0.
Qed.

Lemma satoms_laurent_part u f :
  negb (is_gmul u) → f ∈ satoms (exps u) → f ≠ TInv (den_unit u) →
  f ∈ satoms (exps (laurent_part u)).
Proof.
move=> Nu; rewrite /exps !elem_of_satoms_count.
case=> [h|[x [-> h]]] nf.
  by left; rewrite count_expo_laurent_part //; lia.
right; exists x; split=> //.
have ne : x ≠ den_unit u by move=> e; apply: nf; rewrite e.
rewrite count_expo_laurent_part // (count_unit_atoms_den_unit ne); lia.
Qed.

Lemma laurent_partK u : TExp (laurent_part u) (TInv (den_unit u)) = u.
Proof. rewrite /laurent_part; apply: TExpK; exact: den_unit_frac_neq0. Qed.

Lemma strip_den_unit u f :
  negb (is_gmul u) → f ∈ satoms (exps u) → f ≠ TInv (den_unit u) →
  negb (is_gmul (TExp u (TInv f))) ∧
  PolyGcd.unit_part (Frac.den (frac_of (expo (TExp u (TInv f))))) =
  PolyGcd.unit_part (Frac.den (frac_of (expo u))).
Proof.
move=> Nu; have [M eM] := mono_num_expo Nu.
have A := all_vars_frac_of (expo u).
rewrite /exps elem_of_satoms_count.
case=> [h|[x [-> h]]] nf.
- move: h; rewrite (count_expo _ eM) => h.
  have fM : f ∈ M by apply/MSet.elem_of_count; lia.
  have mM : M ∈ Poly.car (Frac.num (frac_of (expo u))).
    by rewrite eM Poly.car_mono; apply/SMS.elem_of_singleton.
  have nf' : negb (is_mod f) := A M f (or_introl mM) fM.
  have ef : frac_of (TInv f) = Frac.inv (Frac.var f).
    by rewrite frac_of_TInv frac_of_Nmod.
  have [en ed] := Frac.mul_inv_var_canon (frac_of (expo u)) M f eM fM.
  have mr : Frac.mono_num (Frac.mul (frac_of (expo u)) (frac_of (TInv f))).
    by exists (M ∖ {[+ f +]}); rewrite ef en.
  have [N [_ L]] := TExp_Ngmul_frac Nu mr.
  by split=> //; rewrite L ef ed.
- have ne : x ≠ den_unit u by move=> e; apply: nf; rewrite e.
  move: h; rewrite (count_expo _ eM) MSet.count_disj_union.
  rewrite (count_unit_atoms_den_unit ne) => h.
  have xc : x ∈ PolyGcd.content (Frac.den (frac_of (expo u))).
    by apply/MSet.elem_of_count; lia.
  have [n [nD xn]] := PolyGcd.elem_of_content _ _ xc.
  have nx : negb (is_mod x) := A n x (or_intror nD) xn.
  have ef : frac_of (TInv (TInv x)) = Frac.var x.
    by rewrite TInvK frac_of_Nmod.
  have [en [ed eD]] :=
    Frac.mul_var_content_canon (frac_of (expo u)) M x eM xc.
  have mr : Frac.mono_num
              (Frac.mul (frac_of (expo u)) (frac_of (TInv (TInv x)))).
    by exists M; rewrite ef en.
  have [N [_ L]] := TExp_Ngmul_frac Nu mr.
  split=> //; rewrite L ef ed.
  set Dc := PolyGcd.div_mono {[+ x +]} (Frac.den (frac_of (expo u))) in eD *.
  have nDc : Dc ≠ Poly.zero.
    move=> e; apply: (Frac.den_neq0 (frac_of (expo u))); rewrite -eD e.
    exact: (right_absorb Poly.zero Poly.mul).
  rewrite -[in RHS]eD.
  rewrite (PolyGcd.unit_part_mul _ _ (PolyGcd.mono_neq0 _) nDc).
  by rewrite PolyGcd.unit_part_mono (left_id Poly.one Poly.mul).
Qed.

Lemma TInv_den_unit_Nnonce u (a : nonce) : TInv (den_unit u) ≠ TNonce a.
Proof.
have nU := PolyGcd.unit_part_neq0 _ (Frac.den_neq0 (frac_of (expo u))).
have E1 : Frac.num (frac_of (TInv (den_unit u))) = Poly.one.
  rewrite frac_of_TInv frac_of_den_unit.
  by case: (Frac.inv_of_poly_canon _ nU
    (Frac.first_neg_unit_part (frac_of (expo u)))).
have E2 : Frac.num (frac_of (TNonce a)) = Poly.var (TNonce a).
  by rewrite (frac_of_Nmod (TNonce a)) // Frac.varE Frac.num_of_poly.
move=> e; rewrite e E2 Poly.varE Poly.oneE in E1.
have ne : (∅ : MSet.mset term) ≠ {[+ TNonce a +]}.
  move=> /(f_equal (MSet.count (TNonce a))).
  by rewrite MSet.count_empty MSet.count_singleton bool_decide_eq_true_2.
move: E1 => /(f_equal (Poly.coeff ∅)); rewrite !Poly.coeff_mono.
by rewrite (bool_decide_eq_true_2 (∅ = ∅)) // bool_decide_eq_false_2.
Qed.

Lemma count_strip t f y :
  negb (is_gmul t) → f ∈ satoms (exps t) → y ≠ f →
  negb (is_gmul (TExp t (TInv f))) ∧ base (TExp t (TInv f)) = base t ∧
  (count y (expo t) ≤ count y (expo (TExp t (TInv f))))%Z.
Proof.
move=> Nt; have [M eM] := mono_num_expo Nt.
have A := all_vars_frac_of (expo t).
set D := Frac.den (frac_of (expo t)).
have nD : D ≠ Poly.zero := Frac.den_neq0 (frac_of (expo t)).
rewrite /exps elem_of_satoms_count.
case=> [h|[x [-> h]]] yf.
- move: h; rewrite (count_expo _ eM) => h.
  have fM : f ∈ M by apply/MSet.elem_of_count; lia.
  have mM : M ∈ Poly.car (Frac.num (frac_of (expo t))).
    by rewrite eM Poly.car_mono; apply/SMS.elem_of_singleton.
  have nf : negb (is_mod f) := A M f (or_introl mM) fM.
  have ef : frac_of (TInv f) = Frac.inv (Frac.var f).
    by rewrite frac_of_TInv frac_of_Nmod.
  have [en ed] := Frac.mul_inv_var_canon (frac_of (expo t)) M f eM fM.
  have mr : Frac.mono_num (Frac.mul (frac_of (expo t)) (frac_of (TInv f))).
    by exists (M ∖ {[+ f +]}); rewrite ef en.
  have [N [B L]] := TExp_Ngmul_frac Nt mr.
  split=> //; split=> //.
  rewrite (@count_expo (TExp t (TInv f)) y (M ∖ {[+ f +]}));
    last by rewrite L ef en.
  rewrite L ef ed MSet.count_difference MSet.count_singleton.
  rewrite bool_decide_eq_false_2 // (count_expo _ eM); lia.
- have ef : TExp t (TInv (TInv x)) = TExp t x by rewrite TInvK.
  rewrite ef.
  move: h; rewrite (count_expo _ eM) -/D => h.
  case: (decide (x = den_unit t)) => [ex|nx].
  + subst x.
    have [en ed] := Frac.mul_unit_part_canon (frac_of (expo t)) M eM.
    have mr :
        Frac.mono_num (Frac.mul (frac_of (expo t)) (frac_of (den_unit t))).
      by exists M; rewrite frac_of_den_unit en.
    have [N [B L]] := TExp_Ngmul_frac Nt mr.
    split=> //; split=> //.
    rewrite (@count_expo (TExp t (den_unit t)) y M);
      last by rewrite L frac_of_den_unit en.
    rewrite L frac_of_den_unit ed -/D PolyGcd.content_mono unit_atoms_mono.
    rewrite (right_id ∅ (⊎)) (count_expo _ eM) -/D.
    rewrite MSet.count_disj_union; lia.
  + move: h; rewrite MSet.count_disj_union (count_unit_atoms_den_unit nx)
      => h.
    have xc : x ∈ PolyGcd.content D.
      by apply/MSet.elem_of_count; lia.
    have [n [nD' xn]] := PolyGcd.elem_of_content _ _ xc.
    have nx' : negb (is_mod x) := A n x (or_intror nD') xn.
    have ex' : frac_of x = Frac.var x by rewrite frac_of_Nmod.
    have [en [ed eD]] :=
      Frac.mul_var_content_canon (frac_of (expo t)) M x eM xc.
    have mr : Frac.mono_num (Frac.mul (frac_of (expo t)) (frac_of x)).
      by exists M; rewrite ex' en.
    have [N [B L]] := TExp_Ngmul_frac Nt mr.
    split=> //; split=> //.
    set Dc := PolyGcd.div_mono {[+ x +]} D in ed eD.
    rewrite -/D in eD.
    have nDc : Dc ≠ Poly.zero.
      move=> e; apply: nD; rewrite -eD e.
      exact: (right_absorb Poly.zero Poly.mul).
    have CD : PolyGcd.content D = {[+ x +]} ⊎ PolyGcd.content Dc.
      rewrite -[in LHS]eD (PolyGcd.content_mul _ _ (PolyGcd.mono_neq0 _) nDc).
      by rewrite PolyGcd.content_mono.
    have UD : PolyGcd.unit_part D = PolyGcd.unit_part Dc.
      rewrite -[in LHS]eD (PolyGcd.unit_part_mul _ _ (PolyGcd.mono_neq0 _) nDc).
      by rewrite PolyGcd.unit_part_mono (left_id Poly.one Poly.mul).
    rewrite (@count_expo (TExp t x) y M); last by rewrite L ex' en.
    rewrite L ex' ed (count_expo _ eM) -/D.
    have UU : unit_atoms D = unit_atoms Dc by rewrite /unit_atoms UD.
    rewrite CD UU !MSet.count_disj_union; lia.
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

Lemma gfactor_of_spec t u k ν :
  gfactor_of t u k ν →
  negb (is_gmul u) ∧
  frac_of (den_unit u) =
    Frac.of_poly (PolyGcd.unit_part (Frac.den (frac_of (log k t)))) ∧
  laurent_part u =
    TExp k (TFrac (Frac.make (Poly.mono ν)
      (Poly.mono (PolyGcd.content (Frac.den (frac_of (log k t))))))).
Proof.
move=> G; have [Nu [Bu Eu]] := gfactor_expo G.
have [νr _] := G.
have A : Frac.all_vars (λ x, negb (is_mod x))
    (Frac.make (Poly.mono ν)
       (Poly.mono (PolyGcd.content (Frac.den (frac_of (log k t)))))).
  apply: Frac.all_vars_make_monos => y [yν|yC].
    exact: all_vars_frac_of (log k t) ν y (or_introl νr) yν.
  have [m [mD ym]] := PolyGcd.elem_of_content _ _ yC.
  exact: all_vars_frac_of (log k t) m y (or_intror mD) ym.
set r := frac_of (log k t) in νr Eu A *.
set D := Frac.den r in Eu A *.
have nD : D ≠ Poly.zero := Frac.den_neq0 r.
have [h [hν [en eD]]] := Frac.make_mono_canon ν _ nD (Frac.den_first_neg r).
set r' := Frac.make (Poly.mono ν) D in en eD Eu *.
have UD : PolyGcd.unit_part (Frac.den r') = PolyGcd.unit_part D.
  rewrite -[in RHS]eD.
  rewrite (PolyGcd.unit_part_mul _ _ (PolyGcd.mono_neq0 _) (Frac.den_neq0 r')).
  by rewrite PolyGcd.unit_part_mono (left_id Poly.one Poly.mul).
split=> //; split; first by rewrite frac_of_den_unit Eu UD.
have [Nl [Bl [nl dl]]] := laurent_part_spec Nu.
rewrite -(TExp_base_expo (laurent_part u)) Bl Bu; congr TExp.
apply: frac_of_inj; rewrite (frac_of_TFrac _ A).
rewrite -(Frac.make_num_den (frac_of (expo (laurent_part u)))) nl dl Eu en.
apply: Frac.make_eq; try exact: PolyGcd.mono_neq0.
have CD : PolyGcd.content D = h ⊎ PolyGcd.content (Frac.den r').
  rewrite -[in LHS]eD.
  rewrite (PolyGcd.content_mul _ _ (PolyGcd.mono_neq0 _) (Frac.den_neq0 r')).
  by rewrite PolyGcd.content_mono.
rewrite CD !Poly.mul_mono; congr Poly.mono.
apply: MSet.count_inj => x.
rewrite !MSet.count_disj_union MSet.count_difference.
have := proj1 (MSet.subseteq_count _ _) hν x; lia.
Qed.

Lemma gfactor_content_neg t u k ν a :
  gfactor_of t u k ν →
  a ∈ PolyGcd.content (Frac.den (frac_of (log k t))) → a ∉ ν →
  a ∈ SMS.neg (exps u) ∧ negb (is_mod a).
Proof.
move=> G aD aν; have [Nu [_ lu]] := gfactor_expo G.
have [νr _] := G.
set r := frac_of (log k t) in νr aD lu *.
have nD := Frac.den_neq0 r.
have [h [hν [en eD]]] := Frac.make_mono_canon ν _ nD (Frac.den_first_neg r).
have [m [mD am]] := PolyGcd.elem_of_content _ _ aD.
have na : negb (is_mod a) := all_vars_frac_of (log k t) m a (or_intror mD) am.
split=> //.
have nden := Frac.den_neq0 (Frac.make (Poly.mono ν) (Frac.den r)).
have CD : PolyGcd.content (Frac.den r) =
          h ⊎ PolyGcd.content (Frac.den (Frac.make (Poly.mono ν) (Frac.den r))).
  rewrite -[in LHS]eD (PolyGcd.content_mul _ _ (PolyGcd.mono_neq0 _) nden).
  by rewrite PolyGcd.content_mono.
have ah : MSet.count a h = 0.
  apply/MSet.not_elem_of_count => ah; apply: aν.
  exact: MSet.elem_of_subseteq hν ah.
apply/count_lt0; rewrite (@count_expo u _ (ν ∖ h)); last by rewrite lu en.
rewrite lu MSet.count_difference MSet.count_disj_union.
have : 0 < MSet.count a (PolyGcd.content (Frac.den r)).
  exact/MSet.elem_of_count.
rewrite CD MSet.count_disj_union ah.
have : MSet.count a ν = 0 by apply/MSet.not_elem_of_count.
lia.
Qed.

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

Lemma laurent_shift v w k (μ ν C C' : MSet.mset term) (pub : term → bool) :
  v = TExp k (TFrac (Frac.make (Poly.mono μ) (Poly.mono C))) →
  w = TExp k (TFrac (Frac.make (Poly.mono ν) (Poly.mono C'))) →
  PolyRestrict.secret_part pub μ = PolyRestrict.secret_part pub ν →
  (∀ y, y ∈ μ ∨ y ∈ ν ∨ y ∈ C ∨ y ∈ C' → negb (is_mod y)) →
  ∃ π, laurent π ∧ (∀ y, y ∈ atoms π → y ∈ C ∨ y ∈ C' ∨ pub y) ∧
       w = TExp v π.
Proof.
move=> ev ew es hw.
set X := PolyRestrict.public_part pub ν ⊎ C.
set Y := PolyRestrict.public_part pub μ ⊎ C'.
have pp z m : z ∈ PolyRestrict.public_part pub m → z ∈ m.
  move=> /MSet.elem_of_count; rewrite PolyRestrict.count_public_part.
  by case: (pub z) => h; [apply/MSet.elem_of_count|lia].
have AW : Frac.all_vars (λ x, negb (is_mod x))
            (Frac.make (Poly.mono X) (Poly.mono Y)).
  apply: Frac.all_vars_make_monos => y.
  case=> /MSet.elem_of_disj_union [/pp yp|yc]; apply: hw; tauto.
have Aμ : Frac.all_vars (λ x, negb (is_mod x))
            (Frac.make (Poly.mono μ) (Poly.mono C)).
  by apply: Frac.all_vars_make_monos => y yμ; apply: hw; tauto.
have Aν : Frac.all_vars (λ x, negb (is_mod x))
            (Frac.make (Poly.mono ν) (Poly.mono C')).
  by apply: Frac.all_vars_make_monos => y yν; apply: hw; tauto.
set π := TFrac (Frac.make (Poly.mono X) (Poly.mono Y)).
have eπ : frac_of π = Frac.make (Poly.mono X) (Poly.mono Y).
  exact: frac_of_TFrac.
exists π; split.
  by apply/laurent_frac; rewrite eπ; exact: Frac.laurent_make_mono.
split.
  move=> y /elem_of_atoms_frac; rewrite eπ => yp.
  have oXY : Frac.over (elements (X ⊎ Y))
               (Frac.make (Poly.mono X) (Poly.mono Y)).
    apply: Frac.over_make; apply: PolyGcd.over_intro => m x;
      rewrite Poly.car_mono => /SMS.elem_of_singleton -> xm;
      apply/MSet.elem_of_elements/MSet.elem_of_disj_union; by [left|right].
  move: yp; rewrite /Frac.vars elem_of_app !Poly.elem_of_vars.
  case=> -[m [mr ym]];
    have := Frac.over_elem _ _ m y oXY ltac:(tauto) ym;
    move=> /MSet.elem_of_elements /MSet.elem_of_disj_union [];
    move=> /MSet.elem_of_disj_union [yp|yc]; try tauto;
    right; right; move/MSet.elem_of_count: yp;
      rewrite PolyRestrict.count_public_part;
    by case: (pub y) => //; lia.
rewrite ew ev TExpA; congr TExp.
apply: frac_of_inj; rewrite frac_of_TMul2 eπ !frac_of_TFrac //.
rewrite Frac.mul_make; try exact: PolyGcd.mono_neq0.
apply: Frac.make_eq; try exact: PolyGcd.mul_neq0 (PolyGcd.mono_neq0 _)
  (PolyGcd.mono_neq0 _).
  exact: PolyGcd.mono_neq0.
rewrite !Poly.mul_mono; congr Poly.mono.
apply: MSet.count_inj => z; rewrite /X /Y !MSet.count_disj_union.
have Eμ := f_equal (MSet.count z) (PolyRestrict.secret_part_public_part pub μ).
have Eν := f_equal (MSet.count z) (PolyRestrict.secret_part_public_part pub ν).
have Es := f_equal (MSet.count z) es.
rewrite !MSet.count_disj_union in Eμ Eν; lia.
Qed.

(** ** Logarithms *)

Lemma count_expo_gfactors_big {h T u} :
  negb (is_mod h) → u ∈ gfactors T → tsize T ≤ tsize h →
  count h (expo u) = 0%Z.
Proof.
move=> Nh uT le; case: (decide (count h (expo u) = 0%Z)) => // ne.
have h_in : h ∈ exps u by apply/count_neq0.
have := tsize_exps_lt _ _ h_in Nh; have := tsize_gfactors_le _ _ uT; lia.
Qed.
