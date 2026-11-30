From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia Ring Field.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat ffun mset sms.
From cryptis.lib Require Import poly poly_gcd frac vec.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base.

Implicit Types (t k : term) (ts : list term).

(** * Exponents

    Exponents form a field: [to_frac] is injective and turns [TMul], [TSum],
    [TInv] and [TOpp] into field operations, so identities between exponents
    follow from field identities.  The group laws of [TGMul] and [TExp]
    follow from logarithms, and the last sections relate the atoms of terms
    ([atoms]) to the variables of their fractions ([elem_of_atoms_frac]) and
    describe the powers of bases by monomials ([bases_TExp_mono]). *)

Section Exponents.

Add Field tfrac_field : (Frac.frac_field_theory (T := term)).

Lemma TMulC t1 t2 : TMul t1 t2 = TMul t2 t1.
Proof. by apply: to_frac_inj; rewrite !to_frac_TMul; ring. Qed.

Lemma TMulA t1 t2 t3 : TMul t1 (TMul t2 t3) = TMul (TMul t1 t2) t3.
Proof. by apply: to_frac_inj; rewrite !to_frac_TMul; ring. Qed.

Lemma TSumC t1 t2 : TSum t1 t2 = TSum t2 t1.
Proof. by apply: to_frac_inj; rewrite !to_frac_TSum; ring. Qed.

Lemma TSumA t1 t2 t3 : TSum t1 (TSum t2 t3) = TSum (TSum t1 t2) t3.
Proof. by apply: to_frac_inj; rewrite !to_frac_TSum; ring. Qed.

Lemma TMul_unit_l t : TMul TOne t = t.
Proof. by apply: to_frac_inj; rewrite to_frac_TMul to_frac_TOne; ring. Qed.

Lemma TMul_unit_r t : TMul t TOne = t.
Proof. by rewrite TMulC TMul_unit_l. Qed.

Lemma TSum_zero_l t : TSum TZero t = t.
Proof. by apply: to_frac_inj; rewrite to_frac_TSum to_frac_TZero; ring. Qed.

Lemma TSum_zero_r t : TSum t TZero = t.
Proof. by rewrite TSumC TSum_zero_l. Qed.

Lemma TMul_inv_r t : to_frac t ≠ Frac.zero → TMul (TInv t) t = TOne.
Proof.
move=> nt; apply: to_frac_inj.
by rewrite to_frac_TMul to_frac_TInv to_frac_TOne; field.
Qed.

Lemma TSum_opp_r t : TSum (TOpp t) t = TZero.
Proof.
by apply: to_frac_inj; rewrite to_frac_TSum to_frac_TOpp to_frac_TZero; ring.
Qed.

#[global] Instance TInv_inj : Inj (=) (=) TInv.
Proof. by move=> x y e; rewrite -(TInvK x) e TInvK. Qed.

Lemma TInv_TMul t1 t2 : TInv (TMul t1 t2) = TMul (TInv t1) (TInv t2).
Proof.
apply: to_frac_inj; rewrite to_frac_TInv !to_frac_TMul !to_frac_TInv.
exact: Frac.inv_mul.
Qed.

Lemma to_frac_TInv_neq0 t :
  to_frac t ≠ Frac.zero → to_frac (TInv t) ≠ Frac.zero.
Proof.
move=> nt; rewrite to_frac_TInv => e; apply: nt.
by rewrite -(Frac.inv_inv (to_frac t)) e Frac.inv_zero.
Qed.

End Exponents.

(** ** Atoms as exponents *)

Lemma is_mod_TInv_atom t : negb (is_mod t) → is_mod (TInv t).
Proof.
move=> Nm; case E: (is_mod (TInv t)) => //.
have Nmi : negb (is_mod (TInv t)) by rewrite E.
have := f_equal (Frac.valuation t) (to_frac_TInv t).
rewrite (to_frac_Nmod _ Nmi) to_frac_Nmod // Frac.valuation_inv.
rewrite !Frac.valuation_var (bool_decide_eq_true_2 (t = t)) //.
by case: bool_decide => /=; lia.
Qed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma atom_frac_neq0 t : negb (is_mod t) → to_frac t ≠ Frac.zero.
Proof. by move=> Nm; rewrite to_frac_Nmod //; exact: Frac.var_neq0. Qed.

(** * The group

    [TGMul] is a group operation: its laws follow from logarithms.  [log k t]
    is the exponent of the base [k] in [t]; [base.v] defines it with its
    fundamental laws: logarithms turn products into sums and powers into
    products ([to_frac_log_TGMul], [to_frac_log_TExp]), and they determine a
    term ([log_inj]). *)

Section Group.

Add Field tlog_field : (Frac.frac_field_theory (T := term)).

Lemma to_frac_eq0 (u : term) : to_frac u = Frac.zero → u = TZero.
Proof. by move=> e; apply: to_frac_inj; rewrite e to_frac_TZero. Qed.

(** ** Logarithms *)

Lemma log_TGMul k t1 t2 : log k (TGMul t1 t2) = TSum (log k t1) (log k t2).
Proof. by apply: to_frac_inj; rewrite to_frac_log_TGMul to_frac_TSum. Qed.

Lemma log_TExp k t e : log k (TExp t e) = TMul (log k t) e.
Proof. by apply: to_frac_inj; rewrite to_frac_log_TExp to_frac_TMul. Qed.

Lemma log_TGOne k : log k TGOne = TZero.
Proof. by apply: to_frac_eq0; rewrite to_frac_log_TGOne. Qed.

Lemma log_TGInv k t : log k (TGInv t) = TOpp (log k t).
Proof. by apply: to_frac_inj; rewrite to_frac_log_TGInv to_frac_TOpp. Qed.

Lemma log_eq0 t : (∀ k, log k t = TZero) → t = TGOne.
Proof. by move=> e; apply: log_inj => k; rewrite e log_TGOne. Qed.

(** ** Group laws *)

Lemma TGMulC t1 t2 : TGMul t1 t2 = TGMul t2 t1.
Proof.
apply: log_inj => k; apply: to_frac_inj; rewrite !to_frac_log_TGMul.
by move: (to_frac (log k t1)) (to_frac (log k t2)) => a b; ring.
Qed.

Lemma TGMulA t1 t2 t3 : TGMul t1 (TGMul t2 t3) = TGMul (TGMul t1 t2) t3.
Proof.
apply: log_inj => k; apply: to_frac_inj; rewrite !to_frac_log_TGMul.
move: (to_frac (log k t1)) (to_frac (log k t2)) (to_frac (log k t3)).
by move=> a b c; ring.
Qed.

Lemma TGMul_unit_l t : TGMul TGOne t = t.
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TGMul to_frac_log_TGOne.
by move: (to_frac (log k t)) => a; ring.
Qed.

Lemma TGMul_unit_r t : TGMul t TGOne = t.
Proof. by rewrite TGMulC TGMul_unit_l. Qed.

Lemma TGMul_inv_r t : TGMul (TGInv t) t = TGOne.
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TGMul to_frac_log_TGInv to_frac_log_TGOne.
by move: (to_frac (log k t)) => a; ring.
Qed.

Lemma TGInvK t : TGInv (TGInv t) = t.
Proof.
apply: log_inj => k; apply: to_frac_inj; rewrite !to_frac_log_TGInv.
by move: (to_frac (log k t)) => a; ring.
Qed.

#[global] Instance TGInv_inj : Inj (=) (=) TGInv.
Proof. by move=> x y e; rewrite -(TGInvK x) e TGInvK. Qed.

Lemma TGInv_TGMul t1 t2 : TGInv (TGMul t1 t2) = TGMul (TGInv t1) (TGInv t2).
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TGInv !to_frac_log_TGMul !to_frac_log_TGInv.
by move: (to_frac (log k t1)) (to_frac (log k t2)) => a b; ring.
Qed.

(** * Exponentiation *)

Lemma TExpA b e1 e2 : TExp (TExp b e1) e2 = TExp b (TMul e1 e2).
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite !to_frac_log_TExp to_frac_TMul.
by move: (to_frac (log k b)) (to_frac e1) (to_frac e2) => x y z; ring.
Qed.

Lemma TExpC g a b : TExp (TExp g a) b = TExp (TExp g b) a.
Proof. by rewrite !TExpA TMulC. Qed.

Lemma TExp_unit b : TExp b TOne = b.
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TExp to_frac_TOne.
by move: (to_frac (log k b)) => a; ring.
Qed.

Lemma TExp_TSum t a b : TExp t (TSum a b) = TGMul (TExp t a) (TExp t b).
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TExp to_frac_log_TGMul !to_frac_log_TExp to_frac_TSum.
by move: (to_frac (log k t)) (to_frac a) (to_frac b) => x y z; ring.
Qed.

Lemma TExpK u v : to_frac v ≠ Frac.zero → TExp (TExp u v) (TInv v) = u.
Proof.
move=> nv; rewrite TExpA TMulC TMul_inv_r //; exact: TExp_unit.
Qed.

Lemma TExpKV u v : to_frac v ≠ Frac.zero → TExp (TExp u (TInv v)) v = u.
Proof.
move=> nv; have := TExpK u (to_frac_TInv_neq0 _ nv).
by rewrite TInvK.
Qed.

Lemma TExp_injl e t1 t2 :
  to_frac e ≠ Frac.zero → TExp t1 e = TExp t2 e -> t1 = t2.
Proof. by move=> ne E; rewrite -(TExpK t1 ne) E TExpK. Qed.

Lemma TExp_TGMul t1 t2 e :
  TExp (TGMul t1 t2) e = TGMul (TExp t1 e) (TExp t2 e).
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TExp !to_frac_log_TGMul !to_frac_log_TExp.
by move: (to_frac (log k t1)) (to_frac (log k t2)) (to_frac e) => a b c; ring.
Qed.

Lemma TExp_TGInv t e : TExp (TGInv t) e = TGInv (TExp t e).
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TExp !to_frac_log_TGInv to_frac_log_TExp.
by move: (to_frac (log k t)) (to_frac e) => a b; ring.
Qed.

Lemma TExp_TGOne e : TExp TGOne e = TGOne.
Proof.
apply: log_inj => k; apply: to_frac_inj.
rewrite to_frac_log_TExp !to_frac_log_TGOne.
by move: (to_frac e) => a; ring.
Qed.

Lemma TExp_injr t t1 t2 : t ≠ TGOne → TExp t t1 = TExp t t2 → t1 = t2.
Proof.
move=> nt e; case: (decide (t1 = t2)) => // ne; case: nt.
apply: log_eq0 => k; apply: to_frac_eq0.
have ab : to_frac t1 ≠ to_frac t2 by move/to_frac_inj.
move/(f_equal (λ u, to_frac (log k u))): e; rewrite /= !to_frac_log_TExp.
move: (to_frac (log k t)) (to_frac t1) (to_frac t2) ab => l a b ab E.
apply: (Frac.mul_eq0_l _ (Frac.sub a b)).
  transitivity (Frac.sub (Frac.mul l a) (Frac.mul l b)); first ring.
  by rewrite E; ring.
move=> e0; apply: ab.
transitivity (Frac.add (Frac.sub a b) b); first ring.
by rewrite e0; ring.
Qed.

Lemma TExp_unit_inv t e :
  to_frac e ≠ Frac.zero → TExp t e = TGOne → t = TGOne.
Proof.
move=> ne et; apply: log_eq0 => b; apply: to_frac_eq0.
move/(f_equal (λ u, to_frac (log b u))): et.
rewrite /= to_frac_log_TExp to_frac_log_TGOne => e'.
exact: Frac.mul_eq0_l _ _ e' ne.
Qed.

End Group.

(** ** Atoms *)

Lemma atoms_TInv t y : y ∈ atoms (TInv t) ↔ y ∈ atoms t.
Proof.
have sub (r : tfrac) z : z ∈ Frac.vars (Frac.inv r) → z ∈ Frac.vars r.
  by apply: Frac.vars_over; apply: Frac.over_inv;
    apply: Frac.over_vars_sub.
rewrite !elem_of_atoms_frac to_frac_TInv; split; first exact: sub.
by move=> yt; apply: sub; rewrite Frac.inv_inv.
Qed.

Lemma atoms_TOpp t y : y ∈ atoms (TOpp t) ↔ y ∈ atoms t.
Proof.
have sub (r : tfrac) z : z ∈ Frac.vars (Frac.opp r) → z ∈ Frac.vars r.
  by apply: Frac.vars_over; apply: Frac.over_opp;
    apply: Frac.over_vars_sub.
rewrite !elem_of_atoms_frac to_frac_TOpp; split; first exact: sub.
by move=> yt; apply: sub; rewrite Frac.opp_opp.
Qed.

Lemma atoms_TMul y a b : y ∈ atoms (TMul a b) → y ∈ atoms a ∨ y ∈ atoms b.
Proof.
rewrite !elem_of_atoms_frac to_frac_TMul => yv.
by case: (Frac.vars_mul _ _ _ yv) => h; [left|right].
Qed.

Lemma atoms_TSum y a b : y ∈ atoms (TSum a b) → y ∈ atoms a ∨ y ∈ atoms b.
Proof.
rewrite !elem_of_atoms_frac to_frac_TSum => yv.
by case: (Frac.vars_add _ _ _ yv) => h; [left|right].
Qed.

Lemma not_elem_of_atoms_TSum h a b :
  h ∉ atoms a → h ∉ atoms b → h ∉ atoms (TSum a b).
Proof.
by move=> ha hb /atoms_TSum [].
Qed.

Lemma not_elem_of_atoms_TMul h a b :
  h ∉ atoms a → h ∉ atoms b → h ∉ atoms (TMul a b).
Proof.
by move=> ha hb /atoms_TMul [].
Qed.

Lemma not_elem_of_atoms_atom h a : negb (is_mod a) → h ≠ a → h ∉ atoms a.
Proof. by move=> na ne; rewrite atoms_atom. Qed.

Lemma not_elem_of_atoms_TZero h : h ∉ atoms TZero.
Proof. by rewrite elem_of_atoms_frac to_frac_TZero => /(Frac.vars_zero h). Qed.

Lemma not_elem_of_atoms_frac h t :
  h ∉ atoms t → Frac.all_vars (λ z, z ≠ h) (to_frac t).
Proof.
move=> ht; apply/Frac.all_vars_iff => z zt ez; apply: ht.
by apply/elem_of_atoms_frac; rewrite -ez.
Qed.

(** ** Logarithms of atoms *)

Lemma log_atom k u :
  negb (is_dh u) → log k u = if bool_decide (u = k) then TOne else TZero.
Proof.
move=> uD; apply: to_frac_inj; rewrite to_frac_log_atom //.
by case: bool_decide; rewrite ?to_frac_TOne ?to_frac_TZero.
Qed.

Lemma log_TExp_atom k u e :
  negb (is_dh u) →
  log k (TExp u e) = if bool_decide (u = k) then e else TZero.
Proof.
move=> uD; rewrite log_TExp log_atom //.
case: bool_decide; first exact: TMul_unit_l.
apply: to_frac_inj.
by rewrite to_frac_TMul to_frac_TZero Frac.mul_zero_l.
Qed.

Lemma Ndh_neq_unit t : negb (is_dh t) → t ≠ TGOne.
Proof.
move=> tD e; have := log_atom t tD; rewrite bool_decide_eq_true_2 //.
rewrite {2}e log_TGOne => /(f_equal to_frac).
rewrite to_frac_TZero to_frac_TOne => e'.
by apply: Frac.one_neq0; rewrite e'.
Qed.

Lemma TExp_neq_unit t e : t ≠ TGOne → to_frac e ≠ Frac.zero → TExp t e ≠ TGOne.
Proof. by move=> nt ne /(TExp_unit_inv ne). Qed.

(** ** Bases *)

Lemma bases_TGOne : bases TGOne = ∅.
Proof.
apply: leibniz_equiv => k.
rewrite elem_of_bases to_frac_log_TGOne elem_of_empty.
by split=> [/(_ eq_refl)|].
Qed.

Lemma bases_atom t : negb (is_dh t) → bases t = {[t]}.
Proof.
move=> tD; apply: leibniz_equiv => k; rewrite elem_of_bases to_frac_log_atom //.
rewrite elem_of_singleton; case: bool_decide_reflect => [->|ne].
  by split=> // _; exact: Frac.one_neq0.
by split=> [/(_ eq_refl) []|e _]; apply: ne; rewrite e.
Qed.

Lemma bases_TExp t e : to_frac e ≠ Frac.zero → bases (TExp t e) = bases t.
Proof.
move=> ne; apply: leibniz_equiv => k; rewrite !elem_of_bases to_frac_log_TExp.
split=> nz e0; first by apply: nz; rewrite e0 Frac.mul_zero_l.
by apply: nz; exact: Frac.mul_eq0_l _ _ e0 ne.
Qed.

Section Coefficients.

Add Ring coef_ring : (Frac.frac_ring_theory (T := term)).
Add Field coef_field : (Frac.frac_field_theory (T := term)).

(** Comparing the coefficients of an atom that the coefficients avoid. *)
Lemma frac_lin h c0 c1 d0 d1 :
  negb (is_mod h) →
  h ∉ atoms c0 → h ∉ atoms c1 → h ∉ atoms d0 → h ∉ atoms d1 →
  Frac.add (to_frac c0) (Frac.mul (to_frac c1) (to_frac h)) =
  Frac.add (to_frac d0) (Frac.mul (to_frac d1) (to_frac h)) →
  c0 = d0 ∧ c1 = d1.
Proof.
move=> nh h0 h1 h2 h3; rewrite (to_frac_Nmod _ nh) Frac.varE.
set Y := Frac.of_poly (Poly.var h) => E.
case: (decide (to_frac c1 = to_frac d1)) => [e1|n1].
  split; last exact: to_frac_inj.
  apply: to_frac_inj.
  transitivity (Frac.sub (Frac.add (to_frac c0) (Frac.mul (to_frac c1) Y))
                         (Frac.mul (to_frac c1) Y)); first ring.
  by rewrite E e1; ring.
exfalso.
have nz : Frac.sub (to_frac c1) (to_frac d1) ≠ Frac.zero.
  move=> e; apply: n1.
  transitivity (Frac.add (Frac.sub (to_frac c1) (to_frac d1)) (to_frac d1));
    first ring.
  by rewrite e; ring.
have e2 : Frac.mul (Frac.sub (to_frac c1) (to_frac d1)) Y =
          Frac.sub (to_frac d0) (to_frac c0).
  transitivity (Frac.sub (Frac.add (to_frac c0) (Frac.mul (to_frac c1) Y))
                  (Frac.add (to_frac c0) (Frac.mul (to_frac d1) Y)));
                    first ring.
  by rewrite E; ring.
have eY : Y = Frac.div (Frac.sub (to_frac d0) (to_frac c0))
                       (Frac.sub (to_frac c1) (to_frac d1)).
  by rewrite -e2; field.
have : Frac.all_vars (λ z, z ≠ h) Y.
  rewrite eY; apply: Frac.all_vars_div; apply: Frac.all_vars_sub;
    exact: not_elem_of_atoms_frac.
move=> /(_ {[+ h +]} h) H; apply: H => //.
- by left; rewrite /Y Poly.elem_of_monos Frac.car_num_var;
    apply/SMS.elem_of_singleton.
- exact/MSet.elem_of_singleton.
Qed.

End Coefficients.

(** ** Monomial powers

    Raising a base [k] to a monomial [ν] of atoms gives a power whose only
    logarithm is [ν], at [k] ([to_frac_log_TExp_mono]). *)

Lemma is_dh_Nmod t : is_dh t → negb (is_mod t).
Proof.
have := PreTerm.dh_not_mod (unfold_term t).
rewrite is_dh_unfold is_mod_unfold.
by case: (PreTerm.is_dh _) => // /(_ eq_refl) ->.
Qed.

#[local] Lemma all_vars_mono (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  Frac.all_vars (λ x, negb (is_mod x)) (Poly.mono ν).
Proof.
move=> h m x; rewrite Frac.num_of_poly Frac.den_of_poly Poly.oneE.
rewrite !Poly.elem_of_monos_mono.
case=> -> xm; first exact: h.
by case: (MSet.not_elem_of_empty _ xm).
Qed.

Lemma to_frac_mono (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  to_frac (TFrac (Poly.mono ν)) = Poly.mono ν.
Proof. by move=> h; apply: to_frac_TFrac; exact: all_vars_mono. Qed.

Lemma TExp_mono_empty k : TExp k (TFrac (Poly.mono ∅)) = k.
Proof. by rewrite -Poly.oneE -Frac.oneE; exact: TExp_unit. Qed.

Lemma to_frac_log_TExp_mono k ν g :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  to_frac (log g (TExp k (TFrac (Poly.mono ν)))) =
  if bool_decide (k = g) then Poly.mono ν else Frac.zero.
Proof.
move=> kD νA.
rewrite to_frac_log_TExp to_frac_log_atom // to_frac_mono //.
case: bool_decide; first exact: (left_id Frac.one Frac.mul).
exact: Frac.mul_zero_l.
Qed.

Lemma bases_TExp_mono k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  bases (TExp k (TFrac (Poly.mono ν))) = {[k]}.
Proof.
move=> kD νA; rewrite bases_TExp ?bases_atom //.
rewrite to_frac_mono //; apply: Frac.mono_num_neq0.
by exists ν; rewrite Frac.num_of_poly.
Qed.

Lemma TExp_mono_TExp k ν x :
  (∀ y, y ∈ ν → negb (is_mod y)) → negb (is_mod x) →
  TExp (TExp k (TFrac (Poly.mono ν))) x =
  TExp k (TFrac (Poly.mono ({[+ x +]} ⊎ ν))).
Proof.
move=> νA nx; rewrite TExpA; congr TExp; apply: to_frac_inj.
rewrite to_frac_TMul !to_frac_mono //; last first.
  by move=> y /MSet.elem_of_disj_union [/MSet.elem_of_singleton ->|/νA].
rewrite to_frac_Nmod // Frac.varE -Frac.of_poly_mul Poly.varE Poly.mul_mono.
congr (Frac.of_poly (Poly.mono _)); apply: MSet.count_inj => z.
by rewrite !MSet.count_disj_union; lia.
Qed.

