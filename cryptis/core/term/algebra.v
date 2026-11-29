From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia Ring Field.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat fmap mset sms.
From cryptis.lib Require Import poly poly_gcd frac vec.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base.

Implicit Types (t k : term) (ts : list term) (s : tsms).

(** * Exponents

    Exponents form a field: [frac_of] is injective and turns [TMul], [TSum]
    and [TInv] into field operations, so identities between exponents follow
    from field identities.  On Laurent monomials, [factors] is moreover a
    homomorphism into the free abelian group on atoms ([factors_TMul]), so
    their laws also follow by comparing counts ([count_inj]).  The group
    laws of [TGMul] and [TExp] follow, and the last sections relate the atoms
    of terms ([atoms]) to the variables of their fractions
    ([elem_of_atoms_frac]) and raise bases to monomials ([mpow]). *)

Section Exponents.

Add Field tfrac_field : (Frac.frac_field_theory (T := term)).

Lemma frac_of_TMul_empty : frac_of (TMul ∅) = Frac.one.
Proof. by rewrite frac_of_TMul Frac.sprod_empty. Qed.

Lemma frac_of_TSum_empty : frac_of (TSum ∅) = Frac.zero.
Proof. by rewrite frac_of_TSum Frac.ssum_empty. Qed.

Lemma frac_of_TMul2 t1 t2 :
  frac_of (TMul {[+ t1; t2 +]}) = Frac.mul (frac_of t1) (frac_of t2).
Proof. by rewrite frac_of_TMul Frac.sprod_pair. Qed.

Lemma frac_of_TSum2 t1 t2 :
  frac_of (TSum {[+ t1; t2 +]}) = Frac.add (frac_of t1) (frac_of t2).
Proof.
by rewrite frac_of_TSum Frac.ssum_disj_union !Frac.ssum_singleton.
Qed.

Lemma TMul_singleton t : TMul {[+ t +]} = t.
Proof. by apply: frac_of_inj; rewrite frac_of_TMul Frac.sprod_singleton. Qed.

Lemma TSum_singleton t : TSum {[+ t +]} = t.
Proof. by apply: frac_of_inj; rewrite frac_of_TSum Frac.ssum_singleton. Qed.

Lemma TMul_unit_l t : TMul {[+ TMul ∅; t +]} = t.
Proof.
by apply: frac_of_inj; rewrite frac_of_TMul2 frac_of_TMul_empty; ring.
Qed.

Lemma TMul_unit_r t : TMul {[+ t; TMul ∅ +]} = t.
Proof. by rewrite (comm (⊎)) TMul_unit_l. Qed.

Lemma TMul_inv_r t :
  frac_of t ≠ Frac.zero → TMul {[+ TInv t; t +]} = TMul ∅.
Proof.
move=> nt; apply: frac_of_inj.
by rewrite frac_of_TMul2 frac_of_TInv frac_of_TMul_empty; field.
Qed.

Lemma TMul_disj_union s1 s2 :
  (∀ x, x ∈ s1 → x ∈ s2 → frac_of x ≠ Frac.zero) →
  TMul (s1 ⊎ s2) = TMul {[+ TMul s1; TMul s2 +]}.
Proof.
move=> nz; apply: frac_of_inj.
by rewrite frac_of_TMul2 !frac_of_TMul (Frac.sprod_disj_union _ _ _ nz).
Qed.

#[global] Instance TInv_inj : Inj (=) (=) TInv.
Proof. by move=> x y e; rewrite -(TInvK x) e TInvK. Qed.

Lemma TInv_TMul s : TInv (TMul s) = TMul (SMS.inv s).
Proof.
by apply: frac_of_inj; rewrite frac_of_TInv !frac_of_TMul Frac.sprod_inv.
Qed.

Lemma frac_of_TInv_neq0 t :
  frac_of t ≠ Frac.zero → frac_of (TInv t) ≠ Frac.zero.
Proof.
move=> nt; rewrite frac_of_TInv => e; apply: nt.
by rewrite -(Frac.inv_inv (frac_of t)) e Frac.inv_zero.
Qed.

End Exponents.

(** ** Laurent monomials *)

Lemma factors_TMul_empty : factors (TMul ∅) = ∅.
Proof.
apply: factors_TMul_atoms => x.
by rewrite SMS.elem_of_count SMS.count_empty => /(_ eq_refl).
Qed.

Lemma laurent_TMul s : (∀ x, x ∈ s → laurent x) → laurent (TMul s).
Proof.
move=> L x; rewrite factors_TMul // => /SMS.elem_of_bind [y [ys xy]].
exact: L ys x xy.
Qed.

Lemma laurent_TMul_empty : laurent (TMul ∅).
Proof.
move=> x; rewrite factors_TMul_empty SMS.elem_of_count SMS.count_empty.
by move=> /(_ eq_refl).
Qed.

Lemma laurent_TInv t : laurent t → laurent (TInv t).
Proof.
move=> L x; rewrite factors_TInv // SMS.elem_of_count SMS.count_inv => h.
by apply: L; apply/SMS.elem_of_count; lia.
Qed.

Lemma laurent_pair t1 t2 :
  laurent t1 → laurent t2 → ∀ x, x ∈ ({[+ t1; t2 +]} : tsms) → laurent x.
Proof.
by move=> L1 L2 x /SMS.elem_of_disj_union [] /SMS.elem_of_singleton ->.
Qed.

Lemma laurent_TMul2 t1 t2 :
  laurent t1 → laurent t2 → laurent (TMul {[+ t1; t2 +]}).
Proof. by move=> L1 L2; apply: laurent_TMul; exact: laurent_pair. Qed.

Lemma laurent_frac_neq0 t : laurent t → frac_of t ≠ Frac.zero.
Proof.
move=> L e; have := f_equal frac_of (factorsK t).
rewrite e frac_of_TMul.
have E : Frac.sprod frac_of (factors t) = Frac.sprod Frac.var (factors t).
  by apply: Frac.sprod_ext => x /L; exact: frac_of_Nmod.
rewrite E => /(f_equal Frac.num); rewrite Frac.num_zero.
have [en _] := Frac.sprod_var_canon (factors t).
rewrite en; exact: PolyGcd.mono_neq0.
Qed.

Lemma laurent_mono_num e : laurent e → mono_num e.
Proof. by move=> /laurent_frac; exact: Frac.laurent_mono_num. Qed.

Lemma mono_num_atom e : negb (is_mod e) → mono_num e.
Proof. by move=> /laurent_atom; exact: laurent_mono_num. Qed.

Lemma count_TMul t s :
  (∀ x, x ∈ s → laurent x) →
  count t (TMul s) = SMS.count t (SMS.bind factors s).
Proof. by move=> L; rewrite /count factors_TMul. Qed.

Lemma count_TMul_empty t : count t (TMul ∅) = 0%Z.
Proof. by rewrite /count factors_TMul_empty SMS.count_empty. Qed.

Lemma count_TMul_disj_union t s1 s2 :
  (∀ x, x ∈ s1 → laurent x) → (∀ x, x ∈ s2 → laurent x) →
  count t (TMul (s1 ⊎ s2)) = (count t (TMul s1) + count t (TMul s2))%Z.
Proof.
move=> L1 L2.
have L : ∀ x, x ∈ s1 ⊎ s2 → laurent x.
  by move=> x /SMS.elem_of_disj_union [/L1|/L2].
rewrite (count_TMul _ _ L) (count_TMul _ _ L1) (count_TMul _ _ L2).
by rewrite SMS.bind_disj_union SMS.count_disj_union.
Qed.

Lemma count_TMul2 t t1 t2 :
  laurent t1 → laurent t2 →
  count t (TMul {[+ t1; t2 +]}) = (count t t1 + count t t2)%Z.
Proof.
move=> L1 L2; rewrite (count_TMul _ _ (laurent_pair _ _ L1 L2)).
by rewrite SMS.bind_disj_union !SMS.bind_singleton SMS.count_disj_union.
Qed.

Lemma count_TMul_inv t s :
  (∀ x, x ∈ s → laurent x) →
  count t (TMul (SMS.inv s)) = (- count t (TMul s))%Z.
Proof.
move=> L.
have L' : ∀ x, x ∈ SMS.inv s → laurent x.
  move=> x /SMS.elem_of_count; rewrite SMS.count_inv => h.
  by apply: L; apply/SMS.elem_of_count; lia.
rewrite (count_TMul _ _ L') (count_TMul _ _ L).
by rewrite SMS.bind_inv SMS.count_inv.
Qed.

Lemma tunitP t : t = TMul ∅ ↔ factors t = ∅.
Proof.
split; first by move=> ->; exact: factors_TMul_empty.
by move=> e; apply: factors_inj; rewrite e factors_TMul_empty.
Qed.

Lemma is_mod_TInv_atom t : negb (is_mod t) → is_mod (TInv t).
Proof.
move=> Nm; case E: (is_mod (TInv t)) => //.
have Nmi : negb (is_mod (TInv t)) by rewrite E.
have := factors_TInv t (laurent_atom _ Nm).
rewrite (factors_Nmod _ Nmi) (factors_Nmod _ Nm).
move=> /(f_equal (λ s, elements (SMS.pos s))).
by rewrite SMS.pos_inv SMS.pos_singleton SMS.neg_singleton
  MSet.elements_singleton MSet.elements_empty.
Qed.

Lemma count_neq0 t t' : count t t' ≠ 0%Z ↔ t ∈ factors t'.
Proof. by rewrite SMS.elem_of_count. Qed.

Lemma count_gt0 t t' : (0 < count t t')%Z ↔ t ∈ SMS.pos (factors t').
Proof. exact: SMS.count_pos. Qed.

Lemma count_lt0 t t' : (count t t' < 0)%Z ↔ t ∈ SMS.neg (factors t').
Proof. exact: SMS.count_neg. Qed.

Lemma not_elem_of_count t t' : t ∉ factors t' → count t t' = 0%Z.
Proof. exact: SMS.not_elem_of_count. Qed.

Lemma elem_of_factors_TInv x t :
  negb (is_mod x) → x ∈ factors (TInv t) ↔ x ∈ factors t.
Proof. by move=> nx; rewrite -!count_neq0 count_TInv //; split; lia. Qed.

Lemma elem_of_factors_TMul2 t1 t2 t' :
  laurent t1 → laurent t2 →
  t' ∈ factors (TMul {[+ t1; t2 +]}) → t' ∈ factors t1 ∨ t' ∈ factors t2.
Proof.
move=> L1 L2; rewrite -!count_neq0 count_TMul2 //.
case: (decide (count t' t1 = 0%Z)) => ?; [right|left]; lia.
Qed.

Lemma is_mod_TMul2 t1 t2 :
  negb (is_mod t1) -> negb (is_mod t2) -> is_mod (TMul {[+ t1; t2 +]}).
Proof.
move=> Nm1 Nm2; case E: (is_mod (TMul {[+ t1; t2 +]})) => //.
have Nm : negb (is_mod (TMul {[+ t1; t2 +]})) by rewrite E.
have H : factors (TMul {[+ t1; t2 +]}) = {[+ t1; t2 +]}.
  apply: factors_TMul_atoms => x.
  by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton ->.
have D1 : SMS.pos ({[+ t1 +]} : tsms) ## SMS.neg ({[+ t2 +]} : tsms).
  by rewrite SMS.neg_singleton => y _ e; case: (MSet.not_elem_of_empty _ e).
have D2 : SMS.neg ({[+ t1 +]} : tsms) ## SMS.pos ({[+ t2 +]} : tsms).
  by rewrite SMS.neg_singleton => y e _; case: (MSet.not_elem_of_empty _ e).
move: H; rewrite (factors_Nmod _ Nm) => /(f_equal (λ s, length (elements s))).
rewrite (Permutation_length (SMS.elements_disj_union _ _ D1 D2)).
by rewrite length_app !SMS.elements_singleton.
Qed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Atoms *)

Lemma count_atom_ne t1 t2 :
  negb (is_mod t2) -> t1 ≠ t2 -> count t1 t2 = 0%Z.
Proof.
move=> Nm2 ne; rewrite /count factors_Nmod // SMS.count_singleton.
by rewrite bool_decide_eq_false_2.
Qed.

Lemma count_atom_ge0 t1 t2 : negb (is_mod t2) -> (0 <= count t1 t2)%Z.
Proof.
move=> Nm2; rewrite /count factors_Nmod // SMS.count_singleton.
by case: bool_decide.
Qed.

Lemma count_atom_diag t : negb (is_mod t) -> count t t = 1%Z.
Proof.
move=> Nm; rewrite /count factors_Nmod // SMS.count_singleton.
by rewrite bool_decide_eq_true_2.
Qed.

Lemma count_TMul_atoms x s :
  (∀ u, u ∈ s → negb (is_mod u)) → count x (TMul s) = SMS.count x s.
Proof. by move=> Hs; rewrite /count factors_TMul_atoms. Qed.

Lemma count_TMul_atoms_ne t s :
  (∀ u, u ∈ s → negb (is_mod u) ∧ t ≠ u) → count t (TMul s) = 0%Z.
Proof.
move=> H; rewrite count_TMul_atoms; last by move=> u /H [].
by apply: SMS.not_elem_of_count => /H [_ []].
Qed.

Lemma not_elem_of_factors_TMul t s :
  (∀ u, u ∈ s → negb (is_mod u) ∧ t ≠ u) → t ∉ factors (TMul s).
Proof. by move=> H /count_neq0; rewrite (count_TMul_atoms_ne H). Qed.

Lemma not_elem_of_factors_atom t1 t2 :
  negb (is_mod t2) -> t1 ≠ t2 -> t1 ∉ factors t2.
Proof. by move=> f2 ne /count_neq0; rewrite (count_atom_ne f2 ne). Qed.

Lemma elem_of_factors_Nmod x t : negb (is_mod t) -> x ∈ factors t ↔ x = t.
Proof.
by move=> Nm; rewrite factors_Nmod // SMS.elem_of_singleton.
Qed.

Lemma atom_frac_neq0 t : negb (is_mod t) → frac_of t ≠ Frac.zero.
Proof. by move=> Nm; apply: laurent_frac_neq0; exact: laurent_atom. Qed.

(** * The group

    [TGMul] is a group operation: its laws follow from logarithms.  [log k t]
    is the exponent of the base [k] in [t]; [base.v] defines it with its
    fundamental laws: logarithms turn products into sums and powers into
    products ([frac_of_log_TGMul], [frac_of_log_TExp]), and they determine a
    term ([log_inj]).  On elements with Laurent logarithms, [gfactors] is
    moreover a homomorphism ([gfactors_TGMul]). *)

Section Group.

Add Field tlog_field : (Frac.frac_field_theory (T := term)).

Lemma frac_of_eq0 (u : term) : frac_of u = Frac.zero → u = TSum ∅.
Proof. by move=> e; apply: frac_of_inj; rewrite e frac_of_TSum_empty. Qed.

(** ** Logarithms *)

Lemma log_TGMul2 k t1 t2 :
  log k (TGMul {[+ t1; t2 +]}) = TSum {[+ log k t1; log k t2 +]}.
Proof.
apply: frac_of_inj; rewrite frac_of_log_TGMul frac_of_TSum.
by rewrite !Frac.ssum_disj_union !Frac.ssum_singleton.
Qed.

Lemma log_TExp k t e : log k (TExp t e) = TMul {[+ log k t; e +]}.
Proof. by apply: frac_of_inj; rewrite frac_of_log_TExp frac_of_TMul2. Qed.

Lemma log_unit k : log k (TGMul ∅) = TSum ∅.
Proof. by apply: frac_of_eq0; rewrite frac_of_log_TGMul Frac.ssum_empty. Qed.

Lemma frac_of_log_TGInv k t :
  frac_of (log k (TGInv t)) = Frac.opp (frac_of (log k t)).
Proof.
by rewrite /TGInv frac_of_log_TGMul Frac.ssum_inv Frac.ssum_singleton.
Qed.

Lemma log_eq0 t : (∀ k, log k t = TSum ∅) → t = TGMul ∅.
Proof. by move=> e; apply: log_inj => k; rewrite e log_unit. Qed.

Lemma TGMul_singleton t : TGMul {[+ t +]} = t.
Proof.
apply: log_inj => k; apply: frac_of_inj.
by rewrite frac_of_log_TGMul Frac.ssum_singleton.
Qed.

Lemma TGMul_disj_union s1 s2 :
  TGMul (s1 ⊎ s2) = TGMul {[+ TGMul s1; TGMul s2 +]}.
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite !frac_of_log_TGMul !Frac.ssum_disj_union !Frac.ssum_singleton.
by rewrite !frac_of_log_TGMul.
Qed.

Lemma TGMul_unit_l t : TGMul {[+ TGMul ∅; t +]} = t.
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite frac_of_log_TGMul Frac.ssum_disj_union !Frac.ssum_singleton.
rewrite frac_of_log_TGMul Frac.ssum_empty.
by move: (frac_of (log k t)) => a; ring.
Qed.

Lemma TGMul_unit_r t : TGMul {[+ t; TGMul ∅ +]} = t.
Proof. by rewrite (comm (⊎)) TGMul_unit_l. Qed.

Lemma TGMul_inv_r t : TGMul {[+ TGInv t; t +]} = TGMul ∅.
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite frac_of_log_TGMul Frac.ssum_disj_union !Frac.ssum_singleton.
rewrite /TGInv frac_of_log_TGMul Frac.ssum_inv Frac.ssum_singleton.
rewrite frac_of_log_TGMul Frac.ssum_empty.
by move: (frac_of (log k t)) => a; ring.
Qed.

Lemma gfactors_TGMul_empty : gfactors (TGMul ∅) = ∅.
Proof.
rewrite gfactors_TGMul ?SMS.bind_empty // => x.
by rewrite SMS.elem_of_count SMS.count_empty => /(_ eq_refl).
Qed.

Lemma gtunitP t : t = TGMul ∅ ↔ gfactors t = ∅.
Proof.
split; first by move=> ->; exact: gfactors_TGMul_empty.
by move=> e; apply: gfactors_inj; rewrite e gfactors_TGMul_empty.
Qed.

#[global] Instance TGInv_inj : Inj (=) (=) TGInv.
Proof. by move=> x y e; rewrite -(TGInvK x) e TGInvK. Qed.

Lemma TGInv_TGMul s : TGInv (TGMul s) = TGMul (SMS.inv s).
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite /TGInv !frac_of_log_TGMul Frac.ssum_inv Frac.ssum_singleton.
by rewrite frac_of_log_TGMul Frac.ssum_inv.
Qed.

Lemma gcount_TGMul t s :
  (∀ x, x ∈ s → mono_den_logs x) →
  gcount t (TGMul s) = SMS.count t (SMS.bind gfactors s).
Proof. by move=> L; rewrite /gcount gfactors_TGMul. Qed.

Lemma gcount_TGMul_empty t : gcount t (TGMul ∅) = 0%Z.
Proof. by rewrite /gcount gfactors_TGMul_empty SMS.count_empty. Qed.

Lemma mono_den_logs_pair t1 t2 :
  mono_den_logs t1 → mono_den_logs t2 → ∀ x, x ∈ ({[+ t1; t2 +]} : tsms) →
    mono_den_logs x.
Proof.
by move=> L1 L2 x /SMS.elem_of_disj_union [] /SMS.elem_of_singleton ->.
Qed.

Lemma gcount_TGMul2 t t1 t2 :
  mono_den_logs t1 → mono_den_logs t2 →
  gcount t (TGMul {[+ t1; t2 +]}) = (gcount t t1 + gcount t t2)%Z.
Proof.
move=> L1 L2; rewrite (gcount_TGMul _ (mono_den_logs_pair L1 L2)).
by rewrite SMS.bind_disj_union !SMS.bind_singleton SMS.count_disj_union.
Qed.

Lemma gcount_diag t : gcount t t = if is_gmul t then 0%Z else 1%Z.
Proof.
case Em: (is_gmul t); first by rewrite is_gmul_gcount ?Em.
rewrite /gcount gfactors_Ngmul ?Em // SMS.count_singleton.
by rewrite bool_decide_eq_true_2.
Qed.

Lemma gcount_neq0 t t' : gcount t t' ≠ 0%Z ↔ t ∈ gfactors t'.
Proof. by rewrite SMS.elem_of_count. Qed.

Lemma gcount_gt0 t t' : (0 < gcount t t')%Z ↔ t ∈ SMS.pos (gfactors t').
Proof. exact: SMS.count_pos. Qed.

Lemma gcount_lt0 t t' : (gcount t t' < 0)%Z ↔ t ∈ SMS.neg (gfactors t').
Proof. exact: SMS.count_neg. Qed.

Lemma not_elem_of_gcount t t' : t ∉ gfactors t' → gcount t t' = 0%Z.
Proof. exact: SMS.not_elem_of_count. Qed.

Lemma elem_of_gfactors_TGMul2 t1 t2 t' :
  mono_den_logs t1 → mono_den_logs t2 →
  t' ∈ gfactors (TGMul {[+ t1; t2 +]}) → t' ∈ gfactors t1 ∨ t' ∈ gfactors t2.
Proof.
move=> L1 L2; rewrite -!gcount_neq0 gcount_TGMul2 //.
case: (decide (gcount t' t1 = 0%Z)) => ?; [right|left]; lia.
Qed.

Lemma elem_of_gfactors_Ngmul x t :
  negb (is_gmul t) -> x ∈ gfactors t ↔ x = t.
Proof.
by move=> Nm; rewrite gfactors_Ngmul // SMS.elem_of_singleton.
Qed.

Lemma gcount_atom_ge0 t1 t2 : negb (is_gmul t2) -> (0 <= gcount t1 t2)%Z.
Proof.
move=> Nm2; rewrite /gcount gfactors_Ngmul // SMS.count_singleton.
by case: bool_decide.
Qed.

Lemma Ngmul_neq_unit t : negb (is_gmul t) → t ≠ TGMul ∅.
Proof.
move=> tNm /gtunitP; rewrite (gfactors_Ngmul _ tNm).
move=> /(f_equal (SMS.count t)).
by rewrite SMS.count_singleton SMS.count_empty bool_decide_eq_true_2.
Qed.

(** * Exponentiation *)

Lemma TExpA b e1 e2 : TExp (TExp b e1) e2 = TExp b (TMul {[+ e1; e2 +]}).
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite !frac_of_log_TExp frac_of_TMul2.
by move: (frac_of (log k b)) (frac_of e1) (frac_of e2) => x y z; ring.
Qed.

Lemma TExpC g a b : TExp (TExp g a) b = TExp (TExp g b) a.
Proof. by rewrite !TExpA (comm (⊎)). Qed.

Lemma TExp_unit b : TExp b (TMul ∅) = b.
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite frac_of_log_TExp frac_of_TMul_empty.
by move: (frac_of (log k b)) => a; ring.
Qed.

Lemma TExp_TSum2 t a b :
  TExp t (TSum {[+ a; b +]}) = TGMul {[+ TExp t a; TExp t b +]}.
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite frac_of_log_TExp frac_of_log_TGMul Frac.ssum_disj_union.
rewrite !Frac.ssum_singleton !frac_of_log_TExp frac_of_TSum.
rewrite Frac.ssum_disj_union !Frac.ssum_singleton.
by move: (frac_of (log k t)) (frac_of a) (frac_of b) => x y z; ring.
Qed.

Lemma TExpK u v : frac_of v ≠ Frac.zero → TExp (TExp u v) (TInv v) = u.
Proof.
move=> nv; rewrite TExpA (comm (⊎)) TMul_inv_r //; exact: TExp_unit.
Qed.

Lemma TExpKV u v : frac_of v ≠ Frac.zero → TExp (TExp u (TInv v)) v = u.
Proof.
move=> nv; have := TExpK u (frac_of_TInv_neq0 _ nv).
by rewrite TInvK.
Qed.

Lemma TExp_injl e t1 t2 :
  frac_of e ≠ Frac.zero → TExp t1 e = TExp t2 e -> t1 = t2.
Proof. by move=> ne E; rewrite -(TExpK t1 ne) E TExpK. Qed.

Lemma TExp_TGMul s e : TExp (TGMul s) e = TGMul (SMS.map (λ u, TExp u e) s).
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite frac_of_log_TExp !frac_of_log_TGMul Frac.ssum_map -Frac.ssum_mul_r.
by apply: Frac.ssum_ext => u _; rewrite frac_of_log_TExp.
Qed.

Lemma TExp_gfactors b e :
  TExp b e = TGMul (SMS.map (λ u, TExp u e) (gfactors b)).
Proof. by rewrite -TExp_TGMul gfactorsK. Qed.

Lemma TExp_TGInv t e : TExp (TGInv t) e = TGInv (TExp t e).
Proof. by rewrite /TGInv TExp_TGMul SMS.map_inv SMS.map_singleton. Qed.

Lemma TExp_gunit e : TExp (TGMul ∅) e = TGMul ∅.
Proof. by rewrite TExp_TGMul SMS.map_empty. Qed.

Lemma TExp_injr t t1 t2 : t ≠ TGMul ∅ → TExp t t1 = TExp t t2 → t1 = t2.
Proof.
move=> nt e; case: (decide (t1 = t2)) => // ne; case: nt.
apply: log_eq0 => k; apply: frac_of_eq0.
have ab : frac_of t1 ≠ frac_of t2 by move/frac_of_inj.
move/(f_equal (λ u, frac_of (log k u))): e; rewrite /= !frac_of_log_TExp.
move: (frac_of (log k t)) (frac_of t1) (frac_of t2) ab => l a b ab E.
apply: (Frac.mul_eq0_l _ (Frac.sub a b)).
  transitivity (Frac.sub (Frac.mul l a) (Frac.mul l b)); first ring.
  by rewrite E; ring.
move=> e0; apply: ab.
transitivity (Frac.add (Frac.sub a b) b); first ring.
by rewrite e0; ring.
Qed.

Lemma TExp_unit_inv t e :
  frac_of e ≠ Frac.zero → TExp t e = TGMul ∅ → t = TGMul ∅.
Proof.
move=> ne et; apply: log_eq0 => b; apply: frac_of_eq0.
move/(f_equal (λ u, frac_of (log b u))): et.
rewrite /= frac_of_log_TExp frac_of_log_TGMul Frac.ssum_empty => e'.
exact: Frac.mul_eq0_l _ _ e' ne.
Qed.

End Group.

(** ** Laurent logarithms *)

Lemma mono_den_logs_TGMul s :
  (∀ x, x ∈ s → mono_den_logs x) → mono_den_logs (TGMul s).
Proof.
move=> L k; rewrite -/(dh_map (TGMul s)) dh_map_TGMul Frac.ssumE Frac.subE.
have F : ∀ X : MSet.mset term, (∀ x, x ∈ X → x ∈ s) →
    Frac.mono_den (Frac.fsum ((λ t, dh_map t !!! k) <$> elements X)).
  move=> X hX; apply: Frac.mono_den_fsum; apply/Forall_fmap/list.Forall_forall.
  by move=> x /MSet.elem_of_elements /hX /L /(_ k).
exact: proj1 (PreTerm.entry_factors_add PreTerm.one _ _
         (F _ (λ x hx, SMS.elem_of_pos _ _ hx))
         (Frac.mono_den_opp _ (F _ (λ x hx, SMS.elem_of_neg _ _ hx)))).
Qed.

Lemma mono_den_logs_TExp b e :
  mono_den_logs b → laurent e → mono_den_logs (TExp b e).
Proof.
move=> Lb Le k; rewrite -/(dh_map (TExp b e)) dh_map_TExp.
apply: Frac.mono_den_mul; first exact: Lb.
by apply: Frac.laurent_mono_den; apply: Frac.laurent_map; apply/laurent_frac.
Qed.

Lemma mono_den_logs_Ngnf t :
  negb (is_exp t) → negb (is_gmul t) → mono_den_logs t.
Proof.
rewrite is_exp_unfold is_gmul_unfold => Ne Ng k.
have G : negb (PreTerm.is_dh (unfold_term t)).
  rewrite PreTerm.is_dh_exp_gmul; move: Ne Ng.
  by case: (PreTerm.is_exp (unfold_term t));
    case: (PreTerm.is_gmul (unfold_term t)).
rewrite (PreTerm.dh_map_Ndh _ G) FMap.lookup_singleton.
by case: bool_decide; [exact: Frac.mono_den_one|exact: Frac.mono_den_zero].
Qed.

Lemma mono_den_logs_TGInv t : mono_den_logs t → mono_den_logs (TGInv t).
Proof.
move=> L; apply: mono_den_logs_TGMul => x.
move=> /SMS.elem_of_count; rewrite SMS.count_inv => h.
have : x ∈ ({[+ t +]} : tsms) by apply/SMS.elem_of_count; lia.
by move/SMS.elem_of_singleton => ->.
Qed.

Lemma mono_den_logs_gfactors b u :
  mono_den_logs b → u ∈ gfactors b → mono_den_logs u ∧ laurent (expo u).
Proof.
move=> L /elem_of_gfactors_unfold ub.
have [_ [Lu mu]] := PreTerm.gfactors_mono_den_logs _ _ (wf_unfold_term b) L ub.
split; first exact: Lu.
apply/laurent_frac; rewrite /frac_of unfold_expo.
exact: Frac.laurent_map _ _ mu.
Qed.

(** ** Powers of non-products *)

Lemma is_exp_Nmod t : is_exp t -> negb (is_mod t).
Proof. rewrite is_exp_unfold is_mod_unfold; exact: PreTerm.is_exp_Nmod. Qed.

Lemma is_exp_Ngmul t : is_exp t -> negb (is_gmul t).
Proof. rewrite is_exp_unfold is_gmul_unfold; exact: PreTerm.is_exp_Ngmul. Qed.

Lemma is_mod_Ngmul t : is_mod t -> negb (is_gmul t).
Proof. rewrite is_mod_unfold is_gmul_unfold; exact: PreTerm.is_mod_Ngmul. Qed.

Lemma is_mod_Nexp t : is_mod t -> negb (is_exp t).
Proof.
rewrite is_mod_unfold is_exp_unfold.
by case: (unfold_term t) => [[]|[] ?|[] ? ?].
Qed.

Lemma is_gmul_Nexp t : is_gmul t → negb (is_exp t).
Proof. rewrite is_gmul_unfold is_exp_unfold; exact: PreTerm.is_gmul_Nexp. Qed.

Lemma base_expN t : negb (is_exp t) → base t = t.
Proof.
rewrite is_exp_unfold => tNx; apply: unfold_term_inj.
rewrite unfold_base; exact: PreTerm.base_expN.
Qed.

Lemma expo_expN t : negb (is_exp t) → expo t = TMul ∅.
Proof.
rewrite is_exp_unfold => tNx; apply: unfold_term_inj.
rewrite unfold_expo unfold_TMul_empty; exact: PreTerm.expo_expN.
Qed.

Lemma base_Nexp t : negb (is_exp (base t)).
Proof. rewrite is_exp_unfold unfold_base; exact: PreTerm.base_Nexp. Qed.

Lemma base_idem t : base (base t) = base t.
Proof. exact: base_expN (base_Nexp t). Qed.

Lemma is_gmul_base t : is_gmul (base t) = is_gmul t.
Proof. rewrite !is_gmul_unfold unfold_base; exact: PreTerm.is_gmul_base. Qed.

(** Raising a power of a base to a monic exponent multiplies its exponent;
    with other exponents, such as sums, the result is a group product. *)
Lemma TExp_Ngmul b e :
  negb (is_gmul b) → mono_num e →
  negb (is_gmul (TExp b e)) ∧ base (TExp b e) = base b ∧
  expo (TExp b e) = TMul {[+ expo b; e +]}.
Proof.
move=> Nb me.
have mr := Frac.mono_num_mul _ _ (mono_num_expo Nb) me.
have [N [B X]] := TExp_Ngmul_frac Nb mr.
do !split=> //; apply: frac_of_inj.
by rewrite X frac_of_TMul2.
Qed.

Lemma Ngmul_TExp b e :
  negb (is_gmul b) → mono_num e → negb (is_gmul (TExp b e)).
Proof. by move=> Nb me; case: (TExp_Ngmul Nb me). Qed.

Lemma base_TExp b e :
  negb (is_gmul b) → mono_num e → base (TExp b e) = base b.
Proof. by move=> Nb me; case: (TExp_Ngmul Nb me) => _ []. Qed.

Lemma expo_TExp b e :
  negb (is_gmul b) → mono_num e → expo (TExp b e) = TMul {[+ expo b; e +]}.
Proof. by move=> Nb me; case: (TExp_Ngmul Nb me) => _ []. Qed.

Lemma laurent_expo_expN t : negb (is_exp t) → laurent (expo t).
Proof. by move=> nE; rewrite expo_expN //; exact: laurent_TMul_empty. Qed.

Lemma expo_TExp_expN b e :
  negb (is_exp b) → negb (is_gmul b) → mono_num e → expo (TExp b e) = e.
Proof.
by move=> nE nG me; rewrite (expo_TExp nG me) (expo_expN nE) TMul_unit_l.
Qed.

Lemma TExp_base_expo t : TExp (base t) (expo t) = t.
Proof.
case G: (is_gmul t).
  have nE : negb (is_exp t) by apply: is_gmul_Nexp; rewrite G.
  by rewrite (base_expN nE) (expo_expN nE) TExp_unit.
have Nt : negb (PreTerm.is_gmul (unfold_term t)) by rewrite -is_gmul_unfold G.
apply: dh_map_inj; apply/FMap.fmap_eq => k.
rewrite dh_map_TExp unfold_frac_of /dh_map unfold_base unfold_expo.
rewrite (PreTerm.dh_map_Ngmul _ (wf_unfold_term t) Nt).
rewrite (PreTerm.dh_map_Ndh _ (PreTerm.base_Ndh _ (wf_unfold_term t) Nt)).
rewrite !FMap.lookup_singleton.
case: bool_decide; first exact: (left_id Frac.one Frac.mul).
exact: Frac.mul_zero_l.
Qed.

Definition exps t := factors (expo t).

Lemma count_exps_pos x t :
  Z.of_nat (MSet.count x (SMS.pos (exps t))) = Z.max 0 (count x (expo t)).
Proof. exact: SMS.count_pos_max. Qed.

Lemma pos_exps_two u (a b : term) :
  (1 + (if bool_decide (a = b) then 1 else 0) ≤ count a (expo u))%Z →
  (1 ≤ count b (expo u))%Z →
  {[+ a; b +]} ⊆ SMS.pos (exps u).
Proof.
move=> ca cb; apply/MSet.subseteq_count => z.
have E := count_exps_pos z u.
rewrite MSet.count_disj_union !MSet.count_singleton.
case: (decide (z = a)) => [ez|za].
  subst z; rewrite bool_decide_eq_true_2 //.
  case: (bool_decide_reflect (a = b)) => [e|ne].
  - by rewrite (bool_decide_eq_true_2 _ e) in ca; lia.
  - by rewrite (bool_decide_eq_false_2 _ ne) in ca; lia.
rewrite bool_decide_eq_false_2 //.
case: (decide (z = b)) => [ez|zb]; first by subst z; rewrite
  bool_decide_eq_true_2 //; lia.
by rewrite bool_decide_eq_false_2 //; lia.
Qed.

Lemma base_expsK t : TExp (base t) (TMul (exps t)) = t.
Proof. by rewrite /exps factorsK TExp_base_expo. Qed.

Lemma exps_TExp_expN b e :
  negb (is_exp b) → negb (is_gmul b) → mono_num e → exps (TExp b e) = factors e.
Proof. by move=> gNX gNm me; rewrite /exps expo_TExp_expN. Qed.

Lemma exps_TExp_TMul t s :
  negb (is_exp t) -> negb (is_gmul t) ->
  (∀ u, u ∈ s → negb (is_mod u)) → exps (TExp t (TMul s)) = s.
Proof.
move=> tNexp tNm Hs.
have Ls := laurent_mono_num _ (laurent_TMul_atoms _ Hs).
by rewrite /exps (expo_TExp_expN tNexp tNm Ls) factors_TMul_atoms.
Qed.

Lemma is_exp_of_exps t t' : t' ∈ exps t -> is_exp t.
Proof.
case E: (is_exp t) => //.
have nE : negb (is_exp t) by rewrite E.
rewrite /exps (expo_expN nE) factors_TMul_empty SMS.elem_of_count.
by rewrite SMS.count_empty => /(_ eq_refl).
Qed.

Lemma count_expo_TExp t1 t2 t3 :
  negb (is_gmul t2) → laurent (expo t2) → laurent t3 →
  count t1 (expo (TExp t2 t3)) = (count t1 (expo t2) + count t1 t3)%Z.
Proof.
by move=> Nm L2 L3; rewrite (expo_TExp Nm (laurent_mono_num _ L3)) count_TMul2.
Qed.

Lemma count_expo_TExp_eq t1 t2 :
  negb (is_mod t1) → negb (is_gmul t2) → laurent (expo t2) →
  count t1 (expo (TExp t2 t1)) = (count t1 (expo t2) + 1)%Z.
Proof.
move=> Nm1 Nm2 L2.
by rewrite (count_expo_TExp _ Nm2 L2 (laurent_atom _ Nm1)) count_atom_diag.
Qed.

(** ** Group factors of powers *)

Lemma gfactors_TExp b e :
  mono_den_logs b → laurent e →
  gfactors (TExp b e) = SMS.map (λ u, TExp u e) (gfactors b).
Proof.
move=> Lb Le.
have G : ∀ x, x ∈ SMS.map (λ u, TExp u e) (gfactors b) → mono_den_logs x.
  move=> x /SMS.elem_of_map [u [-> ub]].
  by apply: mono_den_logs_TExp Le; case: (mono_den_logs_gfactors Lb ub).
rewrite {1}(TExp_gfactors b e) (gfactors_TGMul _ G) SMS.bind_map.
rewrite [SMS.map]unlock.
apply: SMS.bind_ext => u ub; apply: gfactors_Ngmul.
exact: Ngmul_TExp (Ngmul_gfactors _ _ ub) (laurent_mono_num _ Le).
Qed.

Lemma gfactors_nonempty t : t ≠ TGMul ∅ → ∃ u, u ∈ gfactors t.
Proof.
move=> nt; destruct (elements (gfactors t)) as [|w l] eqn:E.
  by case: nt; apply/gtunitP; exact: SMS.elements_empty_inv.
have w_in : w ∈ w :: l by left.
by rewrite -E in w_in; exists w; apply/SMS.elem_of_elements.
Qed.

(** ** Atoms *)

Lemma factors_atoms t x : x ∈ factors t → negb (is_mod x) → x ∈ atoms t.
Proof.
move=> /elem_of_factors_unfold h; rewrite is_mod_unfold => nx.
apply/elem_of_atoms; exists (unfold_term x); split.
  by rewrite unfold_termK.
exact: PreTerm.factors_atoms.
Qed.

Lemma atoms_TInv t y : y ∈ atoms (TInv t) ↔ y ∈ atoms t.
Proof.
have sub (r : tfrac) z : z ∈ Frac.vars (Frac.inv r) → z ∈ Frac.vars r.
  by apply: Frac.vars_over; apply: Frac.over_inv;
    apply: Frac.over_vars_sub.
rewrite !elem_of_atoms_frac frac_of_TInv; split; first exact: sub.
by move=> yt; apply: sub; rewrite Frac.inv_inv.
Qed.

Lemma atoms_TMul_sub s y : y ∈ atoms (TMul s) → ∃ u, u ∈ s ∧ y ∈ atoms u.
Proof.
rewrite elem_of_atoms_frac frac_of_TMul.
move=> /(Frac.vars_sprod _ s y) [u [us yu]].
by exists u; split=> //; apply/elem_of_atoms_frac.
Qed.

Lemma atoms_TSum_sub s y : y ∈ atoms (TSum s) → ∃ u, u ∈ s ∧ y ∈ atoms u.
Proof.
rewrite elem_of_atoms_frac frac_of_TSum.
move=> /(Frac.vars_ssum _ s y) [u [us yu]].
by exists u; split=> //; apply/elem_of_atoms_frac.
Qed.

Lemma not_elem_of_atoms_TSum2 h a b :
  h ∉ atoms a → h ∉ atoms b → h ∉ atoms (TSum {[+ a; b +]}).
Proof.
move=> ha hb /atoms_TSum_sub [u [/SMS.elem_of_disj_union []
  /SMS.elem_of_singleton -> hu]] //.
Qed.

Lemma not_elem_of_atoms_TMul2 h a b :
  h ∉ atoms a → h ∉ atoms b → h ∉ atoms (TMul {[+ a; b +]}).
Proof.
move=> ha hb /atoms_TMul_sub [u [/SMS.elem_of_disj_union []
  /SMS.elem_of_singleton -> hu]] //.
Qed.

Lemma not_elem_of_atoms_atom h a : negb (is_mod a) → h ≠ a → h ∉ atoms a.
Proof. by move=> na ne; rewrite atoms_atom. Qed.

Lemma not_elem_of_atoms_TSum_empty h : h ∉ atoms (TSum ∅).
Proof.
by move=> /atoms_TSum_sub [u [/SMS.elem_of_count]]; rewrite SMS.count_empty.
Qed.

Lemma not_elem_of_atoms_frac h t :
  h ∉ atoms t → Frac.all_vars (λ z, z ≠ h) (frac_of t).
Proof.
move=> ht; apply/Frac.all_vars_iff => z zt ez; apply: ht.
by apply/elem_of_atoms_frac; rewrite -ez.
Qed.

(** ** Logarithms of atoms *)

Lemma log_atom k u :
  negb (is_exp u) → negb (is_gmul u) →
  log k u = if bool_decide (u = k) then TMul ∅ else TSum ∅.
Proof.
move=> uX uG; apply: frac_of_inj; rewrite frac_of_log_atom //.
by case: bool_decide; rewrite ?frac_of_TMul_empty ?frac_of_TSum_empty.
Qed.

Lemma log_TExp_atom k u e :
  negb (is_exp u) → negb (is_gmul u) →
  log k (TExp u e) = if bool_decide (u = k) then e else TSum ∅.
Proof.
move=> uX uG; rewrite log_TExp log_atom //.
case: bool_decide; first exact: TMul_unit_l.
apply: frac_of_inj.
by rewrite frac_of_TMul2 frac_of_TSum_empty Frac.mul_zero_l.
Qed.

Section Coefficients.

Add Ring coef_ring : (Frac.frac_ring_theory (T := term)).
Add Field coef_field : (Frac.frac_field_theory (T := term)).

(** Comparing the coefficients of an atom that the coefficients avoid. *)
Lemma frac_lin h c0 c1 d0 d1 :
  negb (is_mod h) →
  h ∉ atoms c0 → h ∉ atoms c1 → h ∉ atoms d0 → h ∉ atoms d1 →
  Frac.add (frac_of c0) (Frac.mul (frac_of c1) (frac_of h)) =
  Frac.add (frac_of d0) (Frac.mul (frac_of d1) (frac_of h)) →
  c0 = d0 ∧ c1 = d1.
Proof.
move=> nh h0 h1 h2 h3; rewrite (frac_of_Nmod _ nh) Frac.varE.
set Y := Frac.of_poly (Poly.var h) => E.
case: (decide (frac_of c1 = frac_of d1)) => [e1|n1].
  split; last exact: frac_of_inj.
  apply: frac_of_inj.
  transitivity (Frac.sub (Frac.add (frac_of c0) (Frac.mul (frac_of c1) Y))
                         (Frac.mul (frac_of c1) Y)); first ring.
  by rewrite E e1; ring.
exfalso.
have nz : Frac.sub (frac_of c1) (frac_of d1) ≠ Frac.zero.
  move=> e; apply: n1.
  transitivity (Frac.add (Frac.sub (frac_of c1) (frac_of d1)) (frac_of d1));
    first ring.
  by rewrite e; ring.
have e2 : Frac.mul (Frac.sub (frac_of c1) (frac_of d1)) Y =
          Frac.sub (frac_of d0) (frac_of c0).
  transitivity (Frac.sub (Frac.add (frac_of c0) (Frac.mul (frac_of c1) Y))
                  (Frac.add (frac_of c0) (Frac.mul (frac_of d1) Y)));
                    first ring.
  by rewrite E; ring.
have eY : Y = Frac.div (Frac.sub (frac_of d0) (frac_of c0))
                       (Frac.sub (frac_of c1) (frac_of d1)).
  by rewrite -e2; field.
have : Frac.all_vars (λ z, z ≠ h) Y.
  rewrite eY; apply: Frac.all_vars_div; apply: Frac.all_vars_sub;
    exact: not_elem_of_atoms_frac.
move=> /(_ {[+ h +]} h) H; apply: H => //.
- by left; rewrite /Y Frac.car_num_var; apply/SMS.elem_of_singleton.
- exact/MSet.elem_of_singleton.
Qed.

End Coefficients.

(** ** Monomial powers

    A DH term is a power or a product ([is_dh]); a base is any other term.
    [mpow k ν] raises the base [k] to the monomial [ν] of atoms; its only
    logarithm is [ν], at [k] ([frac_of_log_mpow]). *)

Definition is_dh t := is_exp t || is_gmul t.

Definition mpow k (ν : MSet.mset term) : term :=
  TExp k (TFrac (Frac.of_poly (Poly.mono ν))).

Lemma is_dh_Nmod t : is_dh t → negb (is_mod t).
Proof.
have := PreTerm.dh_not_mod (unfold_term t).
rewrite /is_dh is_exp_unfold is_gmul_unfold is_mod_unfold.
rewrite -PreTerm.is_dh_exp_gmul.
by case: (PreTerm.is_dh _) => // /(_ eq_refl) ->.
Qed.

Lemma log_neq0_Ndh k t : frac_of (log k t) ≠ Frac.zero → negb (is_dh k).
Proof.
move=> /log_neq0_base [kX kG]; rewrite /is_dh.
by move: kX kG; case: (is_exp k); case: (is_gmul k).
Qed.

#[local] Lemma Ndh_base k : negb (is_dh k) → negb (is_exp k) ∧ negb (is_gmul k).
Proof. by rewrite /is_dh; case: (is_exp k); case: (is_gmul k). Qed.

#[local] Lemma all_vars_mono (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  Frac.all_vars (λ x, negb (is_mod x)) (Frac.of_poly (Poly.mono ν)).
Proof.
move=> h m x; rewrite Frac.num_of_poly Frac.den_of_poly Poly.oneE.
rewrite !Poly.car_mono.
case=> /SMS.elem_of_singleton -> xm; first exact: h.
by case: (MSet.not_elem_of_empty _ xm).
Qed.

Lemma frac_of_mono (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  frac_of (TFrac (Frac.of_poly (Poly.mono ν))) = Frac.of_poly (Poly.mono ν).
Proof. by move=> h; apply: frac_of_TFrac; exact: all_vars_mono. Qed.

Lemma mpow_empty k : mpow k ∅ = k.
Proof.
rewrite /mpow; have -> : TFrac (Frac.of_poly (Poly.mono ∅)) = TMul ∅.
  apply: frac_of_inj; rewrite frac_of_mono; last first.
    by move=> x xe; case: (MSet.not_elem_of_empty _ xe).
  by rewrite frac_of_TMul_empty -Poly.oneE -Frac.oneE.
exact: TExp_unit.
Qed.

Lemma frac_of_log_mpow k ν g :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  frac_of (log g (mpow k ν)) =
  if bool_decide (k = g) then Frac.of_poly (Poly.mono ν) else Frac.zero.
Proof.
move=> /Ndh_base [kX kG] νA.
rewrite /mpow frac_of_log_TExp frac_of_log_atom // frac_of_mono //.
case: bool_decide; first exact: (left_id Frac.one Frac.mul).
exact: Frac.mul_zero_l.
Qed.

Lemma mpow_spec k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  negb (is_gmul (mpow k ν)) ∧ base (mpow k ν) = k ∧
  frac_of (expo (mpow k ν)) = Frac.of_poly (Poly.mono ν).
Proof.
move=> /Ndh_base [kX kG] νA.
have mr : Frac.mono_num (Frac.mul (frac_of (expo k))
                           (frac_of (TFrac (Frac.of_poly (Poly.mono ν))))).
  rewrite expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul).
  by rewrite frac_of_mono //; exists ν; rewrite Frac.num_of_poly.
have [N [B X]] := TExp_Ngmul_frac kG mr.
split=> //; split; first by rewrite /mpow B base_expN.
rewrite /mpow X expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul).
exact: frac_of_mono.
Qed.

Lemma base_mpow k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) → base (mpow k ν) = k.
Proof. by move=> kD νA; case: (mpow_spec kD νA) => _ []. Qed.

Lemma mpow_atom k x : negb (is_mod x) → TExp k x = mpow k {[+ x +]}.
Proof.
move=> nx; rewrite /mpow; congr TExp; apply: frac_of_inj.
rewrite frac_of_mono; last by move=> y /MSet.elem_of_singleton ->.
by rewrite frac_of_Nmod // Frac.varE Poly.varE.
Qed.

Lemma mpow_TExp k ν x :
  (∀ y, y ∈ ν → negb (is_mod y)) → negb (is_mod x) →
  TExp (mpow k ν) x = mpow k ({[+ x +]} ⊎ ν).
Proof.
move=> νA nx; rewrite /mpow TExpA; congr TExp; apply: frac_of_inj.
rewrite frac_of_TMul2 !frac_of_mono //; last first.
  by move=> y /MSet.elem_of_disj_union [/MSet.elem_of_singleton ->|/νA].
rewrite frac_of_Nmod // Frac.varE -Frac.of_poly_mul Poly.varE Poly.mul_mono.
congr (Frac.of_poly (Poly.mono _)); apply: MSet.count_inj => z.
by rewrite !MSet.count_disj_union; lia.
Qed.

Lemma pos_exps_mpow k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  SMS.pos (exps (mpow k ν)) = ν.
Proof.
move=> kD νA; have [_ [_ X]] := mpow_spec kD νA.
rewrite /exps factorsE X Frac.num_of_poly Frac.den_of_poly Poly.oneE.
rewrite !PolyGcd.content_mono !unit_atoms_mono !(right_id ∅ (⊎)) SMS.pos_make.
apply: MSet.count_inj => z.
by rewrite MSet.count_difference MSet.count_empty; lia.
Qed.

(** The logarithm of a power at its base has a monomial numerator, the
    positive atoms of its exponent. *)
Lemma exp_log t :
  is_exp t →
  ∃ n, Frac.num (frac_of (log (base t) t)) = Poly.mono n ∧
       SMS.pos (exps t) = n.
Proof.
move=> xt; have Nt := is_exp_Ngmul xt.
have [n en] := mono_num_expo Nt.
have bX := base_Nexp t.
have bG : negb (is_gmul (base t)) by rewrite is_gmul_base.
have El : log (base t) t = expo t.
  by rewrite -{2}(TExp_base_expo t) log_TExp_atom // bool_decide_eq_true_2.
exists n; rewrite El; split=> //.
have ne : frac_of (expo t) ≠ Frac.zero by apply: Frac.mono_num_neq0; exists n.
have A := all_vars_frac_of (expo t).
have An : n ∈ Poly.car (Frac.num (frac_of (expo t))).
  by rewrite en Poly.car_mono; apply/SMS.elem_of_singleton.
rewrite /exps factorsE en PolyGcd.content_mono unit_atoms_mono.
rewrite (right_id ∅ (⊎)) SMS.pos_make.
apply: MSet.count_inj => z; rewrite MSet.count_difference MSet.count_disj_union.
case: (decide (z ∈ n)) => [zn|zn]; last first.
  case E: (MSet.count z n) => [//|m]; case: zn.
  by apply/MSet.elem_of_count; lia.
have zC : MSet.count z (PolyGcd.content (Frac.den (frac_of (expo t)))) = 0.
  case E: (MSet.count z _) => [//|m].
  have : z ∈ PolyGcd.content (Frac.den (frac_of (expo t))).
    by apply/MSet.elem_of_count; lia.
  move=> /(Frac.content_den_missing _ _ ne) [m' [m'r zm']].
  by move: m'r; rewrite en Poly.car_mono => /SMS.elem_of_singleton E'; subst m'.
have zU : MSet.count z (unit_atoms (Frac.den (frac_of (expo t)))) = 0.
  apply/MSet.not_elem_of_count => zU.
  have Ad : ∀ m x, m ∈ Poly.car (Frac.den (frac_of (expo t))) → x ∈ m →
      negb (is_mod x).
    by move=> m x mD; apply: (A m x); right.
  have := unit_atoms_mod Ad zU.
  by have := A n z (or_introl An) zn; case: (is_mod z).
lia.
Qed.
