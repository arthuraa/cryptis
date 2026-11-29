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
    from field identities.  The group laws of [TGMul] and [TExp] follow from
    logarithms, and the last sections relate the atoms of terms ([atoms]) to
    the variables of their fractions ([elem_of_atoms_frac]) and describe the
    powers of bases by monomials ([TExp_mono_spec]). *)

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

(** ** Atoms as exponents *)

Lemma mono_num_atom e : negb (is_mod e) → mono_num e.
Proof.
move=> Nm; rewrite /mono_num frac_of_Nmod //.
by exists {[+ e +]}; rewrite Frac.varE Frac.num_of_poly Poly.varE.
Qed.

Lemma is_mod_TInv_atom t : negb (is_mod t) → is_mod (TInv t).
Proof.
move=> Nm; case E: (is_mod (TInv t)) => //.
have Nmi : negb (is_mod (TInv t)) by rewrite E.
have := f_equal (Frac.valuation t) (frac_of_TInv t).
rewrite (frac_of_Nmod _ Nmi) frac_of_Nmod // Frac.valuation_inv.
rewrite !Frac.valuation_var (bool_decide_eq_true_2 (t = t)) //.
by case: bool_decide => /=; lia.
Qed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma atom_frac_neq0 t : negb (is_mod t) → frac_of t ≠ Frac.zero.
Proof. by move=> Nm; rewrite frac_of_Nmod //; exact: Frac.var_neq0. Qed.

(** * The group

    [TGMul] is a group operation: its laws follow from logarithms.  [log k t]
    is the exponent of the base [k] in [t]; [base.v] defines it with its
    fundamental laws: logarithms turn products into sums and powers into
    products ([frac_of_log_TGMul], [frac_of_log_TExp]), and they determine a
    term ([log_inj]). *)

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

Lemma TGInvK t : TGInv (TGInv t) = t.
Proof.
apply: log_inj => k; apply: frac_of_inj.
by rewrite !frac_of_log_TGInv; ring.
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

#[global] Instance TGInv_inj : Inj (=) (=) TGInv.
Proof. by move=> x y e; rewrite -(TGInvK x) e TGInvK. Qed.

Lemma TGInv_TGMul s : TGInv (TGMul s) = TGMul (SMS.inv s).
Proof.
apply: log_inj => k; apply: frac_of_inj.
rewrite /TGInv !frac_of_log_TGMul Frac.ssum_inv Frac.ssum_singleton.
by rewrite frac_of_log_TGMul Frac.ssum_inv.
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

(** ** Atoms *)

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

(* A non-product has a nonzero logarithm at its base, its exponent. *)
Lemma Ngmul_neq_unit t : negb (is_gmul t) → t ≠ TGMul ∅.
Proof.
move=> tNm e.
have bX := base_Nexp t.
have bG : negb (is_gmul (base t)) by rewrite is_gmul_base.
have := log_TExp_atom (base t) (expo t) bX bG.
rewrite TExp_base_expo bool_decide_eq_true_2 //.
have -> : log (base t) t = TSum ∅ by move: (log_unit (base t)); rewrite -e.
move=> /(f_equal frac_of); rewrite frac_of_TSum_empty => ez.
by apply: (Frac.mono_num_neq0 _ (mono_num_expo tNm)); rewrite -ez.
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
    Raising a base [k] to the product of a monomial [ν] of atoms gives a
    power whose only logarithm is [ν], at [k] ([frac_of_log_TExp_mono]). *)

Definition is_dh t := is_exp t || is_gmul t.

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

Lemma frac_of_TMul_mono (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  frac_of (TMul (SMS.make ν ∅)) = Frac.of_poly (Poly.mono ν).
Proof.
move=> νA; rewrite frac_of_TMul.
have -> : Frac.sprod frac_of (SMS.make ν ∅) =
          Frac.sprod Frac.var (SMS.make ν ∅).
  apply: Frac.sprod_ext => x /SMS.elem_of_make_empty_r /νA.
  exact: frac_of_Nmod.
rewrite Frac.sprodE SMS.pos_make_empty_r SMS.neg_make_empty_r.
rewrite MSet.elements_empty Frac.fprod_nil Frac.fprod_var Frac.divE.
by rewrite Frac.inv_one (comm Frac.mul) (left_id Frac.one Frac.mul).
Qed.

Lemma TExp_mono_empty k : TExp k (TMul (SMS.make ∅ ∅)) = k.
Proof. exact: TExp_unit. Qed.

Lemma frac_of_log_TExp_mono k ν g :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  frac_of (log g (TExp k (TMul (SMS.make ν ∅)))) =
  if bool_decide (k = g) then Frac.of_poly (Poly.mono ν) else Frac.zero.
Proof.
move=> /Ndh_base [kX kG] νA.
rewrite frac_of_log_TExp frac_of_log_atom // frac_of_TMul_mono //.
case: bool_decide; first exact: (left_id Frac.one Frac.mul).
exact: Frac.mul_zero_l.
Qed.

Lemma TExp_mono_spec k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  negb (is_gmul (TExp k (TMul (SMS.make ν ∅)))) ∧
  base (TExp k (TMul (SMS.make ν ∅))) = k ∧
  frac_of (expo (TExp k (TMul (SMS.make ν ∅)))) = Frac.of_poly (Poly.mono ν).
Proof.
move=> /Ndh_base [kX kG] νA.
have mr : Frac.mono_num (Frac.mul (frac_of (expo k))
                           (frac_of (TMul (SMS.make ν ∅)))).
  rewrite expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul).
  by rewrite frac_of_TMul_mono //; exists ν; rewrite Frac.num_of_poly.
have [N [B X]] := TExp_Ngmul_frac kG mr.
split=> //; split; first by rewrite B base_expN.
rewrite X expo_expN // frac_of_TMul_empty (left_id Frac.one Frac.mul).
exact: frac_of_TMul_mono.
Qed.

Lemma base_TExp_mono k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  base (TExp k (TMul (SMS.make ν ∅))) = k.
Proof. by move=> kD νA; case: (TExp_mono_spec kD νA) => _ []. Qed.

Lemma TExp_mono_TExp k ν x :
  (∀ y, y ∈ ν → negb (is_mod y)) → negb (is_mod x) →
  TExp (TExp k (TMul (SMS.make ν ∅))) x =
  TExp k (TMul (SMS.make ({[+ x +]} ⊎ ν) ∅)).
Proof.
move=> νA nx; rewrite TExpA; congr TExp; apply: frac_of_inj.
rewrite frac_of_TMul2 !frac_of_TMul_mono //; last first.
  by move=> y /MSet.elem_of_disj_union [/MSet.elem_of_singleton ->|/νA].
rewrite frac_of_Nmod // Frac.varE -Frac.of_poly_mul Poly.varE Poly.mul_mono.
congr (Frac.of_poly (Poly.mono _)); apply: MSet.count_inj => z.
by rewrite !MSet.count_disj_union; lia.
Qed.

