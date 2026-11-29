(** Products, sums and atoms of exponents *)

From mathcomp Require Import ssreflect.
From stdpp Require Import list_numbers.
From cryptis.lib Require Import list_sort fmap mset sms poly poly_gcd frac.
From cryptis.core.pre_term Require Import base with_stdpp normalize.

Module PreTerm.
Import base.PreTerm normalize.PreTerm.

Local Abbreviation poly := (Poly.poly pre_term).

(** ** Scalars

    [mul s] and [sum s] multiply and add up the scalars of a signed multiset
    through their fractions ([frac_of_mul], [frac_of_sum]). *)

Definition mul (s : SMS.sms pre_term) : pre_term :=
  mod_of_frac (Frac.sprod frac_of s).

Definition sum (s : SMS.sms pre_term) : pre_term :=
  mod_of_frac (Frac.ssum frac_of s).

Lemma sum_empty : sum ∅ = PT0 O0Zero.
Proof. by rewrite /sum Frac.ssum_empty mod_of_frac_zero. Qed.

Lemma all_vars_fprod_frac_of P (l : list pre_term) :
  (∀ x, x ∈ l → Frac.all_vars P (frac_of x)) →
  Frac.all_vars P (Frac.fprod (frac_of <$> l)).
Proof.
move=> h; apply: Frac.all_vars_fprod; apply/Forall_fmap/list.Forall_forall.
by move=> x /h.
Qed.

Lemma all_vars_fsum_frac_of P (l : list pre_term) :
  (∀ x, x ∈ l → Frac.all_vars P (frac_of x)) →
  Frac.all_vars P (Frac.fsum (frac_of <$> l)).
Proof.
move=> h; apply: Frac.all_vars_fsum; apply/Forall_fmap/list.Forall_forall.
by move=> x /h.
Qed.

Lemma all_vars_sprod_frac_of P s :
  (∀ x, x ∈ s → Frac.all_vars P (frac_of x)) →
  Frac.all_vars P (Frac.sprod frac_of s).
Proof.
move=> h; rewrite Frac.sprodE; apply: Frac.all_vars_div;
  apply: all_vars_fprod_frac_of => x /MSet.elem_of_elements hx; apply: h.
- exact: SMS.elem_of_pos hx.
- exact: SMS.elem_of_neg hx.
Qed.

Lemma all_vars_ssum_frac_of P s :
  (∀ x, x ∈ s → Frac.all_vars P (frac_of x)) →
  Frac.all_vars P (Frac.ssum frac_of s).
Proof.
move=> h; rewrite Frac.ssumE; apply: Frac.all_vars_sub;
  apply: all_vars_fsum_frac_of => x /MSet.elem_of_elements hx; apply: h.
- exact: SMS.elem_of_pos hx.
- exact: SMS.elem_of_neg hx.
Qed.

Lemma wf_mul s : (∀ x, x ∈ s → wf x) → wf (mul s).
Proof.
move=> h; apply: wf_mod_of_frac.
by apply: all_vars_sprod_frac_of => x /h; exact: frac_of_atoms.
Qed.

Lemma wf_sum s : (∀ x, x ∈ s → wf x) → wf (sum s).
Proof.
move=> h; apply: wf_mod_of_frac.
by apply: all_vars_ssum_frac_of => x /h; exact: frac_of_atoms.
Qed.

Lemma frac_of_mul s :
  (∀ x, x ∈ s → wf x) → frac_of (mul s) = Frac.sprod frac_of s.
Proof.
move=> h; apply: frac_of_mod_of_frac.
by apply: all_vars_sprod_frac_of => x /h; exact: frac_of_atoms.
Qed.

Lemma frac_of_sum s :
  (∀ x, x ∈ s → wf x) → frac_of (sum s) = Frac.ssum frac_of s.
Proof.
move=> h; apply: frac_of_mod_of_frac.
by apply: all_vars_ssum_frac_of => x /h; exact: frac_of_atoms.
Qed.

Lemma elem_of_atoms x pt :
  x ∈ atoms pt ↔
  ∃ m, (m ∈ Poly.car (Frac.num (frac_of pt)) ∨
        m ∈ Poly.car (Frac.den (frac_of pt))) ∧ x ∈ m.
Proof.
rewrite /atoms /Frac.vars elem_of_app !Poly.elem_of_vars.
split.
- by case=> -[m [mp xm]]; exists m; split=> //; [left|right].
- by case=> m [[mp|mp] xm]; [left|right]; exists m.
Qed.

Lemma atoms_wf pt x : wf pt → x ∈ atoms pt → wf x ∧ negb (is_mod x).
Proof.
move=> wpt /elem_of_atoms [m [mp xm]].
by have /andb_True := frac_of_atoms pt wpt m x mp xm.
Qed.

Lemma atoms_atom pt x : negb (is_mod pt) → x ∈ atoms pt ↔ x = pt.
Proof.
move=> npt; rewrite elem_of_atoms (frac_of_Nmod _ npt) Frac.varE.
rewrite Frac.car_num_var Frac.car_den_of_poly; split.
- case=> m [[/SMS.elem_of_singleton ->|/SMS.elem_of_singleton ->]].
    by move/MSet.elem_of_singleton.
  by move=> e; case: (MSet.not_elem_of_empty _ e).
- move=> ->; exists {[+ pt +]}; split.
    by left; apply/SMS.elem_of_singleton.
  exact/MSet.elem_of_singleton.
Qed.

End PreTerm.
