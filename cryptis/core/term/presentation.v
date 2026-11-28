(** An equational presentation of terms

    Pre-terms are a free syntax for terms: every operation is a constructor
    of [PreTerm.pre_term], up to the tag of its arity ([core/pre_term]).
    [fold_term] interprets them in [term], and [x ∼ y] is the least
    congruence satisfying the laws of a field for exponents, of an abelian
    group for the Diffie-Hellman product, and of exponentiation as a module
    action:

    - [(g ^ a) ^ b ∼ g ^ (a · b)]
    - [g ^ a ⋅ g ^ b ∼ g ^ (a + b)]
    - [g ^ 1 ∼ g]
    - [(u ⋅ v) ^ x ∼ u ^ x ⋅ v ^ x]

    The main result is [term_equiv_iff]: [x ∼ y ↔ fold_term x = fold_term y].
    Since [fold_term] is onto ([fold_term_surj]), [term] is [pre_term] modulo
    [∼].  The inverse law [x · x⁻¹ ∼ 1] is stated for the [x] whose normal
    form is not that of zero: exponents are rational functions in their
    atoms, and no equational axiom derives [(x + 1) · (x + 1)⁻¹ = 1], which
    fails in ℚ when [x = -1].

    Soundness compares the readings of normal forms ([normalize_sound]).
    Completeness shows that every pre-term is equivalent to its normal form
    ([term_equiv_normalize]): [mod_of_frac] and [dh_of] are [Frac.eval] and
    [Vec.eval] in pre-term syntax, so they respect the operations up to [∼]
    by the generic laws ([Frac.eval_add], [Vec.eval_add]) once nonzero
    polynomials evaluate to units ([poly_unit]) and exponentiation is a
    scalar action ([dh_action]). *)

From cryptis Require Import lib.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith Lia Ring Field Setoid Morphisms.
From stdpp Require Import gmap sorting.
From cryptis.lib Require Import fold fmap mset sms poly poly_gcd frac vec.
From cryptis.core Require Import term.

Import PreTerm.

Local Abbreviation frac := (Frac.frac pre_term).

Implicit Types (t u s : pre_term).

Abbreviation PZero := (PT0 O0Zero).
Abbreviation POne := (PT0 O0One).
Abbreviation PGOne := (PT0 O0GOne).
Abbreviation PAdd := (PT2 O2Add).
Abbreviation POpp := (PT1 O1Opp).
Abbreviation PMul := (PT2 O2Mul).
Abbreviation PInv := (PT1 O1Inv).
Abbreviation PGMul := (PT2 O2GMul).
Abbreviation PGInv := (PT1 O1GInv).
Abbreviation PExp := (PT2 O2Exp).

Reserved Notation "x ∼ y" (at level 70).

Inductive term_equiv : pre_term → pre_term → Prop :=
| E_refl x : x ∼ x
| E_sym x y : x ∼ y → y ∼ x
| E_trans x y z : x ∼ y → y ∼ z → x ∼ z
| E_PT1 o x1 x2 : x1 ∼ x2 → PT1 o x1 ∼ PT1 o x2
| E_PT2 o x1 x2 y1 y2 : x1 ∼ x2 → y1 ∼ y2 → PT2 o x1 y1 ∼ PT2 o x2 y2
| E_add_comm x y : PAdd x y ∼ PAdd y x
| E_add_assoc x y z : PAdd (PAdd x y) z ∼ PAdd x (PAdd y z)
| E_add_zero x : PAdd PZero x ∼ x
| E_add_opp x : PAdd x (POpp x) ∼ PZero
| E_mul_comm x y : PMul x y ∼ PMul y x
| E_mul_assoc x y z : PMul (PMul x y) z ∼ PMul x (PMul y z)
| E_mul_one x : PMul POne x ∼ x
| E_distr x y z : PMul (PAdd x y) z ∼ PAdd (PMul x z) (PMul y z)
| E_mul_inv x : normalize x ≠ normalize PZero → PMul x (PInv x) ∼ POne
| E_inv_zero : PInv PZero ∼ PZero
| E_gmul_comm u v : PGMul u v ∼ PGMul v u
| E_gmul_assoc u v w : PGMul (PGMul u v) w ∼ PGMul u (PGMul v w)
| E_gmul_one u : PGMul PGOne u ∼ u
| E_gmul_inv u : PGMul u (PGInv u) ∼ PGOne
| E_exp_exp g a b : PExp (PExp g a) b ∼ PExp g (PMul a b)
| E_exp_add g a b : PGMul (PExp g a) (PExp g b) ∼ PExp g (PAdd a b)
| E_exp_one g : PExp g POne ∼ g
| E_exp_gmul u v x : PExp (PGMul u v) x ∼ PGMul (PExp u x) (PExp v x)
where "x ∼ y" := (term_equiv x y).

(** ** Readings of normal forms *)

Definition fval t : frac := frac_of (normalize t).
Definition gval t : dhmap := dh_map (normalize t).

Section Values.

Add Ring flat_frac_ring'' : (Frac.frac_ring_theory (T := pre_term)).
Add Field flat_frac_field : (Frac.frac_field_theory (T := pre_term)).

Implicit Types (r : frac) (m : dhmap).

Lemma normalize_fvalE t : normalize t = mod_of_frac (fval t).
Proof. by rewrite /fval mod_of_frac_frac_of //; exact: wf_normalize. Qed.

Lemma normalize_gvalE t : normalize t = dh_of (gval t).
Proof. by rewrite /gval dh_of_dh_map //; exact: wf_normalize. Qed.

Lemma fval_ok t : wf_frac (fval t).
Proof. exact: frac_of_atoms (wf_normalize t). Qed.

Lemma gval_ok t : wf_dh (gval t).
Proof. exact: wf_dh_map (wf_normalize t). Qed.

Lemma fval_zero : fval PZero = Frac.zero.
Proof.
rewrite /fval normalize_zero frac_of_mod_of_frac //.
exact: Frac.all_vars_zero.
Qed.

Lemma fval_one : fval POne = Frac.one.
Proof.
rewrite /fval normalize_one frac_of_mod_of_frac //.
exact: Frac.all_vars_one.
Qed.

Lemma fval_opp t : fval (POpp t) = Frac.opp (fval t).
Proof.
rewrite /fval normalize_opp frac_of_mod_of_frac //.
by apply: Frac.all_vars_opp; apply: fval_ok.
Qed.

Lemma fval_inv t : fval (PInv t) = Frac.inv (fval t).
Proof.
rewrite /fval normalize_inv frac_of_mod_of_frac //.
by apply: Frac.all_vars_inv; apply: fval_ok.
Qed.

Lemma fval_add t1 t2 : fval (PAdd t1 t2) = Frac.add (fval t1) (fval t2).
Proof.
rewrite /fval normalize_add frac_of_mod_of_frac //.
by apply: Frac.all_vars_add; apply: fval_ok.
Qed.

Lemma fval_mul t1 t2 : fval (PMul t1 t2) = Frac.mul (fval t1) (fval t2).
Proof.
rewrite /fval normalize_mul frac_of_mod_of_frac //.
by apply: Frac.all_vars_mul; apply: fval_ok.
Qed.

Lemma gval_gone : gval PGOne = ∅.
Proof.
rewrite /gval normalize_gone dh_map_dh_of //; exact: wf_dh_empty.
Qed.

Lemma gval_ginv t : gval (PGInv t) = Vec.opp (gval t).
Proof.
rewrite /gval normalize_ginv dh_map_dh_of //.
by apply: wf_dh_opp; apply: gval_ok.
Qed.

Lemma gval_gmul t1 t2 : gval (PGMul t1 t2) = Vec.add (gval t1) (gval t2).
Proof.
rewrite /gval normalize_gmul dh_map_dh_of //.
by apply: wf_dh_add; apply: gval_ok.
Qed.

Lemma gval_exp t1 t2 : gval (PExp t1 t2) = Vec.scale (fval t2) (gval t1).
Proof.
rewrite /gval normalize_exp dh_map_dh_of //.
by apply: wf_dh_scale; [apply: fval_ok|apply: gval_ok].
Qed.

Lemma fval_sound x y : fval x = fval y → normalize x = normalize y.
Proof. by move=> e; rewrite normalize_fvalE [normalize y]normalize_fvalE e. Qed.

Lemma gval_sound x y : gval x = gval y → normalize x = normalize y.
Proof. by move=> e; rewrite normalize_gvalE [normalize y]normalize_gvalE e. Qed.

Lemma normalize_PT1 o x1 x2 :
  normalize x1 = normalize x2 → normalize (PT1 o x1) = normalize (PT1 o x2).
Proof. by move=> e; case: o => [kt| | | |] /=; rewrite e. Qed.

Lemma normalize_PT2 o x1 x2 y1 y2 :
  normalize x1 = normalize x2 → normalize y1 = normalize y2 →
  normalize (PT2 o x1 y1) = normalize (PT2 o x2 y2).
Proof. by move=> e1 e2; case: o => /=; rewrite e1 e2. Qed.

Lemma normalize_sound x y : x ∼ y → normalize x = normalize y.
Proof.
elim=> {x y}.
- by [].
- by move=> x y _ ->.
- by move=> x y z _ -> _ ->.
- by move=> o x1 x2 _; apply: normalize_PT1.
- by move=> o x1 x2 y1 y2 _ e1 _ e2; apply: normalize_PT2.
- by move=> x y; apply: fval_sound; rewrite !fval_add; ring.
- by move=> x y z; apply: fval_sound; rewrite !fval_add; ring.
- by move=> x; apply: fval_sound; rewrite fval_add fval_zero; ring.
- by move=> x; apply: fval_sound; rewrite fval_add fval_opp fval_zero; ring.
- by move=> x y; apply: fval_sound; rewrite !fval_mul; ring.
- by move=> x y z; apply: fval_sound; rewrite !fval_mul; ring.
- by move=> x; apply: fval_sound; rewrite fval_mul fval_one; ring.
- move=> x y z; apply: fval_sound.
  by rewrite !fval_mul !fval_add !fval_mul; ring.
- move=> x nx; apply: fval_sound; rewrite fval_mul fval_inv fval_one.
  have nz : fval x ≠ Frac.zero.
    by move=> e; apply: nx; rewrite (fval_sound _ PZero) // e fval_zero.
  by field.
- by apply: fval_sound; rewrite fval_inv fval_zero Frac.inv_zero.
- move=> u v; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite !gval_gmul !Vec.lookup_add.
  by move: (gval u !!! k) (gval v !!! k) => a b; ring.
- move=> u v w; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite !gval_gmul !Vec.lookup_add.
  by move: (gval u !!! k) (gval v !!! k) (gval w !!! k) => a b c; ring.
- move=> u; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite gval_gmul gval_gone Vec.lookup_add FMap.lookup_empty.
  by move: (gval u !!! k) => a; ring.
- move=> u; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite gval_gmul gval_ginv gval_gone Vec.lookup_add Vec.lookup_opp.
  by rewrite FMap.lookup_empty; move: (gval u !!! k) => a; ring.
- move=> g a b; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite !gval_exp fval_mul !Vec.lookup_scale.
  by move: (gval g !!! k) (fval a) (fval b) => x y z; ring.
- move=> g a b; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite gval_gmul !gval_exp fval_add Vec.lookup_add !Vec.lookup_scale.
  by move: (gval g !!! k) (fval a) (fval b) => x y z; ring.
- move=> g; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite gval_exp fval_one Vec.lookup_scale.
  by move: (gval g !!! k) => x; ring.
- move=> u v x; apply: gval_sound; apply/FMap.fmap_eq => k.
  rewrite gval_exp !gval_gmul !gval_exp Vec.lookup_scale !Vec.lookup_add.
  rewrite !Vec.lookup_scale.
  by move: (gval u !!! k) (gval v !!! k) (fval x) => a b c; ring.
Qed.

End Values.

(** ** The setoid structure of [∼] *)

#[global] Instance term_equiv_equivalence : Equivalence term_equiv.
Proof. by split; [exact: E_refl|exact: E_sym|exact: E_trans]. Qed.

#[global] Instance PT1_proper o : Proper (term_equiv ==> term_equiv) (PT1 o).
Proof. by move=> ?? e; apply: E_PT1. Qed.

#[global] Instance PT2_proper o :
  Proper (term_equiv ==> term_equiv ==> term_equiv) (PT2 o).
Proof. by move=> ?? e1 ?? e2; apply: E_PT2. Qed.

#[global] Instance flat_is_ring :
  Poly.IsRing term_equiv PZero POne PAdd PMul POpp.
Proof.
split.
- exact: E_add_zero.
- exact: E_add_comm.
- by move=> x y z; symmetry; apply: E_add_assoc.
- exact: E_mul_one.
- exact: E_mul_comm.
- by move=> x y z; symmetry; apply: E_mul_assoc.
- exact: E_distr.
- by move=> x y; reflexivity.
- exact: E_add_opp.
Qed.

Lemma flat_rth :
  ring_theory PZero POne PAdd PMul (λ x y, PAdd x (POpp y)) POpp term_equiv.
Proof. exact: flat_is_ring. Qed.

Lemma term_equiv_setoid : Setoid_Theory pre_term term_equiv.
Proof. exact: term_equiv_equivalence. Qed.

Lemma flat_ring_ext : ring_eq_ext PAdd PMul POpp term_equiv.
Proof. by split; apply _. Qed.

Add Ring flat_equiv_ring : flat_rth (setoid term_equiv_setoid flat_ring_ext).

#[global] Instance PGMul_assoc : Assoc term_equiv PGMul.
Proof. by move=> u v w; symmetry; apply: E_gmul_assoc. Qed.
#[global] Instance PGMul_comm : Comm term_equiv PGMul.
Proof. exact: E_gmul_comm. Qed.
#[global] Instance PGMul_left_id : LeftId term_equiv PGOne PGMul.
Proof. exact: E_gmul_one. Qed.

(** ** Field closure: encodings respect the field operations up to [∼] *)

Section FieldClosure.

Implicit Types (x : pre_term) (p : Poly.poly pre_term) (r : frac).
Implicit Types (a b : pre_term).

Lemma fval_encode_poly p :
  (∀ x, x ∈ Poly.vars p → wf_atom x) → fval (encode_poly p) = Frac.of_poly p.
Proof.
move=> h.
have hp : wf_frac (Frac.of_poly p).
  apply: Frac.all_vars_of_poly => m x mp xm; apply: h.
  by apply/Poly.elem_of_vars; exists m.
have -> : encode_poly p = mod_of_frac (Frac.of_poly p).
  by rewrite /mod_of_frac Frac.eval_of_poly.
by rewrite /fval normalize_wf ?frac_of_mod_of_frac //; exact: wf_mod_of_frac.
Qed.

Lemma fval_neq0 t : fval t ≠ Frac.zero → normalize t ≠ normalize PZero.
Proof. by move=> nz e; apply: nz; rewrite /fval e -/(fval PZero) fval_zero. Qed.

(** Nonzero polynomials over normal atoms evaluate to units. *)
Lemma poly_unit p :
  p ≠ Poly.zero → (∀ m x, m ∈ Poly.car p → x ∈ m → wf_atom x) →
  PMul (encode_poly p) (PInv (encode_poly p)) ∼ POne.
Proof.
move=> np h; apply: E_mul_inv; apply: fval_neq0.
rewrite fval_encode_poly.
  by move=> e; apply: np; apply: Frac.of_poly_inj; rewrite e Frac.zeroE.
by move=> x /Poly.elem_of_vars [m [mp xm]]; exact: h mp xm.
Qed.

#[global] Instance flat_is_inv : Frac.IsInv term_equiv PZero POne PMul PInv.
Proof.
split; last exact: E_inv_zero.
move=> a b ab.
have nz : normalize a ≠ normalize PZero.
  apply: fval_neq0 => e.
  have : fval (PMul a b) = fval POne by rewrite /fval (normalize_sound _ _ ab).
  rewrite fval_mul fval_one e Frac.mul_zero_l => e0.
  exact: (Frac.one_neq0 (eq_sym e0)).
transitivity (PMul (PInv a) (PMul a b)); first by rewrite ab; ring.
transitivity (PMul (PMul a (PInv a)) b); first by ring.
by rewrite (E_mul_inv a nz); ring.
Qed.

Lemma ef_add r1 r2 : wf_frac r1 → wf_frac r2 →
  PAdd (mod_of_frac r1) (mod_of_frac r2) ∼ mod_of_frac (Frac.add r1 r2).
Proof. by move=> h1 h2; symmetry; apply: (Frac.eval_add poly_unit). Qed.

Lemma ef_mul r1 r2 : wf_frac r1 → wf_frac r2 →
  PMul (mod_of_frac r1) (mod_of_frac r2) ∼ mod_of_frac (Frac.mul r1 r2).
Proof. by move=> h1 h2; symmetry; apply: (Frac.eval_mul poly_unit). Qed.

Lemma ef_opp r : POpp (mod_of_frac r) ∼ mod_of_frac (Frac.opp r).
Proof. by symmetry; apply: Frac.eval_opp. Qed.

Lemma ef_inv r : wf_frac r →
  PInv (mod_of_frac r) ∼ mod_of_frac (Frac.inv r).
Proof. by move=> h; symmetry; apply: (Frac.eval_inv poly_unit). Qed.

End FieldClosure.

(** ** Group closure: encodings respect the group operations up to [∼] *)

Section GroupClosure.

Implicit Types (m : dhmap) (r : frac).

Add Ring flat_frac_ring3 : (Frac.frac_ring_theory (T := pre_term)).

#[global] Instance PGMul_right_inv : RightInv term_equiv PGOne PGInv PGMul.
Proof. exact: E_gmul_inv. Qed.

Lemma gmul_one_r u : PGMul u PGOne ∼ u.
Proof. by rewrite E_gmul_comm; apply: E_gmul_one. Qed.

Lemma gmul_idem u : PGMul u u ∼ u → u ∼ PGOne.
Proof.
move=> uu; symmetry; transitivity (PGMul (PGMul u u) (PGInv u)).
  by rewrite uu; symmetry; apply: E_gmul_inv.
rewrite E_gmul_assoc E_gmul_inv; exact: gmul_one_r.
Qed.

Lemma exp_zero b : PExp b PZero ∼ PGOne.
Proof. by apply: gmul_idem; rewrite E_exp_add E_add_zero; reflexivity. Qed.

(** Exponentiation is the scalar action of [dh_of] ([Vec.eval]). *)
Local Abbreviation act := (λ r b, PExp b (mod_of_frac r)).

#[local] Instance act_proper r : Proper (term_equiv ==> term_equiv) (act r).
Proof. by move=> x y e; apply: E_PT2. Qed.

#[local] Instance dh_action : Vec.IsAction term_equiv PGMul PGOne act wf_frac.
Proof.
split.
- by move=> x; rewrite /= mod_of_frac_zero; apply: exp_zero.
- by move=> x; rewrite /= mod_of_frac_one; apply: E_exp_one.
- move=> a b x ha hb; rewrite /= -(ef_add _ _ ha hb).
  by symmetry; apply: E_exp_add.
- by move=> r x y _; apply: E_exp_gmul.
- by move=> a r x ha hr; rewrite /= E_exp_exp (ef_mul _ _ ha hr).
- exact: Frac.all_vars_opp.
Qed.

Lemma ed_mul m1 m2 : wf_dh m1 → wf_dh m2 →
  PGMul (dh_of m1) (dh_of m2) ∼ dh_of (Vec.add m1 m2).
Proof.
by move=> w1 w2; symmetry; apply: Vec.eval_add => k; exact: wf_dh_atoms.
Qed.

Lemma ed_inv m : wf_dh m → PGInv (dh_of m) ∼ dh_of (Vec.opp m).
Proof.
by move=> w; symmetry; apply: (Vec.eval_opp (i := PGInv)) => k;
  exact: wf_dh_atoms.
Qed.

Lemma ed_exp m r : wf_dh m → wf_frac r →
  PExp (dh_of m) (mod_of_frac r) ∼ dh_of (Vec.scale r m).
Proof.
move=> w hr; symmetry; apply: (Vec.eval_scale (i := PGInv)) => // k.
exact: wf_dh_atoms.
Qed.

End GroupClosure.

(** ** Completeness *)

Lemma term_equiv_normalize x : x ∼ normalize x.
Proof.
elim: x => [o|o x IH|o x1 IH1 x2 IH2].
- case: o => [n|a| | |]; try reflexivity.
  + by rewrite normalize_zero mod_of_frac_zero; reflexivity.
  + by rewrite normalize_one mod_of_frac_one; reflexivity.
  + by rewrite normalize_gone dh_of_empty; reflexivity.
- transitivity (PT1 o (normalize x)); first exact: E_PT1.
  case: o => [kt| | | |]; try reflexivity.
  + by rewrite normalize_opp {1}normalize_fvalE; apply: ef_opp.
  + by rewrite normalize_inv {1}normalize_fvalE; apply: ef_inv; apply: fval_ok.
  + rewrite normalize_ginv {1}normalize_gvalE; apply: ed_inv.
    exact: gval_ok.
- transitivity (PT2 o (normalize x1) (normalize x2)); first exact: E_PT2.
  case: o => [| | | | |]; try reflexivity.
  + rewrite normalize_add {1}normalize_fvalE {1}normalize_fvalE.
    by apply: ef_add; apply: fval_ok.
  + rewrite normalize_mul {1}normalize_fvalE {1}normalize_fvalE.
    by apply: ef_mul; apply: fval_ok.
  + rewrite normalize_gmul {1}normalize_gvalE {1}normalize_gvalE.
    by apply: ed_mul; exact: gval_ok.
  + rewrite normalize_exp {1}normalize_gvalE {1}normalize_fvalE.
    by apply: ed_exp; [exact: gval_ok|exact: fval_ok].
Qed.

Theorem normalize_equiv x y : x ∼ y ↔ normalize x = normalize y.
Proof.
split; first exact: normalize_sound.
move=> e; transitivity (normalize x); first exact: term_equiv_normalize.
by rewrite e; symmetry; apply: term_equiv_normalize.
Qed.


(** ** Terms *)

Theorem term_equiv_iff x y : x ∼ y ↔ fold_term x = fold_term y.
Proof.
rewrite normalize_equiv; split; first by move=> e; rewrite -fold_normalize e
  fold_normalize.
by move=> /(f_equal unfold_term); rewrite !unfold_fold.
Qed.

Corollary fold_term_surj (t : term) : ∃ x, fold_term x = t.
Proof. by exists (unfold_term t); exact: unfold_termK. Qed.
