(** Pre-term normalization
    ======================

    A pre-term is read as an exponent ([to_frac], a rational function over
    atoms) or as a Diffie-Hellman group element ([to_vec], a map from bases
    to logarithms); every head that a reading does not interpret is an atom,
    or a base.  [of_frac] and [of_vec] write canonical values back as
    pre-terms, by evaluating fractions and finite linear combinations in
    pre-term syntax ([Frac.eval], [Vec.eval]), and [normalize] evaluates each
    operation on the readings of its normalized arguments and writes the
    result back.  A lone atom is written as itself and a base with logarithm
    [1] as the base, so that the normal form of an atom does not depend on
    the reading that produced it.

    The exponents are rational functions with integer coefficients over
    atoms ([Frac.frac]), a field with [inv 0 = 0]; the Diffie-Hellman group (a
    symbolic model of a prime-order elliptic-curve group) is the free module
    over them on the bases ([Vec.vec]).  Writing [1G], [g ^ x], [u ⋅ v] and
    [u^-1] for its operations, two pre-terms have the same normal form if
    and only if they are equal according to the field laws for exponents,
    the group laws for [⋅] and the following equations ([normalize_equiv]
    in [core/term/presentation.v]):

    - [(g ^ a) ^ b = g ^ (a * b)]
    - [g ^ a ⋅ g ^ b = g ^ (a + b)]
    - [g ^ 1 = g]
    - [(u ⋅ v) ^ x = u^x ⋅ v^x]

    Normal forms are the pre-terms that [normalize] fixes ([wf]).  Their
    atoms satisfy [wf_atom], their fractions [wf_frac] and their
    Diffie-Hellman maps [wf_dh].  We have the following properties:

   - [normalize_wf : wf t -> normalize t = t]
   - [wf_normalize : wf (normalize t)]
   - [normalize_idem : normalize (normalize t) = normalize t]

*)

From stdpp Require Import sorting list numbers.
From cryptis Require Import lib.
From cryptis.lib Require Import list_sort fold ffun mset sms poly poly_gcd.
From cryptis.lib Require Import frac vec.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith Lia Ring.
From cryptis.core.pre_term Require Export base with_stdpp.

Module PreTerm.
Import base.PreTerm.

Local Abbreviation poly := (Poly.poly pre_term).
Local Abbreviation frac := (Frac.frac pre_term).

Fixpoint height (pt : pre_term) : nat :=
  match pt with
  | PT0 _ => 1
  | PT1 _ pt => S (height pt)
  | PT2 _ pt1 pt2 => S (Nat.max (height pt1) (height pt2))
  end.

(** ** Readings *)

Implicit Types (t u : pre_term).

Abbreviation dhmap := (Vec.vec pre_term pre_term).

Definition is_mod t : bool :=
  match t with
  | PT0 O0Zero | PT0 O0One | PT1 O1Opp _ | PT1 O1Inv _
  | PT2 O2Add _ _ | PT2 O2Mul _ _ => true
  | _ => false
  end.

Definition is_dh t : bool :=
  match t with
  | PT0 O0GOne | PT1 O1GInv _ | PT2 O2GMul _ _ | PT2 O2Exp _ _ => true
  | _ => false
  end.

Fixpoint to_frac t : frac :=
  match t with
  | PT0 O0Zero => Frac.zero
  | PT0 O0One => Frac.one
  | PT1 O1Opp t1 => Frac.opp (to_frac t1)
  | PT1 O1Inv t1 => Frac.inv (to_frac t1)
  | PT2 O2Add t1 t2 => Frac.add (to_frac t1) (to_frac t2)
  | PT2 O2Mul t1 t2 => Frac.mul (to_frac t1) (to_frac t2)
  | _ => Frac.var t
  end.

Fixpoint to_vec t : dhmap :=
  match t with
  | PT0 O0GOne => ∅
  | PT1 O1GInv t1 => Vec.opp (to_vec t1)
  | PT2 O2GMul t1 t2 => Vec.add (to_vec t1) (to_vec t2)
  | PT2 O2Exp t1 t2 => Vec.scale (to_frac t2) (to_vec t1)
  | _ => {[t := Frac.one]}
  end.

(** ** Writing values back

    The write-backs evaluate the free structures in pre-term syntax, with
    each atom or base standing for itself ([Poly.eval], [Frac.eval],
    [Vec.eval]). *)

Definition encode_poly (p : Poly.poly pre_term) : pre_term :=
  Poly.eval (PT2 O2Add) (PT0 O0Zero) (PT1 O1Opp) (PT2 O2Mul) (PT0 O0One) id p.

Definition of_frac (r : frac) : pre_term :=
  Frac.eval (PT2 O2Add) (PT0 O0Zero) (PT1 O1Opp) (PT2 O2Mul) (PT0 O0One)
    (PT1 O1Inv) id r.

(** A base with logarithm [1] is the base itself, so that a power of an atom
    to the [1] has the normal form of the atom. *)
Definition mk_exp b (r : frac) : pre_term :=
  if bool_decide (r = Frac.one) then b else PT2 O2Exp b (of_frac r).

Definition of_vec (m : dhmap) : pre_term :=
  Vec.eval (PT2 O2GMul) (PT0 O0GOne) (λ r b, PT2 O2Exp b (of_frac r)) id m.

Lemma of_vecE m :
  of_vec m =
  fold_tree (PT2 O2GMul) (PT0 O0GOne)
    ((λ e, mk_exp e.1 e.2) <$> FFun.to_list m).
Proof. by rewrite /of_vec Vec.evalE FFun.evalE. Qed.

(** ** Smart constructors *)

Definition opp t := of_frac (Frac.opp (to_frac t)).
Definition inv t := of_frac (Frac.inv (to_frac t)).
Definition add t1 t2 := of_frac (Frac.add (to_frac t1) (to_frac t2)).
Definition mul t1 t2 := of_frac (Frac.mul (to_frac t1) (to_frac t2)).
Definition ginv t := of_vec (Vec.opp (to_vec t)).
Definition gmul t1 t2 := of_vec (Vec.add (to_vec t1) (to_vec t2)).
Definition exp t1 t2 := of_vec (Vec.scale (to_frac t2) (to_vec t1)).
Definition log k t := of_frac (to_vec t !!! k).

(** ** Normalization *)

Fixpoint normalize t : pre_term :=
  match t with
  | PT0 O0Zero => of_frac Frac.zero
  | PT0 O0One => of_frac Frac.one
  | PT0 O0GOne => of_vec ∅
  | PT0 o => PT0 o
  | PT1 O1Opp t1 => opp (normalize t1)
  | PT1 O1Inv t1 => inv (normalize t1)
  | PT1 O1GInv t1 => ginv (normalize t1)
  | PT1 o t1 => PT1 o (normalize t1)
  | PT2 O2Add t1 t2 => add (normalize t1) (normalize t2)
  | PT2 O2Mul t1 t2 => mul (normalize t1) (normalize t2)
  | PT2 O2GMul t1 t2 => gmul (normalize t1) (normalize t2)
  | PT2 O2Exp t1 t2 => exp (normalize t1) (normalize t2)
  | PT2 o t1 t2 => PT2 o (normalize t1) (normalize t2)
  end.

(** Each equation below holds by computation; rewriting with them keeps
    [simpl] away from the smart constructors, [of_frac], [of_vec] and
    [∅]. *)

Lemma normalize_zero : normalize (PT0 O0Zero) = of_frac Frac.zero.
Proof. by []. Qed.

Lemma normalize_one : normalize (PT0 O0One) = of_frac Frac.one.
Proof. by []. Qed.

Lemma normalize_opp t : normalize (PT1 O1Opp t) = opp (normalize t).
Proof. by []. Qed.

Lemma normalize_inv t : normalize (PT1 O1Inv t) = inv (normalize t).
Proof. by []. Qed.

Lemma normalize_add t1 t2 :
  normalize (PT2 O2Add t1 t2) = add (normalize t1) (normalize t2).
Proof. by []. Qed.

Lemma normalize_mul t1 t2 :
  normalize (PT2 O2Mul t1 t2) = mul (normalize t1) (normalize t2).
Proof. by []. Qed.

Lemma normalize_ginv t : normalize (PT1 O1GInv t) = ginv (normalize t).
Proof. by []. Qed.

Lemma normalize_gmul t1 t2 :
  normalize (PT2 O2GMul t1 t2) = gmul (normalize t1) (normalize t2).
Proof. by []. Qed.

Lemma normalize_exp t1 t2 :
  normalize (PT2 O2Exp t1 t2) = exp (normalize t1) (normalize t2).
Proof. by []. Qed.

(** ** Round trips *)

Section RoundTrips.

Add Ring flat_frac_ring : (Frac.frac_ring_theory (T := pre_term)).

Implicit Types (r : frac) (m : dhmap) (p : Poly.poly pre_term).

#[local] Lemma to_frac_atom t : is_mod t = false → to_frac t = Frac.var t.
Proof. by case: t => [[]|[] ?|[] ? ?]. Qed.

Lemma to_vec_base t : is_dh t = false → to_vec t = {[t := Frac.one]}.
Proof. by case: t => [[]|[] ?|[] ? ?]. Qed.

#[local] Lemma to_frac_of_frac_atoms r :
  (∀ x, x ∈ Frac.vars r → is_mod x = false) →
  to_frac (of_frac r) = r.
Proof.
move=> h; rewrite /of_frac -[RHS]Frac.eval_var_id.
apply: (Frac.eval_hom to_frac).
- by move=> a b.
- by move=> a.
- by move=> a b.
- by move=> a.
- by move=> x xr /=; apply: to_frac_atom; apply: h.
Qed.

#[local] Lemma to_vec_of_vec_atoms m :
  (∀ k, m !!! k ≠ Frac.zero → is_dh k = false) →
  (∀ k x, x ∈ Frac.vars (m !!! k) → is_mod x = false) →
  to_vec (of_vec m) = m.
Proof.
move=> hk hv; rewrite /of_vec -[RHS]Vec.eval_basis_id.
apply: (Vec.eval_hom to_vec).
- by move=> a b.
- move=> k r /FFun.elem_of_to_list [kr nr] /=.
  by rewrite to_vec_base // hk // kr.
- move=> k r /FFun.elem_of_to_list [kr nr] /=.
  rewrite to_vec_base ?hk ?kr // to_frac_of_frac_atoms // => x.
  by rewrite -kr; apply: hv.
Qed.

Lemma lookup_add_neq0 m1 m2 k :
  Vec.add m1 m2 !!! k ≠ Frac.zero →
  m1 !!! k ≠ Frac.zero ∨ m2 !!! k ≠ Frac.zero.
Proof. exact: Vec.lookup_add_neq0. Qed.

Lemma of_frac_var a : of_frac (Frac.var a) = a.
Proof. exact: Frac.eval_var. Qed.

Lemma of_vec_single k : of_vec {[k := Frac.one]} = k.
Proof. exact: (Vec.eval_basis _ _ _ id k). Qed.

End RoundTrips.

(** ** Normal forms *)

#[local] Definition fixed_atom a := normalize a = a ∧ is_mod a = false.
#[local] Definition fixed_base b := normalize b = b ∧ is_dh b = false.

Section NormalForms.

Add Ring flat_frac_ring' : (Frac.frac_ring_theory (T := pre_term)).

Implicit Types (r : frac) (m : dhmap).

Lemma mod_not_dh t : is_mod t = true → is_dh t = false.
Proof. by case: t => [[]|[] ?|[] ? ?]. Qed.

Lemma dh_not_mod t : is_dh t = true → is_mod t = false.
Proof. by case: t => [[]|[] ?|[] ? ?]. Qed.

Lemma to_vec_O0GOne : to_vec (PT0 O0GOne) = ∅.
Proof. by []. Qed.

Lemma to_vec_O1GInv t : to_vec (PT1 O1GInv t) = Vec.opp (to_vec t).
Proof. by []. Qed.

Lemma to_vec_O2GMul t1 t2 :
  to_vec (PT2 O2GMul t1 t2) = Vec.add (to_vec t1) (to_vec t2).
Proof. by []. Qed.

Lemma to_vec_O2Exp t1 t2 :
  to_vec (PT2 O2Exp t1 t2) = Vec.scale (to_frac t2) (to_vec t1).
Proof. by []. Qed.

Lemma normalize_gone : normalize (PT0 O0GOne) = of_vec ∅.
Proof. by []. Qed.

Lemma vars_var a x : x ∈ Frac.vars (Frac.var a) ↔ x = a.
Proof.
rewrite /Frac.vars elem_of_app !Poly.elem_of_vars Frac.varE.
rewrite Frac.num_of_poly Frac.den_of_poly Poly.varE Poly.oneE; split.
- case=> [] [M [/Poly.elem_of_monos_mono -> xM]].
    exact/MSet.elem_of_singleton.
  by case: (MSet.not_elem_of_empty _ xM).
- by move=> ->; left; exists {[+ a +]}; rewrite Poly.elem_of_monos_mono
    MSet.elem_of_singleton.
Qed.

Lemma vars_one_zero (r : frac) x :
  r = Frac.one ∨ r = Frac.zero → x ∉ Frac.vars r.
Proof. by case=> ->; [exact: Frac.vars_one|exact: Frac.vars_zero]. Qed.

#[local] Lemma normalize_of_frac r :
  (∀ x, x ∈ Frac.vars r → fixed_atom x) →
  normalize (of_frac r) = of_frac r.
Proof.
move=> h.
have R q : Frac.all_vars fixed_atom q → to_frac (of_frac q) = q.
  by move=> /Frac.all_vars_iff hq; apply: to_frac_of_frac_atoms => x /hq [].
have : normalize (of_frac r) = of_frac (to_frac (of_frac r)) ∧
       Frac.all_vars fixed_atom (to_frac (of_frac r)).
  apply: (Frac.eval_ind (λ s, normalize s = of_frac (to_frac s) ∧
                              Frac.all_vars fixed_atom (to_frac s))).
  - by split; [exact: normalize_zero|exact: Frac.all_vars_zero].
  - by split; [exact: normalize_one|exact: Frac.all_vars_one].
  - move=> x xr; have [nx fx] := h x xr.
    rewrite /= to_frac_atom // of_frac_var; split=> //.
    exact: Frac.all_vars_var (h x xr).
  - move=> a b [na fa] [nb fb] /=; split; last exact: Frac.all_vars_add.
    by rewrite /add na nb !R.
  - move=> a [na fa] /=; split; last exact: Frac.all_vars_opp.
    by rewrite /opp na R.
  - move=> a b [na fa] [nb fb] /=; split; last exact: Frac.all_vars_mul.
    by rewrite /mul na nb !R.
  - move=> a [na fa] /=; split; last exact: Frac.all_vars_inv.
    by rewrite /inv na R.
have fr : Frac.all_vars fixed_atom r by apply/Frac.all_vars_iff.
by rewrite R //; case.
Qed.

#[local] Lemma normalize_of_vec m :
  (∀ k, m !!! k ≠ Frac.zero → fixed_base k) →
  (∀ k x, x ∈ Frac.vars (m !!! k) → fixed_atom x) →
  normalize (of_vec m) = of_vec m.
Proof.
move=> hk hv.
have R n : (∀ k, n !!! k ≠ Frac.zero → fixed_base k) →
    (∀ k, Frac.all_vars fixed_atom (n !!! k)) → to_vec (of_vec n) = n.
  move=> nk nv; apply: to_vec_of_vec_atoms; first by move=> k /nk [].
  by move=> k x /(proj1 (Frac.all_vars_iff _ _) (nv k)) [].
have Q1 b : fixed_base b →
    (∀ k, to_vec b !!! k ≠ Frac.zero → fixed_base k) ∧
    (∀ k, Frac.all_vars fixed_atom (to_vec b !!! k)).
  move=> fb; rewrite to_vec_base; last exact: (proj2 fb).
  split=> k; rewrite FFun.lookup_singleton.
    by case: bool_decide_reflect => [->|].
  by case: bool_decide; [exact: Frac.all_vars_one|exact: Frac.all_vars_zero].
have : normalize (of_vec m) = of_vec (to_vec (of_vec m)) ∧
       (∀ k, to_vec (of_vec m) !!! k ≠ Frac.zero → fixed_base k) ∧
       (∀ k, Frac.all_vars fixed_atom (to_vec (of_vec m) !!! k)).
  apply: (Vec.eval_ind (λ s, normalize s = of_vec (to_vec s) ∧
    (∀ k, to_vec s !!! k ≠ Frac.zero → fixed_base k) ∧
    (∀ k, Frac.all_vars fixed_atom (to_vec s !!! k)))).
  - split=> //; split=> k; rewrite to_vec_O0GOne FFun.lookup_empty //.
    exact: Frac.all_vars_zero.
  - move=> k r /FFun.elem_of_to_list [kr nr] /=.
    have fk : fixed_base k by apply: hk; rewrite kr.
    split; last exact: Q1.
    by rewrite (proj1 fk) (to_vec_base _ (proj2 fk)) of_vec_single.
  - move=> k r /FFun.elem_of_to_list [kr nr] /=.
    have fk : fixed_base k by apply: hk; rewrite kr.
    have fr : ∀ x, x ∈ Frac.vars r → fixed_atom x.
      by move=> x; rewrite -kr; apply: hv.
    have er : to_frac (of_frac r) = r.
      by apply: to_frac_of_frac_atoms => x /fr [].
    have [K V] := Q1 k fk.
    rewrite (proj1 fk) (normalize_of_frac _ fr) /exp er.
    split=> //; split=> k'; rewrite Vec.lookup_scale.
      by move=> nk; apply: K => z; apply: nk; rewrite z Frac.mul_zero_l.
    by apply: Frac.all_vars_mul => //; apply/Frac.all_vars_iff.
  - move=> a b [na [ka va]] [nb [kb vb]] /=.
    rewrite /gmul na nb !R //; split=> //.
    split=> k; first by case/lookup_add_neq0; [apply: ka|apply: kb].
    by rewrite Vec.lookup_add; apply: Frac.all_vars_add; [exact: va|exact: vb].
have fm : ∀ k, Frac.all_vars fixed_atom (m !!! k).
  by move=> k; apply/Frac.all_vars_iff => x; apply: hv.
by rewrite R //; case.
Qed.

End NormalForms.

(* Idempotence needs an invariant on the leaves of the readings, since the
   subterms of a normal form need not be normal forms; [wf] replaces it once
   [normalize_idem] holds. *)
Module Internal.
Section Canon.

Add Ring flat_frac_ring_canon : (Frac.frac_ring_theory (T := pre_term)).

Implicit Types (r : frac) (m : dhmap).

(** [canon] characterizes normal forms: free nodes over normal forms, and
    encodings of values whose atoms and bases are normal forms. *)
Inductive canon : pre_term → Prop :=
| canon_free0 o :
  is_mod (PT0 o) = false → is_dh (PT0 o) = false → canon (PT0 o)
| canon_free1 o t :
  is_mod (PT1 o t) = false → is_dh (PT1 o t) = false →
  canon t → canon (PT1 o t)
| canon_free2 o t1 t2 :
  is_mod (PT2 o t1 t2) = false → is_dh (PT2 o t1 t2) = false →
  canon t1 → canon t2 → canon (PT2 o t1 t2)
| canon_frac r :
  (∀ x, x ∈ Frac.vars r → canon x) →
  (∀ x, x ∈ Frac.vars r → is_mod x = false) →
  canon (of_frac r)
| canon_dh m :
  (∀ k, m !!! k ≠ Frac.zero → canon k) →
  (∀ k, m !!! k ≠ Frac.zero → is_dh k = false) →
  (∀ k x, x ∈ Frac.vars (m !!! k) → canon x) →
  (∀ k x, x ∈ Frac.vars (m !!! k) → is_mod x = false) →
  canon (of_vec m).

Definition nf_props n : Prop :=
  normalize n = n ∧
  of_frac (to_frac n) = n ∧
  of_vec (to_vec n) = n ∧
  (∀ x, x ∈ Frac.vars (to_frac n) → canon x ∧ is_mod x = false) ∧
  (∀ k, to_vec n !!! k ≠ Frac.zero → canon k ∧ is_dh k = false) ∧
  (∀ k x, x ∈ Frac.vars (to_vec n !!! k) → canon x ∧ is_mod x = false).

Lemma nf_props_atom n : canon n → is_mod n = false → is_dh n = false →
  normalize n = n → nf_props n.
Proof.
move=> cn fn gn nn; rewrite /nf_props to_frac_atom // to_vec_base //.
rewrite of_frac_var of_vec_single.
split=> //; split=> //; split=> //; split.
  by move=> x /vars_var ->.
split=> k; rewrite FFun.lookup_singleton.
  by case: bool_decide_reflect => [->|].
move=> x xv; exfalso; move: xv; apply: vars_one_zero.
by case: bool_decide; [left|right].
Qed.

Lemma canon_props n : canon n → nf_props n.
Proof.
elim=> {n}.
- move=> o fo go; apply: nf_props_atom => //; first exact: canon_free0.
  by case: o fo go.
- move=> o t fo go ct IH; apply: nf_props_atom => //.
    exact: canon_free1.
  by case: o fo go => //= *; rewrite (proj1 IH).
- move=> o t1 t2 fo go c1 IH1 c2 IH2; apply: nf_props_atom => //.
    exact: canon_free2.
  by case: o fo go => //= *; rewrite (proj1 IH1) (proj1 IH2).
- move=> r cr IH fr.
  have pr := to_frac_of_frac_atoms r fr.
  have nr : normalize (of_frac r) = of_frac r.
    apply: normalize_of_frac => x xr.
    by split; [exact: (proj1 (IH x xr))|exact: fr].
  case E: (is_mod (of_frac r)).
    rewrite /nf_props pr to_vec_base ?mod_not_dh // of_vec_single.
    split=> //; split=> //; split=> //; split.
      by move=> x xr; split; [apply: cr|apply: fr].
    split=> k; rewrite FFun.lookup_singleton.
      case: bool_decide_reflect => [->|] // _.
      split; last exact: mod_not_dh.
      exact: canon_frac.
    move=> x xv; exfalso; move: xv; apply: vars_one_zero.
    by case: bool_decide; [left|right].
  have er : r = Frac.var (of_frac r) by rewrite -{1}pr to_frac_atom.
  by apply: IH; rewrite {2}er; apply/vars_var.
- move=> m ck IHk gk cv IHv fv.
  have pm := to_vec_of_vec_atoms m gk fv.
  have nm : normalize (of_vec m) = of_vec m.
    apply: normalize_of_vec => [k nk|k x xv]; split.
    + exact: (proj1 (IHk k nk)).
    + exact: gk.
    + exact: (proj1 (IHv k x xv)).
    + exact: fv xv.
  case E: (is_dh (of_vec m)).
    rewrite /nf_props pm to_frac_atom ?dh_not_mod // of_frac_var.
    split=> //; split=> //; split=> //; split.
      move=> x /vars_var ->; split; last exact: dh_not_mod.
      exact: canon_dh.
    by split=> [k nk|k x xv]; split;
      [apply: ck|apply: gk|apply: cv xv|apply: fv xv].
  have em : m = {[of_vec m := Frac.one]}.
    by rewrite -{1}pm to_vec_base.
  apply: IHk.
  rewrite [X in X !!! _]em FFun.lookup_singleton bool_decide_true //.
  exact: Frac.one_neq0.
Qed.

Lemma canon_normalize t : canon (normalize t).
Proof.
have frac_case : ∀ r,
    (∀ x, x ∈ Frac.vars r → canon x ∧ is_mod x = false) →
    canon (of_frac r).
  by move=> r h; apply: canon_frac => x /h [].
have av : ∀ n, canon n →
    Frac.all_vars (λ x, canon x ∧ is_mod x = false) (to_frac n).
  by move=> n /canon_props [_ [_ [_ [h _]]]]; apply/Frac.all_vars_iff.
have dh_case : ∀ m,
    (∀ k, m !!! k ≠ Frac.zero → canon k ∧ is_dh k = false) →
    (∀ k, Frac.all_vars (λ x, canon x ∧ is_mod x = false) (m !!! k)) →
    canon (of_vec m).
  move=> m hk hv; apply: canon_dh => [k /hk []|k /hk []|k x|k x] //.
  - by move=> /(proj1 (Frac.all_vars_iff _ _) (hv k)) [].
  - by move=> /(proj1 (Frac.all_vars_iff _ _) (hv k)) [].
have dk : ∀ n, canon n → ∀ k,
    to_vec n !!! k ≠ Frac.zero → canon k ∧ is_dh k = false.
  by move=> n /canon_props [_ [_ [_ [_ [h _]]]]].
have dv : ∀ n, canon n → ∀ k,
    Frac.all_vars (λ x, canon x ∧ is_mod x = false) (to_vec n !!! k).
  move=> n /canon_props [_ [_ [_ [_ [_ h]]]]] k; apply/Frac.all_vars_iff.
  exact: h k.
elim: t => [o|o t IH|o t1 IH1 t2 IH2].
- case: o => [n|a| | |]; try by apply: canon_free0.
  + by apply: frac_case => x xv; case: (Frac.vars_zero x xv).
  + by apply: frac_case => x xv; case: (Frac.vars_one x xv).
  + rewrite normalize_gone; apply: dh_case => k; rewrite FFun.lookup_empty //.
    exact: Frac.all_vars_zero.
- case: o => [kt| | | |] /=; try by apply: canon_free1.
  + apply: frac_case; apply/Frac.all_vars_iff; apply: Frac.all_vars_opp.
    exact: av.
  + apply: frac_case; apply/Frac.all_vars_iff; apply: Frac.all_vars_inv.
    exact: av.
  + apply: dh_case => k; rewrite Vec.lookup_opp.
      by move=> nk; apply: (dk _ IH) => e; apply: nk; rewrite e Frac.opp_zero.
    by apply: Frac.all_vars_opp; apply: dv.
- case: o => [| | | | |] /=; try by apply: canon_free2.
  + apply: frac_case; apply/Frac.all_vars_iff.
    by apply: Frac.all_vars_add; apply: av.
  + apply: frac_case; apply/Frac.all_vars_iff.
    by apply: Frac.all_vars_mul; apply: av.
  + apply: dh_case => k.
      by case/lookup_add_neq0; [apply: (dk _ IH1)|apply: (dk _ IH2)].
    by rewrite Vec.lookup_add; apply: Frac.all_vars_add; apply: dv.
  + apply: dh_case => k; rewrite Vec.lookup_scale.
      move=> nk; apply: (dk _ IH1) => z; apply: nk.
      by rewrite z Frac.mul_zero_l.
    by apply: Frac.all_vars_mul; [apply: dv|apply: av].
Qed.

End Canon.
End Internal.
Import Internal.

Theorem normalize_idem t : normalize (normalize t) = normalize t.
Proof. exact: (proj1 (canon_props _ (canon_normalize t))). Qed.


(** ** Recognizers *)

Definition is_nonce pt := if pt is PT0 (O0Nonce _) then true else false.

(** [is_non_free] recognizes the heads that [term] represents indirectly
    ([TNonFree] in [core/term/base.v]). *)
Definition is_non_free pt := is_mod pt || is_dh pt.

Lemma Is_true_negb b : negb b ↔ b = false.
Proof. by case: b. Qed.

(** ** Derived operations *)

Definition one := PT0 O0One.

(** [wf] recognizes the normal forms. *)
Definition wf pt : bool := bool_decide (normalize pt = pt).

(** The atoms of normal forms are normal forms that are not field
    operations. *)
Definition wf_atom x : bool := wf x && negb (is_mod x).

Definition wf_frac (r : frac) : Prop := Frac.all_vars wf_atom r.

Section API.

Add Ring frac_ring_api : (Frac.frac_ring_theory (T := pre_term)).

Implicit Types (r : frac) (m : dhmap) (s : SMS.sms pre_term).

Lemma wfP pt : wf pt ↔ normalize pt = pt.
Proof. exact: bool_decide_spec. Qed.

#[local] Lemma wf_canon pt : wf pt ↔ canon pt.
Proof.
rewrite wfP; split=> [<-|/canon_props [//]]; exact: canon_normalize.
Qed.

Lemma normalize_wf pt : wf pt → normalize pt = pt.
Proof. by move=> /wfP. Qed.

Lemma wf_normalize pt : wf (normalize pt).
Proof. by apply/wfP; exact: normalize_idem. Qed.

Lemma wf_free0 o :
  is_mod (PT0 o) = false → is_dh (PT0 o) = false → wf (PT0 o).
Proof. by case: o => // *; apply/wfP. Qed.

Lemma wf_free1 o t :
  is_mod (PT1 o t) = false → is_dh (PT1 o t) = false → wf (PT1 o t) ↔ wf t.
Proof.
rewrite !wfP.
by case: o => [kt| | | |] //= _ _; split=> [[]|->].
Qed.

Lemma wf_free2 o t1 t2 :
  is_mod (PT2 o t1 t2) = false → is_dh (PT2 o t1 t2) = false →
  wf (PT2 o t1 t2) ↔ wf t1 ∧ wf t2.
Proof.
rewrite !wfP.
by case: o => //= _ _; split=> [[-> ->]|[-> ->]].
Qed.

#[local] Lemma canon_wf_atoms r :
  wf_frac r →
  ∀ x, x ∈ Frac.vars r → canon x ∧ is_mod x = false.
Proof.
move=> /Frac.all_vars_iff h x /h /andb_True [/wf_canon cx /Is_true_negb fx].
by split.
Qed.

Lemma to_frac_Nmod pt : negb (is_mod pt) → to_frac pt = Frac.var pt.
Proof. by move=> /Is_true_negb; exact: to_frac_atom. Qed.

Lemma to_frac_of_frac r : wf_frac r → to_frac (of_frac r) = r.
Proof.
move=> /Frac.all_vars_iff h; apply: to_frac_of_frac_atoms => x /h.
by move=> /andb_True [_ /Is_true_negb].
Qed.

Lemma wf_of_frac r :
  wf_frac r → wf (of_frac r).
Proof.
move=> /canon_wf_atoms h; apply/wf_canon; apply: canon_frac => x /h [] //.
Qed.

Lemma of_frac_to_frac pt : wf pt → of_frac (to_frac pt) = pt.
Proof. by move=> /wf_canon /canon_props [_ []]. Qed.

Lemma to_frac_atoms pt :
  wf pt → wf_frac (to_frac pt).
Proof.
move=> /wf_canon /canon_props [_ [_ [_ [h _]]]]; apply/Frac.all_vars_iff.
move=> x /h [cx fx]; apply/andb_True; split; first exact/wf_canon.
exact/Is_true_negb.
Qed.

(** The keys of a well-formed map are bases, and its logarithms have
    normal atoms. *)
Definition wf_dh m : Prop :=
  ∀ k, m !!! k ≠ Frac.zero →
    wf k ∧ negb (is_dh k) ∧
    wf_frac (m !!! k).

Lemma wf_dh_atoms m k :
  wf_dh m → wf_frac (m !!! k).
Proof.
move=> w; case: (decide (m !!! k = Frac.zero)) => [->|nk].
  exact: Frac.all_vars_zero.
by have [_ [_ h]] := w k nk.
Qed.

#[local] Lemma wf_dh_canon m : wf_dh m →
  (∀ k, m !!! k ≠ Frac.zero → canon k ∧ is_dh k = false) ∧
  (∀ k x, x ∈ Frac.vars (m !!! k) → canon x ∧ is_mod x = false).
Proof.
move=> w; split.
  move=> k nk; have [/wf_canon ck [gk _]] := w k nk.
  by split=> //; move: gk => /Is_true_negb.
by move=> k x; apply: canon_wf_atoms; apply: wf_dh_atoms.
Qed.

Lemma to_vec_Ndh b : negb (is_dh b) → to_vec b = {[b := Frac.one]}.
Proof. by move=> /Is_true_negb; exact: to_vec_base. Qed.

Lemma wf_of_vec m : wf_dh m → wf (of_vec m).
Proof.
move=> /wf_dh_canon [hk hv]; apply/wf_canon.
apply: canon_dh => [k /hk []|k /hk []|k x /hv []|k x /hv []] //.
Qed.

Lemma to_vec_of_vec m : wf_dh m → to_vec (of_vec m) = m.
Proof.
move=> /wf_dh_canon [hk hv]; apply: to_vec_of_vec_atoms.
  by move=> k /hk [].
by move=> k x /hv [].
Qed.

Lemma of_vec_to_vec pt : wf pt → of_vec (to_vec pt) = pt.
Proof. by move=> /wf_canon /canon_props [_ [_ []]]. Qed.

Lemma to_vec_inj t1 t2 : wf t1 → wf t2 → to_vec t1 = to_vec t2 → t1 = t2.
Proof. by move=> w1 w2 e; rewrite -(of_vec_to_vec _ w1) e of_vec_to_vec. Qed.

Lemma wf_to_vec pt : wf pt → wf_dh (to_vec pt).
Proof.
move=> /wf_canon /canon_props [_ [_ [_ [_ [hk hv]]]]] k nk.
have [ck gk] := hk k nk; split; first exact/wf_canon.
split; first by apply/Is_true_negb.
apply/Frac.all_vars_iff => x /hv [cx fx]; apply/andb_True.
by split; [exact/wf_canon|exact/Is_true_negb].
Qed.

Lemma wf_dh_empty : wf_dh ∅.
Proof. by move=> k; rewrite FFun.lookup_empty. Qed.

Lemma wf_dh_add m1 m2 : wf_dh m1 → wf_dh m2 → wf_dh (Vec.add m1 m2).
Proof.
move=> w1 w2 k nz; rewrite Vec.lookup_add.
have A : wf_frac (Frac.add (m1 !!! k) (m2 !!! k)).
  by apply: Frac.all_vars_add; apply: wf_dh_atoms.
by case/lookup_add_neq0: nz => [/w1|/w2] [wk [gk _]].
Qed.

Lemma wf_dh_opp m : wf_dh m → wf_dh (Vec.opp m).
Proof.
move=> w k; rewrite Vec.lookup_opp => nz.
have n : m !!! k ≠ Frac.zero by move=> e; apply: nz; rewrite e Frac.opp_zero.
have [wk [gk ak]] := w k n; split=> //; split=> //.
exact: Frac.all_vars_opp.
Qed.

Lemma wf_dh_scale r m :
  wf_frac r → wf_dh m →
    wf_dh (Vec.scale r m).
Proof.
move=> ar w k; rewrite Vec.lookup_scale => nz.
have n : m !!! k ≠ Frac.zero by move=> e; apply: nz; rewrite e Frac.mul_zero_l.
have [wk [gk ak]] := w k n; split=> //; split=> //.
exact: Frac.all_vars_mul.
Qed.

(** ** Smart constructors on normal forms *)

#[local] Lemma wf_frac_to_vec t k : wf t → wf_frac (to_vec t !!! k).
Proof.
move=> wt; case: (decide (to_vec t !!! k = Frac.zero)) => [->|nz].
  exact: Frac.all_vars_zero.
by have [_ [_ ar]] := wf_to_vec _ wt k nz.
Qed.

Lemma wf_log k t : wf t → wf (log k t).
Proof. by move=> wt; apply: wf_of_frac; exact: wf_frac_to_vec. Qed.

Lemma to_frac_log k t : wf t → to_frac (log k t) = to_vec t !!! k.
Proof. by move=> wt; apply: to_frac_of_frac; exact: wf_frac_to_vec. Qed.

Lemma wf_opp t : wf t → wf (opp t).
Proof.
move=> wt; apply: wf_of_frac; apply: Frac.all_vars_opp.
exact: to_frac_atoms.
Qed.

Lemma wf_inv t : wf t → wf (inv t).
Proof.
move=> wt; apply: wf_of_frac; apply: Frac.all_vars_inv.
exact: to_frac_atoms.
Qed.

Lemma wf_add t1 t2 : wf t1 → wf t2 → wf (add t1 t2).
Proof.
by move=> w1 w2; apply: wf_of_frac; apply: Frac.all_vars_add;
  apply: to_frac_atoms.
Qed.

Lemma wf_mul t1 t2 : wf t1 → wf t2 → wf (mul t1 t2).
Proof.
by move=> w1 w2; apply: wf_of_frac; apply: Frac.all_vars_mul;
  apply: to_frac_atoms.
Qed.

Lemma wf_ginv t : wf t → wf (ginv t).
Proof. by move=> wt; apply: wf_of_vec; apply: wf_dh_opp; apply: wf_to_vec. Qed.

Lemma wf_gmul t1 t2 : wf t1 → wf t2 → wf (gmul t1 t2).
Proof.
by move=> w1 w2; apply: wf_of_vec; apply: wf_dh_add; apply: wf_to_vec.
Qed.

Lemma wf_exp b e : wf b → wf e → wf (exp b e).
Proof.
by move=> wb we; apply: wf_of_vec; apply: wf_dh_scale;
  [exact: to_frac_atoms|exact: wf_to_vec].
Qed.

Lemma to_frac_opp t : wf t → to_frac (opp t) = Frac.opp (to_frac t).
Proof.
move=> wt; apply: to_frac_of_frac; apply: Frac.all_vars_opp.
exact: to_frac_atoms.
Qed.

Lemma to_frac_inv t : wf t → to_frac (inv t) = Frac.inv (to_frac t).
Proof.
move=> wt; apply: to_frac_of_frac; apply: Frac.all_vars_inv.
exact: to_frac_atoms.
Qed.

Lemma to_frac_add t1 t2 :
  wf t1 → wf t2 → to_frac (add t1 t2) = Frac.add (to_frac t1) (to_frac t2).
Proof.
move=> w1 w2; apply: to_frac_of_frac; apply: Frac.all_vars_add;
  exact: to_frac_atoms.
Qed.

Lemma to_frac_mul t1 t2 :
  wf t1 → wf t2 → to_frac (mul t1 t2) = Frac.mul (to_frac t1) (to_frac t2).
Proof.
move=> w1 w2; apply: to_frac_of_frac; apply: Frac.all_vars_mul;
  exact: to_frac_atoms.
Qed.

Lemma to_vec_ginv t : wf t → to_vec (ginv t) = Vec.opp (to_vec t).
Proof.
by move=> wt; apply: to_vec_of_vec; apply: wf_dh_opp; apply: wf_to_vec.
Qed.

Lemma to_vec_gmul t1 t2 :
  wf t1 → wf t2 → to_vec (gmul t1 t2) = Vec.add (to_vec t1) (to_vec t2).
Proof.
by move=> w1 w2; apply: to_vec_of_vec; apply: wf_dh_add; apply: wf_to_vec.
Qed.

Lemma to_vec_exp b e :
  wf b → wf e → to_vec (exp b e) = Vec.scale (to_frac e) (to_vec b).
Proof.
by move=> wb we; apply: to_vec_of_vec; apply: wf_dh_scale;
  [exact: to_frac_atoms|exact: wf_to_vec].
Qed.

Lemma of_vec_singleton b r :
  r ≠ Frac.zero → of_vec {[b := r]} = mk_exp b r.
Proof. by move=> nr; rewrite /of_vec Vec.evalE FFun.eval_singleton. Qed.

Lemma of_frac_zero : of_frac Frac.zero = PT0 O0Zero.
Proof. exact: Frac.eval_zero. Qed.

Lemma of_frac_one : of_frac Frac.one = PT0 O0One.
Proof. exact: Frac.eval_one. Qed.

Lemma of_vec_empty : of_vec ∅ = PT0 O0GOne.
Proof. exact: Vec.eval_empty. Qed.

End API.

End PreTerm.
