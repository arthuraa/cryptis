From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat mset sms.
From cryptis.lib Require Import fmap poly poly_gcd frac vec.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.

(* The "non-free" operations -- arithmetic on exponents, the group product
   and exponentiation -- are represented indirectly, by a well-formed pre-term
   whose head is a field or group operation, which [is_non_free] recognises. *)
Abbreviation is_non_free := PreTerm.is_non_free.

Unset Elimination Schemes.
Inductive term :=
| TInt of Z
| TPair of term & term
| TNonce of nonce
| TKey of key_type & term
| TSeal of term & term
| THash of term
| TNonFree pt of PreTerm.wf pt & is_non_free pt.

Record aenc_key := AEncKey {
  seed_of_aenc_key : term;
}.

Record sign_key := SignKey {
  seed_of_sign_key : term;
}.

Record senc_key := SEncKey {
  seed_of_senc_key : term;
}.
Set Elimination Schemes.

Variant functionality := AENC | SIGN | SENC.

Definition func_of_key_type kt :=
  match kt with
  | AEnc | ADec => AENC
  | Sign | Verify => SIGN
  | SEnc => SENC
  end.

Definition func_of_term t :=
  match t with
  | TKey kt _ => Some (func_of_key_type kt)
  | _ => None
  end.

Implicit Types (t k : term) (ts : list term).

Coercion TNonce : nonce >-> term.

lock Definition term_of_aenc_key sk := TKey ADec (seed_of_aenc_key sk).
Coercion term_of_aenc_key : aenc_key >-> term.

lock Definition term_of_sign_key sk := TKey Sign (seed_of_sign_key sk).
Coercion term_of_sign_key : sign_key >-> term.

lock Definition term_of_senc_key sk := TKey SEnc (seed_of_senc_key sk).
Coercion term_of_senc_key : senc_key >-> term.

Lemma term_of_aenc_key_inj : Inj (=) (=) term_of_aenc_key.
Proof. rewrite unlock. by case=> [?] [?] [->]. Qed.

Lemma term_of_sign_key_inj : Inj (=) (=) term_of_sign_key.
Proof. rewrite unlock. by case=> [?] [?] [->]. Qed.

Lemma term_of_senc_key_inj : Inj (=) (=) term_of_senc_key.
Proof. rewrite unlock. by case=> [?] [?] [->]. Qed.

(* We use a different name for the default induction scheme, as it does not
   allow us to recurse under exponentials.  Later, we'll prove term_ind, which
   does allow this. *)
Scheme term_ind' := Induction for term Sort Prop.

Fixpoint unfold_term t :=
  match t with
  | TInt n => PreTerm.PT0 (O0Int n)
  | TPair t1 t2 => PreTerm.PT2 O2Pair (unfold_term t1) (unfold_term t2)
  | TNonce l => PreTerm.PT0 (O0Nonce l)
  | TKey kt t => PreTerm.PT1 (O1Key kt) (unfold_term t)
  | TSeal k t => PreTerm.PT2 O2Seal (unfold_term k) (unfold_term t)
  | THash t => PreTerm.PT1 O1Hash (unfold_term t)
  | TNonFree pt _ _ => pt
  end.


(* [simpl never], so that simplifying a fold never evaluates [wf]. *)
Definition fold_nonfree pt :=
  if decide (PreTerm.wf pt ∧ is_non_free pt) is left pf then
    TNonFree pt (proj1 pf) (proj2 pf)
  else TInt 0 (*should never*).
Arguments fold_nonfree : simpl never.

Fixpoint fold_term_predef pt :=
  match pt with
  | PreTerm.PT0 (O0Int n) => TInt n
  | PreTerm.PT2 O2Pair pt1 pt2 =>
    TPair (fold_term_predef pt1) (fold_term_predef pt2)
  | PreTerm.PT0 (O0Nonce l) => TNonce l
  | PreTerm.PT1 (O1Key kt) pt => TKey kt (fold_term_predef pt)
  | PreTerm.PT2 O2Seal k pt => TSeal (fold_term_predef k) (fold_term_predef pt)
  | PreTerm.PT1 O1Hash pt => THash (fold_term_predef pt)
  | _ => fold_nonfree pt
  end.

lock Definition fold_term pt := fold_term_predef (PreTerm.normalize pt).

Lemma wf_unfold_term t : PreTerm.wf (unfold_term t).
Proof.
elim/term_ind': t.
- by move=> z; apply: PreTerm.wf_free0.
- by move=> t1 IH1 t2 IH2; apply/PreTerm.wf_free2.
- by move=> a; apply: PreTerm.wf_free0.
- by move=> kt t IH; apply/PreTerm.wf_free1.
- by move=> t1 IH1 t2 IH2; apply/PreTerm.wf_free2.
- by move=> t IH; apply/PreTerm.wf_free1.
- by move=> pt w nf; exact: w.
Qed.
Hint Resolve wf_unfold_term : core.

Lemma wf_unfold_terms ts :
  Forall (λ pt, PreTerm.wf pt) (unfold_term <$> ts).
Proof.
elim: ts => /= [|t ts IH]; first by constructor.
by constructor; [exact: wf_unfold_term|exact: IH].
Qed.

Lemma TNonFree_irr pt (w1 w2 : PreTerm.wf pt) (n1 n2 : is_non_free pt) :
  TNonFree pt w1 n1 = TNonFree pt w2 n2.
Proof. by rewrite (proof_irrel w1 w2) (proof_irrel n1 n2). Qed.

Lemma fold_predef_NonFree {pt} (wf : PreTerm.wf pt) (nf : is_non_free pt) :
  fold_term_predef pt = TNonFree pt wf nf.
Proof.
have -> : fold_term_predef pt = fold_nonfree pt.
  by case: pt wf nf => [[]|[] ?|[] ? ?].
rewrite /fold_nonfree; case: decide => [pf|npf]; last by case: npf.
exact: TNonFree_irr.
Qed.

Lemma unfold_termK t : fold_term (unfold_term t) = t.
Proof.
rewrite [fold_term]unlock (PreTerm.normalize_wf _ (wf_unfold_term t)).
elim /term_ind': t.
- by move=> z /=.
- by move=> t1 IH1 t2 IH2 /=; rewrite IH1 IH2.
- by move=> l /=.
- by move=> kt t IH /=; rewrite IH.
- by move=> k IH1 t IH2 /=; rewrite IH1 IH2.
- by move=> t IH /=; rewrite IH.
- by move=> pt wf nf; apply: fold_predef_NonFree.
Qed.

Lemma unfold_fold_predef pt :
  PreTerm.wf pt → unfold_term (fold_term_predef pt) = pt.
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2] w.
- case N: (is_non_free (PreTerm.PT0 o)).
    by rewrite (fold_predef_NonFree w ltac:(by rewrite N)).
  by case: o w N.
- case N: (is_non_free (PreTerm.PT1 o t)).
    by rewrite (fold_predef_NonFree w ltac:(by rewrite N)).
  have wt : PreTerm.wf t.
    by move: N => /orb_false_elim [M D]; apply/(PreTerm.wf_free1 _ _ M D).
  by case: o w N => [kt| | | |] w N //=; rewrite IH.
- case N: (is_non_free (PreTerm.PT2 o t1 t2)).
    by rewrite (fold_predef_NonFree w ltac:(by rewrite N)).
  have [w1 w2] : PreTerm.wf t1 ∧ PreTerm.wf t2.
    by move: N => /orb_false_elim [M D]; apply/(PreTerm.wf_free2 _ _ _ M D).
  by case: o w N => [| | | | |] w N //=; rewrite IH1 // IH2.
Qed.

Lemma unfold_fold pt : unfold_term (fold_term pt) = PreTerm.normalize pt.
Proof.
rewrite [fold_term]unlock unfold_fold_predef //.
exact: PreTerm.wf_normalize.
Qed.

Lemma fold_termK pt : PreTerm.wf pt -> unfold_term (fold_term pt) = pt.
Proof.
by move=> wf; rewrite unfold_fold (PreTerm.normalize_wf _ wf).
Qed.

Lemma fmap_fold_termK pts :
  Forall (fun pt => PreTerm.wf pt) pts ->
  unfold_term <$> (fold_term <$> pts) = pts.
Proof.
move=> /list.Forall_forall wfs. rewrite -list_fmap_compose -[RHS]list_fmap_id.
by apply/Forall_fmap_ext/Forall_forall=> pt /wfs ?; rewrite /= fold_termK.
Qed.

Lemma fmap_unfold_termK ts : fold_term <$> (unfold_term <$> ts) = ts.
Proof.
rewrite -list_fmap_compose -[RHS]list_fmap_id.
apply/Forall_fmap_ext/list.Forall_forall => t _; exact: unfold_termK.
Qed.

Lemma fold_normalize pt : fold_term (PreTerm.normalize pt) = fold_term pt.
Proof. by rewrite -unfold_fold unfold_termK. Qed.

#[global] Instance unfold_term_inj : Inj (=) (=) unfold_term.
Proof. by move=> t1 t2 /(f_equal fold_term); rewrite !unfold_termK. Qed.

#[global] Instance term_eq_dec : EqDecision term :=
  inj_eq_dec unfold_term.

#[global] Instance term_countable : Countable term :=
  inj_countable' unfold_term fold_term unfold_termK.

#[global] Instance term_inhabited : Inhabited term.
Proof. exact: (populate (TInt 0)). Qed.

Canonical termO := leibnizO term.

#[global] Instance aenc_key_eq_dec : EqDecision aenc_key.
Proof. solve_decision. Defined.
#[global] Instance aenc_key_countable : Countable aenc_key.
Proof. apply: (inj_countable' seed_of_aenc_key AEncKey); by case. Qed.
#[global] Instance aenc_key_inhabited : Inhabited aenc_key :=
  populate (AEncKey inhabitant).

#[global] Instance sign_key_eq_dec : EqDecision sign_key.
Proof. solve_decision. Defined.
#[global] Instance sign_key_countable : Countable sign_key.
Proof. apply: (inj_countable' seed_of_sign_key SignKey); by case. Qed.
#[global] Instance sign_key_inhabited : Inhabited sign_key :=
  populate (SignKey inhabitant).

#[global] Instance senc_key_eq_dec : EqDecision senc_key.
Proof. solve_decision. Defined.
#[global] Instance senc_key_countable : Countable senc_key.
Proof. apply: (inj_countable' seed_of_senc_key SEncKey); by case. Qed.
#[global] Instance senc_key_inhabited : Inhabited senc_key :=
  populate (SEncKey inhabitant).

Lemma normalize_unfold t :
  PreTerm.normalize (unfold_term t) = unfold_term t.
Proof. by rewrite (PreTerm.normalize_wf _ (wf_unfold_term t)). Qed.

Lemma fmap_normalize_unfold ts :
  PreTerm.normalize <$> (unfold_term <$> ts) = unfold_term <$> ts.
Proof.
rewrite -{2}(list_fmap_id (unfold_term <$> ts)).
apply: Forall_fmap_ext_1. apply/Forall_forall => pt.
move=> /list_elem_of_fmap [t [-> _]]; exact: normalize_unfold.
Qed.

(** Multisets, group products and fractions over terms need an order on
    terms; we take the order of their pre-terms. *)
#[global] Instance term_lexico : Lexico term :=
  λ t1 t2, lexico (unfold_term t1) (unfold_term t2).

#[global] Instance term_lexico_strict : StrictOrder (@lexico term _).
Proof.
split; first by move=> t; exact: (irreflexivity lexico (unfold_term t)).
move=> t1 t2 t3; exact: (@transitivity _ (@lexico PreTerm.pre_term _) _).
Qed.

#[global] Instance term_lexico_trichotomyT : TrichotomyT (@lexico term _).
Proof.
refine (λ t1 t2,
  match trichotomyT lexico (unfold_term t1) (unfold_term t2) with
  | inleft (left p) => inleft (left p)
  | inleft (right e) => inleft (right _)
  | inright p => inright p
  end).
abstract (exact: unfold_term_inj e).
Defined.

Abbreviation term_order := (@MSet.le term _).

Lemma term_orderE t1 t2 :
  term_order t1 t2 ↔ MSet.le (unfold_term t1) (unfold_term t2).
Proof.
split; first by case=> [->|?]; [left|right].
by case=> [/unfold_term_inj ->|?]; [left|right].
Qed.

Abbreviation tfrac := (Frac.frac term).

(** [pre_vec t] reads [t] as an element of the Diffie-Hellman group over
    pre-terms. *)
#[local] Abbreviation pre_vec t := (PreTerm.to_vec (unfold_term t)).

(* The Diffie-Hellman group: [TGMul] is the group operation.  It lives in the
   *base* of an exponential, where [TExp] distributes over it; the field
   operations [TMul] and [TSum] below live in the exponent, where it does
   not. *)
lock Definition TGOne := fold_term (PreTerm.of_vec ∅).
lock Definition TGMul t1 t2 :=
  fold_term (PreTerm.gmul (unfold_term t1) (unfold_term t2)).
lock Definition TGInv t := fold_term (PreTerm.ginv (unfold_term t)).

lock Definition TExp b e :=
  fold_term (PreTerm.exp (unfold_term b) (unfold_term e)).

Lemma unfold_TGOne : unfold_term TGOne = PreTerm.PT0 O0GOne.
Proof.
rewrite [TGOne]unlock unfold_fold -PreTerm.of_vec_empty.
by apply: PreTerm.normalize_wf; exact: PreTerm.wf_of_vec PreTerm.wf_dh_empty.
Qed.

Lemma unfold_TGMul t1 t2 :
  unfold_term (TGMul t1 t2) = PreTerm.gmul (unfold_term t1) (unfold_term t2).
Proof.
rewrite [TGMul]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_gmul; exact: wf_unfold_term.
Qed.

Lemma unfold_TGInv t : unfold_term (TGInv t) = PreTerm.ginv (unfold_term t).
Proof.
rewrite [TGInv]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_ginv; exact: wf_unfold_term.
Qed.

Lemma unfold_TExp b e :
  unfold_term (TExp b e) = PreTerm.exp (unfold_term b) (unfold_term e).
Proof.
rewrite unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_exp.
Qed.

Definition is_nonce t :=
  if t is TNonce _ then true else false.

Definition is_mod t :=
  if t is TNonFree pt _ _ then PreTerm.is_mod pt else false.

(** A DH term is a power or a group product; a base is any other term. *)
Definition is_dh t :=
  if t is TNonFree pt _ _ then PreTerm.is_dh pt else false.

Lemma is_nonce_unfold t : is_nonce t = PreTerm.is_nonce (unfold_term t).
Proof. by case: t => //= pt _ nf; move: nf; case: pt => [[]|? ?|? ? ?]. Qed.

Lemma is_mod_unfold t : is_mod t = PreTerm.is_mod (unfold_term t).
Proof. by case: t. Qed.

Lemma is_dh_unfold t : is_dh t = PreTerm.is_dh (unfold_term t).
Proof. by case: t. Qed.

(** [to_frac t] is the fraction that [t] denotes, over its atoms.  It is
    injective ([to_frac_inj]) and turns products, sums and inverses into field
    operations, so identities between exponents follow from field identities.
    *)
Definition to_frac t : tfrac :=
  Frac.map fold_term (PreTerm.to_frac (unfold_term t)).

#[local] Abbreviation pre_frac t := (PreTerm.to_frac (unfold_term t)).

Lemma unfold_to_frac t :
  Frac.map unfold_term (to_frac t) = PreTerm.to_frac (unfold_term t).
Proof.
apply: Frac.map_cancel => m x mr xm; apply: fold_termK.
by have /andb_True [] := PreTerm.to_frac_atoms _ (wf_unfold_term t) m x mr xm.
Qed.

Lemma to_frac_inj t1 t2 : to_frac t1 = to_frac t2 → t1 = t2.
Proof.
move=> /(f_equal (Frac.map unfold_term)); rewrite !unfold_to_frac.
move=> /(f_equal PreTerm.of_frac); rewrite !PreTerm.of_frac_to_frac //.
exact: unfold_term_inj.
Qed.

(* Canonical fractions normalise the sign of the denominator by its least
   monomial, so transporting numerators and denominators uses that
   [unfold_term] preserves the order of terms. *)
#[local] Lemma num_pre_frac t :
  Frac.num (pre_frac t) = Poly.map unfold_term (Frac.num (to_frac t)).
Proof.
rewrite -unfold_to_frac.
exact: (Frac.num_map unfold_term fold_term unfold_termK (λ a b h, h)).
Qed.

#[local] Lemma den_pre_frac t :
  Frac.den (pre_frac t) = Poly.map unfold_term (Frac.den (to_frac t)).
Proof.
rewrite -unfold_to_frac.
exact: (Frac.den_map unfold_term fold_term unfold_termK (λ a b h, h)).
Qed.

Lemma to_frac_Nmod t : negb (is_mod t) → to_frac t = Frac.var t.
Proof.
rewrite is_mod_unfold => nt.
apply: (Frac.map_inj unfold_term unfold_term_inj).
by rewrite unfold_to_frac Frac.map_var PreTerm.to_frac_Nmod.
Qed.

(** The atoms of an exponent are the variables of its fraction. *)
Definition atoms t : list term := Frac.vars (to_frac t).

Lemma elem_of_pre_frac_vars y t :
  y ∈ Frac.vars (pre_frac t) ↔ ∃ x, y = unfold_term x ∧ x ∈ atoms t.
Proof.
rewrite /atoms /Frac.vars num_pre_frac den_pre_frac elem_of_app.
rewrite !Poly.elem_of_vars_map; try exact: unfold_term_inj.
split.
- case=> [[x [-> xv]]|[x [-> xv]]]; exists x; split=> //;
    apply/elem_of_app; by [left|right].
- by case=> x [-> /elem_of_app [xv|xv]]; [left|right]; exists x.
Qed.

Lemma elem_of_atoms x t : x ∈ atoms t ↔ unfold_term x ∈ Frac.vars (pre_frac t).
Proof.
rewrite elem_of_pre_frac_vars; split; first by move=> xt; exists x.
by case=> y [/unfold_term_inj ->].
Qed.

Lemma atoms_Nmod t x : x ∈ atoms t → negb (is_mod x).
Proof.
rewrite elem_of_atoms is_mod_unfold => xt.
have := PreTerm.to_frac_atoms _ (wf_unfold_term t).
by move=> /Frac.all_vars_iff /(_ _ xt) /andb_True [].
Qed.

Lemma atoms_atom t x : negb (is_mod t) → x ∈ atoms t ↔ x = t.
Proof.
move=> nt; rewrite /atoms (to_frac_Nmod _ nt) Frac.varE /Frac.vars elem_of_app.
rewrite !Poly.elem_of_vars Frac.car_num_var Frac.car_den_of_poly; split.
- case=> -[m [/SMS.elem_of_singleton -> xm]].
    exact/MSet.elem_of_singleton.
  by case: (MSet.not_elem_of_empty _ xm).
- move=> ->; left; exists {[+ t +]}; split; first exact/SMS.elem_of_singleton.
  exact/MSet.elem_of_singleton.
Qed.

(** ** Terms from fractions

    [TFrac r] is the term that the fraction [r] denotes: it inverts
    [to_frac] ([TFrac_to_frac]), and [to_frac] inverts it on fractions over
    atoms ([to_frac_TFrac]). *)
lock Definition TFrac (r : tfrac) : term :=
  fold_term (PreTerm.of_frac (Frac.map unfold_term r)).

#[local] Lemma wf_frac_map_unfold (r : tfrac) :
  Frac.all_vars (λ x, negb (is_mod x)) r →
  PreTerm.wf_frac (Frac.map unfold_term r).
Proof.
move=> A; apply: (Frac.all_vars_map _ _ _ _ A) => x nx.
rewrite /PreTerm.wf_atom; apply/andb_True; split; first exact: wf_unfold_term.
by rewrite -is_mod_unfold.
Qed.

#[local] Lemma pre_frac_TFrac r :
  Frac.all_vars (λ x, negb (is_mod x)) r →
  pre_frac (TFrac r) = Frac.map unfold_term r.
Proof.
move=> /wf_frac_map_unfold W.
rewrite [TFrac]unlock fold_termK; last exact: PreTerm.wf_of_frac.
exact: PreTerm.to_frac_of_frac.
Qed.

Lemma to_frac_TFrac r :
  Frac.all_vars (λ x, negb (is_mod x)) r → to_frac (TFrac r) = r.
Proof.
move=> A; apply: (Frac.map_inj unfold_term unfold_term_inj).
by rewrite unfold_to_frac pre_frac_TFrac.
Qed.

Lemma TFrac_to_frac t : TFrac (to_frac t) = t.
Proof.
rewrite [TFrac]unlock unfold_to_frac PreTerm.of_frac_to_frac.
  exact: unfold_termK.
exact: wf_unfold_term.
Qed.

Lemma elem_of_atoms_frac x t : x ∈ atoms t ↔ x ∈ Frac.vars (to_frac t).
Proof. done. Qed.

Lemma all_vars_to_frac t : Frac.all_vars (λ x, negb (is_mod x)) (to_frac t).
Proof. by apply/Frac.all_vars_iff => x /elem_of_atoms_frac /atoms_Nmod. Qed.

#[local] Lemma unfold_TFrac r :
  Frac.all_vars (λ x, negb (is_mod x)) r →
  unfold_term (TFrac r) = PreTerm.of_frac (Frac.map unfold_term r).
Proof.
move=> /wf_frac_map_unfold W.
by rewrite [TFrac]unlock fold_termK //; exact: PreTerm.wf_of_frac.
Qed.

(** ** Field operations *)
Definition TOne := TFrac Frac.one.
Definition TZero := TFrac Frac.zero.
lock Definition TMul t1 t2 :=
  fold_term (PreTerm.mul (unfold_term t1) (unfold_term t2)).
lock Definition TSum t1 t2 :=
  fold_term (PreTerm.add (unfold_term t1) (unfold_term t2)).
lock Definition TInv t := fold_term (PreTerm.inv (unfold_term t)).
lock Definition TOpp t := fold_term (PreTerm.opp (unfold_term t)).

(* The HeapLang primitives compute the field operations on pre-terms. *)
Lemma unfold_TOne : unfold_term TOne = PreTerm.one.
Proof.
rewrite /TOne unfold_TFrac; last exact: Frac.all_vars_one.
by rewrite Frac.map_one PreTerm.of_frac_one.
Qed.

Lemma unfold_TZero : unfold_term TZero = PreTerm.PT0 O0Zero.
Proof.
rewrite /TZero unfold_TFrac; last exact: Frac.all_vars_zero.
by rewrite Frac.map_zero PreTerm.of_frac_zero.
Qed.

Lemma unfold_TMul t1 t2 :
  unfold_term (TMul t1 t2) = PreTerm.mul (unfold_term t1) (unfold_term t2).
Proof.
rewrite [TMul]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_mul; exact: wf_unfold_term.
Qed.

Lemma unfold_TSum t1 t2 :
  unfold_term (TSum t1 t2) = PreTerm.add (unfold_term t1) (unfold_term t2).
Proof.
rewrite [TSum]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_add; exact: wf_unfold_term.
Qed.

Lemma unfold_TInv t : unfold_term (TInv t) = PreTerm.inv (unfold_term t).
Proof.
rewrite [TInv]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_inv; exact: wf_unfold_term.
Qed.

Lemma unfold_TOpp t : unfold_term (TOpp t) = PreTerm.opp (unfold_term t).
Proof.
rewrite [TOpp]unlock unfold_fold PreTerm.normalize_wf //.
by apply: PreTerm.wf_opp; exact: wf_unfold_term.
Qed.

Lemma to_frac_TOne : to_frac TOne = Frac.one.
Proof. exact: to_frac_TFrac (Frac.all_vars_one _). Qed.

Lemma to_frac_TZero : to_frac TZero = Frac.zero.
Proof. exact: to_frac_TFrac (Frac.all_vars_zero _). Qed.

Lemma to_frac_TMul t1 t2 :
  to_frac (TMul t1 t2) = Frac.mul (to_frac t1) (to_frac t2).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_mul _ unfold_term_inj) !unfold_to_frac unfold_TMul.
by rewrite PreTerm.to_frac_mul //; exact: wf_unfold_term.
Qed.

Lemma to_frac_TSum t1 t2 :
  to_frac (TSum t1 t2) = Frac.add (to_frac t1) (to_frac t2).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_add _ unfold_term_inj) !unfold_to_frac unfold_TSum.
by rewrite PreTerm.to_frac_add //; exact: wf_unfold_term.
Qed.

Lemma to_frac_TInv t : to_frac (TInv t) = Frac.inv (to_frac t).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_inv _ unfold_term_inj) !unfold_to_frac unfold_TInv.
by rewrite PreTerm.to_frac_inv //; exact: wf_unfold_term.
Qed.

Lemma to_frac_TOpp t : to_frac (TOpp t) = Frac.opp (to_frac t).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_opp _ unfold_term_inj) !unfold_to_frac unfold_TOpp.
by rewrite PreTerm.to_frac_opp //; exact: wf_unfold_term.
Qed.

Lemma TInvK t : TInv (TInv t) = t.
Proof. by apply: to_frac_inj; rewrite !to_frac_TInv Frac.inv_inv. Qed.

(** ** Diffie-Hellman maps and logarithms

    [log k t] is the exponent of the base [k] in [t], read off the
    Diffie-Hellman map of [t]; the algebra of logarithms is in
    [algebra.v]. *)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

#[local] Lemma pre_vec_inj t1 t2 : pre_vec t1 = pre_vec t2 → t1 = t2.
Proof.
move=> e; apply: unfold_term_inj.
exact: (PreTerm.to_vec_inj _ _ (wf_unfold_term _) (wf_unfold_term _) e).
Qed.

#[local] Lemma pre_vec_TGOne : pre_vec TGOne = ∅.
Proof. by rewrite unfold_TGOne. Qed.

#[local] Lemma pre_vec_TGMul t1 t2 :
  pre_vec (TGMul t1 t2) = Vec.add (pre_vec t1) (pre_vec t2).
Proof.
by rewrite unfold_TGMul PreTerm.to_vec_gmul //; exact: wf_unfold_term.
Qed.

#[local] Lemma pre_vec_TGInv t : pre_vec (TGInv t) = Vec.opp (pre_vec t).
Proof.
by rewrite unfold_TGInv PreTerm.to_vec_ginv //; exact: wf_unfold_term.
Qed.

#[local] Lemma pre_vec_TExp b e (k : PreTerm.pre_term) :
  pre_vec (TExp b e) !!! k =
  Frac.mul (pre_vec b !!! k) (Frac.map unfold_term (to_frac e)).
Proof.
by rewrite unfold_TExp PreTerm.to_vec_exp // Vec.lookup_scale
  unfold_to_frac.
Qed.

#[local] Lemma wf_of_frac_pre_vec t (k : PreTerm.pre_term) :
  PreTerm.wf (PreTerm.of_frac (pre_vec t !!! k)).
Proof.
case: (decide (pre_vec t !!! k = Frac.zero)) => [->|nz].
  by apply: PreTerm.wf_of_frac; exact: Frac.all_vars_zero.
have [_ [_ ar]] := PreTerm.wf_to_vec _ (wf_unfold_term t) k nz.
exact: PreTerm.wf_of_frac.
Qed.

(** The exponent of the base [k] in [t]. *)
Definition log k t : term :=
  fold_term (PreTerm.of_frac (pre_vec t !!! unfold_term k)).

#[local] Lemma pre_frac_log k t :
  pre_frac (log k t) = pre_vec t !!! unfold_term k.
Proof.
rewrite /log fold_termK; last exact: wf_of_frac_pre_vec.
case: (decide (pre_vec t !!! unfold_term k = Frac.zero)) => [->|nz].
  by apply: PreTerm.to_frac_of_frac; exact: Frac.all_vars_zero.
have [_ [_ ar]] := PreTerm.wf_to_vec _ (wf_unfold_term t) _ nz.
exact: PreTerm.to_frac_of_frac.
Qed.

Lemma to_vec_log k t :
  pre_vec t !!! unfold_term k = Frac.map unfold_term (to_frac (log k t)).
Proof. by rewrite unfold_to_frac pre_frac_log. Qed.

(** The bases at which [t] has a nonzero logarithm. *)
Definition bases t : gset term := set_map fold_term (FMap.supp (pre_vec t)).

Lemma elem_of_bases k t : k ∈ bases t ↔ to_frac (log k t) ≠ Frac.zero.
Proof.
have E : to_frac (log k t) ≠ Frac.zero ↔
          pre_vec t !!! unfold_term k ≠ Frac.zero.
  rewrite to_vec_log; split=> nz e; apply: nz.
    by apply: (Frac.map_inj _ unfold_term_inj); rewrite e Frac.map_zero.
  by rewrite e Frac.map_zero.
rewrite /bases E elem_of_map; split.
- move=> [pk [-> /FMap.elem_of_supp nz]].
  have [wk _] := PreTerm.wf_to_vec _ (wf_unfold_term t) _ nz.
  by rewrite fold_termK.
- move=> nz; exists (unfold_term k); split; first by rewrite unfold_termK.
  exact/FMap.elem_of_supp.
Qed.

(** *** Fundamental laws of logarithms

    The other laws are derived in [algebra.v]. *)

Lemma log_inj t1 t2 : (∀ k, log k t1 = log k t2) → t1 = t2.
Proof.
move=> e; apply: pre_vec_inj; apply/FMap.fmap_eq => k.
case: (decide (PreTerm.wf k)) => [wk|nk].
  by rewrite -(fold_termK _ wk) -!pre_frac_log e.
have z t : pre_vec t !!! k = Frac.zero.
  case: (decide (pre_vec t !!! k = Frac.zero)) => // nz; case: nk.
  by case: (PreTerm.wf_to_vec _ (wf_unfold_term t) _ nz).
by rewrite !z.
Qed.

Lemma to_frac_log_TGOne k : to_frac (log k TGOne) = Frac.zero.
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite unfold_to_frac pre_frac_log pre_vec_TGOne FMap.lookup_empty.
by rewrite Frac.map_zero.
Qed.

Lemma to_frac_log_TGMul k t1 t2 :
  to_frac (log k (TGMul t1 t2)) =
  Frac.add (to_frac (log k t1)) (to_frac (log k t2)).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_add _ unfold_term_inj) !unfold_to_frac !pre_frac_log.
by rewrite pre_vec_TGMul Vec.lookup_add.
Qed.

Lemma to_frac_log_TGInv k t :
  to_frac (log k (TGInv t)) = Frac.opp (to_frac (log k t)).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_opp _ unfold_term_inj) !unfold_to_frac !pre_frac_log.
by rewrite pre_vec_TGInv Vec.lookup_opp.
Qed.

Lemma to_frac_log_TExp k b e :
  to_frac (log k (TExp b e)) = Frac.mul (to_frac (log k b)) (to_frac e).
Proof.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite (Frac.map_mul _ unfold_term_inj) !unfold_to_frac !pre_frac_log.
by rewrite pre_vec_TExp unfold_to_frac.
Qed.

Lemma to_frac_log_atom k u :
  negb (is_dh u) →
  to_frac (log k u) = if bool_decide (u = k) then Frac.one else Frac.zero.
Proof.
rewrite is_dh_unfold => G.
apply: (Frac.map_inj unfold_term unfold_term_inj).
rewrite unfold_to_frac pre_frac_log (PreTerm.to_vec_Ndh _ G).
rewrite FMap.lookup_singleton.
case: (bool_decide_reflect (u = k)) => [->|ne].
  by rewrite bool_decide_eq_true_2 // Frac.map_one.
have ne' : unfold_term k ≠ unfold_term u.
  by move=> /unfold_term_inj e; apply: ne; rewrite e.
by rewrite bool_decide_eq_false_2 // Frac.map_zero.
Qed.

Lemma log_neq0_Ndh k t : to_frac (log k t) ≠ Frac.zero → negb (is_dh k).
Proof.
move=> nz.
have nr : pre_vec t !!! unfold_term k ≠ Frac.zero.
  rewrite -pre_frac_log -unfold_to_frac -(Frac.map_zero unfold_term).
  by move=> /(Frac.map_inj _ unfold_term_inj).
have [_ [gk _]] := PreTerm.wf_to_vec _ (wf_unfold_term t) _ nr.
by rewrite is_dh_unfold.
Qed.
