(** Exponentials of pre-terms

    The base and the exponent of a power ([base_mk_exp], [expo_mk_exp]), the
    logarithms of products and powers ([dh_map_gmul], [dh_map_exp]), and the
    powers of non-products: their base, exponent and logarithms
    ([dh_map_Ngmul], [exp_frac_Ngmul]). *)

From stdpp Require Import sorting list numbers.
From cryptis Require Import lib.
From cryptis.lib Require Import list_sort fmap mset sms poly poly_gcd frac vec.
From mathcomp Require Import ssreflect.
From Stdlib Require Import Lia.
From cryptis.core.pre_term Require Import base with_stdpp normalize.

Module PreTerm.
Import base.PreTerm normalize.PreTerm.

Local Abbreviation poly := (Poly.poly pre_term).
Local Abbreviation frac := (Frac.frac pre_term).

Section Exponentials.

Add Ring frac_ring_G : (Frac.frac_ring_theory (T := pre_term)).

(** ** Bases and exponents *)

Lemma is_exp_mk_exp b r :
  r ≠ Frac.one → wf_frac r →
  is_exp (mk_exp b r) = Poly.is_mono (Frac.num r).
Proof.
move=> n1 ar; rewrite /mk_exp bool_decide_eq_false_2 //.
by rewrite [is_exp _]/= frac_of_mod_of_frac.
Qed.

Lemma mk_exp_Ngmul b r n :
  negb (is_dh b) → wf_frac r →
  Frac.num r = Poly.mono n → negb (is_gmul (mk_exp b r)).
Proof.
move=> gb ar nr; case: (decide (r = Frac.one)) => [e1|n1].
  by rewrite /mk_exp bool_decide_eq_true_2 //; exact: Ndh_Ngmul.
rewrite /is_gmul (is_exp_mk_exp _ _ n1 ar) nr.
by rewrite Poly.is_mono_mono; case: is_dh.
Qed.

Variant is_exp_spec pt : bool → Prop :=
| IsExp b e of pt = PT2 O2Exp b e & Poly.is_mono (Frac.num (frac_of e)) = true :
  is_exp_spec pt true
| NotExp of base pt = pt & expo pt = one : is_exp_spec pt false.

Lemma is_expP pt : is_exp_spec pt (is_exp pt).
Proof.
case E: (is_exp pt); last by constructor; rewrite /base /expo E.
by case: pt E => [[]|[] ?|[] b e] // E; econstructor.
Qed.

Lemma base_expN pt : negb (is_exp pt) → base pt = pt.
Proof. by case: is_expP. Qed.

Lemma expo_expN pt : negb (is_exp pt) → expo pt = one.
Proof. by case: is_expP. Qed.

Lemma base_exp b e :
  Poly.is_mono (Frac.num (frac_of e)) = true → base (PT2 O2Exp b e) = b.
Proof. by move=> me; rewrite /base [is_exp _]/= me. Qed.

Lemma base_Nexp pt : wf pt → negb (is_exp (base pt)).
Proof.
move=> wpt; case E: (is_exp pt).
  case: (is_expP pt) E => [b e ept me|//] _.
  have [_ [_ [_ [_ [_ [gb _]]]]]] := wf_exp_parts _ _ _ wpt ept.
  by rewrite ept base_exp //; exact: Ndh_Nexp.
by rewrite (base_expN pt ltac:(by rewrite E)) E.
Qed.

Lemma is_gmul_base pt : wf pt → is_gmul (base pt) = is_gmul pt.
Proof.
move=> wpt; case E: (is_exp pt); last first.
  by rewrite (base_expN pt ltac:(by rewrite E)).
have /Is_true_negb -> := is_exp_Ngmul pt ltac:(by rewrite E).
case: (is_expP pt) E => [b e ept me|//] _.
have [_ [_ [_ [_ [_ [gb _]]]]]] := wf_exp_parts _ _ _ wpt ept.
by rewrite ept base_exp //; apply/Is_true_negb; exact: Ndh_Ngmul.
Qed.

Lemma base_mk_exp b r n :
  r ≠ Frac.one → wf_frac r →
  Frac.num r = Poly.mono n → base (mk_exp b r) = b.
Proof.
move=> n1 ar nr; rewrite /base (is_exp_mk_exp _ _ n1 ar) nr.
by rewrite /mk_exp bool_decide_eq_false_2 // Poly.is_mono_mono.
Qed.

Lemma expo_mk_exp b r n :
  r ≠ Frac.one → wf_frac r →
  Frac.num r = Poly.mono n → expo (mk_exp b r) = mod_of_frac r.
Proof.
move=> n1 ar nr; rewrite /expo (is_exp_mk_exp _ _ n1 ar) nr.
by rewrite /mk_exp bool_decide_eq_false_2 // Poly.is_mono_mono.
Qed.

Lemma wf_one : wf one.
Proof. by apply/wfP; exact: mod_of_frac_one. Qed.

Lemma wf_base pt : wf pt → wf (base pt).
Proof.
rewrite /base; case: (is_expP pt) => [b e ept _|_ _] wpt //.
by have [_ [_ [_ [_ [wb _]]]]] := wf_exp_parts _ _ _ wpt ept; rewrite ept.
Qed.

Lemma wf_expo pt : wf pt → wf (expo pt).
Proof.
rewrite /expo; case: (is_expP pt) => [b e ept _|_ _] wpt; last exact: wf_one.
have [_ [_ [_ [ee [_ [_ ae]]]]]] := wf_exp_parts _ _ _ wpt ept.
by rewrite ept /= ee; apply: wf_mod_of_frac.
Qed.

Lemma dh_map_gmul s : (∀ t, t ∈ s → wf t) → dh_map (gmul s) = dh_sum s.
Proof. by move=> h; apply: dh_map_dh_of; apply: wf_dh_sum. Qed.

Lemma dh_map_exp_frac b r :
  wf b → wf_frac r →
  dh_map (exp_frac b r) = Vec.scale r (dh_map b).
Proof.
by move=> wb ar; apply: dh_map_dh_of; apply: wf_dh_scale => //;
  apply: wf_dh_map.
Qed.

Lemma dh_map_exp b e :
  wf b → wf e → dh_map (exp b e) = Vec.scale (frac_of e) (dh_map b).
Proof. by move=> wb we; apply: dh_map_exp_frac => //; apply: frac_of_atoms. Qed.

Lemma dh_map_inj t1 t2 : wf t1 → wf t2 → dh_map t1 = dh_map t2 → t1 = t2.
Proof. by move=> w1 w2 e; rewrite -(dh_of_dh_map _ w1) e dh_of_dh_map. Qed.

(** ** Logarithms of products *)

Add Ring poly_ring_L : (Poly.poly_ring_theory (T := pre_term)).

Lemma dh_sum_inv_singleton t :
  dh_sum (SMS.inv {[+ t +]}) = Vec.opp (dh_map t).
Proof.
apply/FMap.fmap_eq => k.
by rewrite lookup_dh_sum Vec.lookup_opp Frac.ssum_inv Frac.ssum_singleton.
Qed.

Lemma dh_sum_pair (t1 t2 : pre_term) :
  dh_sum {[+ t1; t2 +]} =
  Vec.add (dh_map t1) (dh_map t2).
Proof.
apply/FMap.fmap_eq => k.
by rewrite lookup_dh_sum Frac.ssum_disj_union
  !Frac.ssum_singleton Vec.lookup_add.
Qed.

Lemma gmul_empty : gmul ∅ = PT0 O0GOne.
Proof.
rewrite /gmul; have -> : dh_sum ∅ = ∅.
  apply/FMap.fmap_eq => k.
  by rewrite lookup_dh_sum Frac.ssum_empty FMap.lookup_empty.
exact: dh_of_empty.
Qed.

(** ** Powers of non-products

    A non-product is a power of a base that is neither a power nor a product;
    raising it to a Laurent monomial yields another such power. *)

Lemma base_Ndh pt :
  wf pt → negb (is_gmul pt) → negb (is_dh (base pt)).
Proof.
move=> wpt; rewrite /is_gmul /base.
case: (is_expP pt) => [b e ept _|_ _] Ng.
  have [_ [_ [_ [_ [_ [gb _]]]]]] := wf_exp_parts _ _ _ wpt ept.
  by rewrite ept.
by move: Ng; case: (is_dh pt).
Qed.

Lemma mono_num_expo pt :
  wf pt → negb (is_gmul pt) → Frac.mono_num (frac_of (expo pt)).
Proof.
move=> wpt Ng; rewrite /expo; case: (is_expP pt) => [b e ept me|_ _].
  by rewrite ept /=; apply/Poly.is_monoP; rewrite me.
by rewrite frac_of_one; exists ∅; rewrite Frac.num_one Poly.oneE.
Qed.

Lemma dh_map_Ngmul pt :
  wf pt → negb (is_gmul pt) → dh_map pt = {[base pt := frac_of (expo pt)]}.
Proof.
move=> wpt; rewrite /is_gmul /base /expo.
case: (is_expP pt) => [b e ept _|_ _] Ng.
  by have [em _] := wf_exp_parts _ _ _ wpt ept; rewrite em ept.
rewrite frac_of_one dh_map_Ndh //.
by move: Ng; case: (is_dh pt).
Qed.

Lemma exp_frac_Ngmul b r :
  wf b → negb (is_gmul b) → Frac.mul (frac_of (expo b)) r ≠ Frac.zero →
  exp_frac b r = mk_exp (base b) (Frac.mul (frac_of (expo b)) r).
Proof.
move=> wb Nb nr.
rewrite /exp_frac (dh_map_Ngmul _ wb Nb).
have -> : Vec.scale r {[base b := frac_of (expo b)]} =
          {[base b := Frac.mul (frac_of (expo b)) r]}.
  apply/FMap.fmap_eq => k; rewrite Vec.lookup_scale !FMap.lookup_singleton.
  by case: bool_decide => //; rewrite Frac.mul_zero_l.
exact: dh_of_singleton.
Qed.

Lemma mk_exp_mono_num b r :
  negb (is_dh b) → wf_frac r →
  Frac.mono_num r →
  negb (is_gmul (mk_exp b r)) ∧ base (mk_exp b r) = b ∧
  expo (mk_exp b r) = mod_of_frac r.
Proof.
move=> gb ar [n en]; split; first exact: (mk_exp_Ngmul _ _ _ gb ar en).
case: (decide (r = Frac.one)) => [->|n1].
- have nb := Ndh_Nexp _ gb.
  rewrite /mk_exp bool_decide_eq_true_2 // (base_expN _ nb) (expo_expN _ nb).
  by rewrite mod_of_frac_one.
- by rewrite (base_mk_exp _ _ _ n1 ar en) (expo_mk_exp _ _ _ n1 ar en).
Qed.

End Exponentials.

End PreTerm.
