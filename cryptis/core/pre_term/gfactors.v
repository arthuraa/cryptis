(** Exponentials of pre-terms

    The base and the exponent of a power ([base_mk_exp], [expo_mk_exp]), the
    logarithms of powers ([dh_map_exp]), and the logarithms of non-products
    ([dh_map_Ngmul]). *)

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

Variant is_exp_spec pt : bool → Prop :=
| IsExp b e of pt = PT2 O2Exp b e & Poly.is_mono (Frac.num (frac_of e)) = true :
  is_exp_spec pt true
| NotExp of base pt = pt & expo pt = one : is_exp_spec pt false.

Lemma is_expP pt : is_exp_spec pt (is_exp pt).
Proof.
case E: (is_exp pt); last by constructor; rewrite /base /expo E.
by case: pt E => [[]|[] ?|[] b e] // E; econstructor.
Qed.

Lemma base_exp b e :
  Poly.is_mono (Frac.num (frac_of e)) = true → base (PT2 O2Exp b e) = b.
Proof. by move=> me; rewrite /base [is_exp _]/= me. Qed.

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

Add Ring poly_ring_L : (Poly.poly_ring_theory (T := pre_term)).

(** ** Non-products

    The DH map of a non-product is concentrated at its base. *)

Lemma dh_map_Ngmul pt :
  wf pt → negb (is_gmul pt) → dh_map pt = {[base pt := frac_of (expo pt)]}.
Proof.
move=> wpt; rewrite /is_gmul /base /expo.
case: (is_expP pt) => [b e ept _|_ _] Ng.
  by have [em _] := wf_exp_parts _ _ _ wpt ept; rewrite em ept.
rewrite frac_of_one dh_map_Ndh //.
by move: Ng; case: (is_dh pt).
Qed.

End Exponentials.

End PreTerm.
