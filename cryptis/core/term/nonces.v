From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat ffun mset sms.
From cryptis.lib Require Import poly poly_gcd frac vec.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base algebra tsize repr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Implicit Types (t k : term) (ts : list term).

(* nonces_of_term and its theory.  The nonces of a term are those of its
   atoms ([nonces_of_term_atoms]), and those of its bases and of the atoms of
   their logarithms ([elem_of_nonces_of_term_log]). *)

lock Definition nonces_of_term (t : term) :=
  nonces_of_pre_term (unfold_term t).

Lemma nonces_of_termE' t :
  nonces_of_term t =
  match t with
  | TInt _ => ∅
  | TPair t1 t2 => nonces_of_term t1 ∪ nonces_of_term t2
  | TNonce l => {[l]}
  | TKey _ t => nonces_of_term t
  | TSeal t1 t2 => nonces_of_term t1 ∪ nonces_of_term t2
  | THash t => nonces_of_term t
  | TNonFree pt _ _ => nonces_of_pre_term pt
  end.
Proof.
by rewrite [nonces_of_term]unlock; case: t => //=.
Qed.

#[local] Lemma nonces_of_term_fold pt :
  PreTerm.wf pt -> nonces_of_term (fold_term pt) = nonces_of_pre_term pt.
Proof. move => wf. by rewrite [nonces_of_term]unlock (@fold_termK pt wf). Qed.

(** ** Atoms *)

(* The nonces of a pre-term contain those of the leaves of its readings
   ([nonces_to_frac], [nonces_to_vec]), and an encoded value has no other
   nonces than its leaves ([nonces_of_frac_sub], [nonces_of_vec_sub]). *)
#[local] Lemma nonces_to_frac pt :
  Frac.all_vars (λ y, nonces_of_pre_term y ⊆ nonces_of_pre_term pt)
    (PreTerm.to_frac pt).
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2].
- case: o => [n|a| | |] /=; try (apply: Frac.all_vars_var; set_solver).
  + exact: Frac.all_vars_zero.
  + exact: Frac.all_vars_one.
- case: o => [kt| | | |] /=; try (apply: Frac.all_vars_var; set_solver).
  + exact: Frac.all_vars_opp.
  + exact: Frac.all_vars_inv.
- case: o => [| | | | |] /=; try (apply: Frac.all_vars_var; set_solver).
  + by apply: Frac.all_vars_add;
      [apply: Frac.all_vars_impl IH1|apply: Frac.all_vars_impl IH2] => y;
      set_solver.
  + by apply: Frac.all_vars_mul;
      [apply: Frac.all_vars_impl IH1|apply: Frac.all_vars_impl IH2] => y;
      set_solver.
Qed.

#[local] Lemma nonces_to_vec pt :
  (∀ k : PreTerm.pre_term, PreTerm.to_vec pt !!! k ≠ Frac.zero →
     nonces_of_pre_term k ⊆ nonces_of_pre_term pt) ∧
  (∀ k : PreTerm.pre_term,
     Frac.all_vars (λ y, nonces_of_pre_term y ⊆ nonces_of_pre_term pt)
       (PreTerm.to_vec pt !!! k)).
Proof.
have leaf u : PreTerm.is_dh u = false →
    (∀ k : PreTerm.pre_term, PreTerm.to_vec u !!! k ≠ Frac.zero →
       nonces_of_pre_term k ⊆ nonces_of_pre_term u) ∧
    (∀ k : PreTerm.pre_term,
       Frac.all_vars (λ y, nonces_of_pre_term y ⊆ nonces_of_pre_term u)
         (PreTerm.to_vec u !!! k)).
  move=> gu; rewrite PreTerm.to_vec_base //.
  split=> k; rewrite FFun.lookup_singleton.
    by case: bool_decide_reflect => [->|].
  by case: bool_decide; [exact: Frac.all_vars_one|exact: Frac.all_vars_zero].
elim: pt => [o|o t IH|o t1 IH1 t2 IH2].
- case: o => [n|a| | |]; try exact: leaf.
  split=> k; rewrite PreTerm.to_vec_O0GOne FFun.lookup_empty //.
  exact: Frac.all_vars_zero.
- case: o => [kt| | | |]; try exact: leaf.
  have [k1 v1] := IH.
  split=> k; rewrite PreTerm.to_vec_O1GInv Vec.lookup_opp /=.
    by move=> nk; apply: k1 => e; apply: nk; rewrite e Frac.opp_zero.
  exact: Frac.all_vars_opp.
- case: o => [| | | | |]; try exact: leaf.
  + have [k1 v1] := IH1; have [k2 v2] := IH2.
    split=> k; rewrite PreTerm.to_vec_O2GMul /=.
      by case/PreTerm.lookup_add_neq0 => [/k1|/k2]; set_solver.
    rewrite Vec.lookup_add; apply: Frac.all_vars_add;
      [apply: Frac.all_vars_impl (v1 k)|apply: Frac.all_vars_impl (v2 k)] => y;
      set_solver.
  + have [k1 v1] := IH1; have fe := @nonces_to_frac t2.
    split=> k; rewrite PreTerm.to_vec_O2Exp Vec.lookup_scale /=.
      move=> nk; enough (nonces_of_pre_term k ⊆ nonces_of_pre_term t1).
        set_solver.
      by apply: k1 => z; apply: nk; rewrite z Frac.mul_zero_l.
    apply: Frac.all_vars_mul;
      [apply: Frac.all_vars_impl (v1 k)|apply: Frac.all_vars_impl fe] => y;
      set_solver.
Qed.

#[local] Lemma nonces_of_frac_sub (N : gset nonce) r :
  (∀ x, x ∈ Frac.vars r → nonces_of_pre_term x ⊆ N) →
  nonces_of_pre_term (PreTerm.of_frac r) ⊆ N.
Proof.
move=> h; apply: (Frac.eval_ind (λ s, nonces_of_pre_term s ⊆ N)) => /=.
- exact: empty_subseteq.
- exact: empty_subseteq.
- exact: h.
- by move=> a b ha hb; apply: union_least.
- done.
- by move=> a b ha hb; apply: union_least.
- done.
Qed.

#[local] Lemma nonces_of_vec_sub (N : gset nonce) (m : PreTerm.dhmap) :
  (∀ k : PreTerm.pre_term, m !!! k ≠ Frac.zero → nonces_of_pre_term k ⊆ N) →
  (∀ (k : PreTerm.pre_term) x, x ∈ Frac.vars (m !!! k) →
     nonces_of_pre_term x ⊆ N) →
  nonces_of_pre_term (PreTerm.of_vec m) ⊆ N.
Proof.
move=> hk hv; apply: (Vec.eval_ind (λ s, nonces_of_pre_term s ⊆ N)) => /=.
- exact: empty_subseteq.
- by move=> k r /FFun.elem_of_to_list [kr nr]; apply: hk; rewrite kr.
- move=> k r /FFun.elem_of_to_list [kr nr]; apply: union_least.
    by apply: hk; rewrite kr.
  by apply: nonces_of_frac_sub => x; rewrite -kr; apply: hv.
- by move=> a b ha hb; apply: union_least.
Qed.

#[local] Lemma nonces_of_pre_term_atoms pt :
  PreTerm.wf pt →
  nonces_of_pre_term pt ≡
  ⋃ map nonces_of_pre_term (Frac.vars (PreTerm.to_frac pt)).
Proof.
move=> wpt; apply/set_equiv_subseteq; split.
- rewrite -{1}(PreTerm.of_frac_to_frac _ wpt).
  apply: nonces_of_frac_sub => x xr y yx.
  apply/elem_of_union_list; exists (nonces_of_pre_term x).
  by split=> //; exact: list_elem_of_fmap_2.
- move=> y /elem_of_union_list [X [/list_elem_of_fmap [x [-> xr]] yx]].
  by have /Frac.all_vars_iff /(_ x xr) := @nonces_to_frac pt; apply.
Qed.

#[local] Lemma elem_of_vars_unfold y u :
  y ∈ Frac.vars (PreTerm.to_frac (unfold_term u)) ↔
  ∃ z, y = unfold_term z ∧ z ∈ atoms u.
Proof.
rewrite -unfold_to_frac.
exact: (Frac.elem_of_vars_map _ fold_term _ _ unfold_termK).
Qed.

Lemma nonces_of_term_atoms t :
  nonces_of_term t = ⋃ map nonces_of_term (atoms t).
Proof.
apply: leibniz_equiv.
have E : nonces_of_term t ≡
    ⋃ map nonces_of_pre_term (Frac.vars (PreTerm.to_frac (unfold_term t))).
  by rewrite [nonces_of_term]unlock; apply: nonces_of_pre_term_atoms.
rewrite E => x; rewrite !elem_of_union_list.
split.
- case=> X [/list_elem_of_fmap [y [-> /elem_of_vars_unfold [z [-> zt]]]] xz].
  exists (nonces_of_term z); split.
    exact: (list_elem_of_fmap_2 nonces_of_term (atoms t) z zt).
  by rewrite [nonces_of_term]unlock.
- case=> X [/list_elem_of_fmap [z [-> zt]] xz].
  exists (nonces_of_pre_term (unfold_term z)); split.
    apply: (list_elem_of_fmap_2 nonces_of_pre_term).
    by apply/elem_of_vars_unfold; exists z.
  by move: xz; rewrite [nonces_of_term]unlock.
Qed.

(** ** Diffie-Hellman maps *)

#[local] Definition dh_nonces (m : PreTerm.dhmap) : gset nonce :=
  ⋃ ((λ p, nonces_of_pre_term p.1 ∪
           ⋃ (nonces_of_pre_term <$> Frac.vars p.2))
       <$> FFun.to_list m).

#[local] Lemma elem_of_dh_nonces m x :
  x ∈ dh_nonces m ↔
  ∃ k : PreTerm.pre_term, m !!! k ≠ Frac.zero ∧
       (x ∈ nonces_of_pre_term k ∨
        ∃ y, y ∈ Frac.vars (m !!! k) ∧ x ∈ nonces_of_pre_term y).
Proof.
rewrite /dh_nonces elem_of_union_list; split.
- case=> X [/list_elem_of_fmap [[k r] [-> /FFun.elem_of_to_list [mk nr]]]].
  rewrite /= elem_of_union elem_of_union_list => h.
  exists k; rewrite mk.
  split=> //.
  case: h => [|[Y [/list_elem_of_fmap [y [-> yr]] xy]]].
    tauto.
  by right; exists y.
- case=> k [nk h].
  exists (nonces_of_pre_term k ∪
          ⋃ (nonces_of_pre_term <$> Frac.vars (m !!! k))).
  split.
    apply: (list_elem_of_fmap_2
      (λ p : PreTerm.pre_term * Frac.frac PreTerm.pre_term,
       nonces_of_pre_term p.1 ∪
       ⋃ (nonces_of_pre_term <$> Frac.vars p.2))
      _ (k, m !!! k)).
    exact/FFun.elem_of_to_list.
  rewrite elem_of_union elem_of_union_list.
  case: h => [|[y [yr xy]]]; first tauto.
  right; exists (nonces_of_pre_term y); split=> //.
  exact: list_elem_of_fmap_2.
Qed.

#[local] Lemma dh_nonces_atom b x :
  x ∈ dh_nonces {[b := Frac.one]} ↔ x ∈ nonces_of_pre_term b.
Proof.
rewrite elem_of_dh_nonces; split.
- case=> k [nk h]; move: nk h; rewrite FFun.lookup_singleton.
  case: bool_decide_reflect => [->|_]; last by move=> /(_ eq_refl).
  by move=> _ [//|[y [/(Frac.vars_one y) []]]].
- move=> h; exists b; rewrite FFun.lookup_singleton bool_decide_eq_true_2 //.
  by split; [exact: Frac.one_neq0|left].
Qed.

#[local] Lemma nonces_of_pre_term_dh pt x :
  PreTerm.wf pt →
  x ∈ nonces_of_pre_term pt ↔ x ∈ dh_nonces (PreTerm.to_vec pt).
Proof.
move=> wpt; case D: (PreTerm.is_dh pt).
  2: by rewrite (PreTerm.to_vec_base _ D) dh_nonces_atom.
split; last first.
  have [K V] := nonces_to_vec pt.
  move=> /elem_of_dh_nonces [k [nk [xk|[y [yr xy]]]]].
    exact: K k nk x xk.
  exact: (proj1 (Frac.all_vars_iff _ _) (V k) y yr x xy).
move: x; rewrite -{1}(PreTerm.of_vec_to_vec _ wpt).
apply: nonces_of_vec_sub.
- move=> k nk y yk; apply/elem_of_dh_nonces; exists k; split=> //.
  by left.
- move=> k y yk z zy.
  have nk : PreTerm.to_vec pt !!! k ≠ Frac.zero.
    by move=> e; move: yk; rewrite e => /(Frac.vars_zero y).
  apply/elem_of_dh_nonces; exists k; split=> //.
  by right; exists y.
Qed.

#[local] Lemma nonces_of_term_dh t x :
  x ∈ nonces_of_term t ↔ x ∈ dh_nonces (PreTerm.to_vec (unfold_term t)).
Proof.
rewrite [nonces_of_term]unlock.
exact: nonces_of_pre_term_dh (wf_unfold_term t).
Qed.

Lemma elem_of_nonces_of_term_log x t :
  x ∈ nonces_of_term t ↔
  ∃ k, to_frac (log k t) ≠ Frac.zero ∧
       (x ∈ nonces_of_term k ∨
        ∃ y, y ∈ atoms (log k t) ∧ x ∈ nonces_of_term y).
Proof.
have E k : PreTerm.to_vec (unfold_term t) !!! unfold_term k =
            PreTerm.to_frac (unfold_term (log k t)).
  by rewrite unfold_log PreTerm.to_frac_log.
have Z k : to_frac (log k t) ≠ Frac.zero ↔
           PreTerm.to_vec (unfold_term t) !!! unfold_term k ≠ Frac.zero.
  rewrite E -unfold_to_frac; split=> nz e; apply: nz.
    by apply: (Frac.map_inj _ unfold_term_inj); rewrite e Frac.map_zero.
  by rewrite e Frac.map_zero.
rewrite nonces_of_term_dh elem_of_dh_nonces; split.
- case=> pk [nk h].
  have [wk _] := PreTerm.wf_to_vec _ (wf_unfold_term t) _ nk.
  have ek : unfold_term (fold_term pk) = pk := fold_termK _ wk.
  exists (fold_term pk); split; first by apply/Z; rewrite ek.
  rewrite (nonces_of_term_fold wk).
  case: h => [xk|[py [pyv xpy]]]; first by left.
  have /elem_of_vars_unfold [y [Ey yl]] :
      py ∈ Frac.vars (PreTerm.to_frac (unfold_term (log (fold_term pk) t))).
    by rewrite -E ek.
  right; exists y; split=> //.
  by rewrite [nonces_of_term]unlock -Ey.
- case=> k [nk h]; exists (unfold_term k); split; first exact/Z.
  case: h => [xk|[y [yl xy]]].
    by left; move: xk; rewrite [nonces_of_term]unlock.
  right; exists (unfold_term y); split.
    by rewrite E; apply/elem_of_vars_unfold; exists y.
  by move: xy; rewrite [nonces_of_term]unlock.
Qed.

Lemma elem_of_union_list_nonces x u ts :
  u ∈ ts → x ∈ nonces_of_term u → x ∈ ⋃ map nonces_of_term ts.
Proof.
move=> uts xu; apply/elem_of_union_list; exists (nonces_of_term u).
by split=> //; exact: (list_elem_of_fmap_2 nonces_of_term ts u uts).
Qed.

#[local] Lemma atoms_nonzero y u : y ∈ atoms u → to_frac u ≠ Frac.zero.
Proof.
rewrite elem_of_atoms_frac => yu e; move: yu; rewrite e.
exact: Frac.vars_zero.
Qed.

Lemma nonces_of_term_TGOne : nonces_of_term TGOne = ∅.
Proof.
apply: leibniz_equiv => x; rewrite elem_of_nonces_of_term_log elem_of_empty.
by split=> // -[k []]; rewrite to_frac_log_TGOne.
Qed.
Lemma nonces_of_term_TGMul_subseteq t1 t2 :
  nonces_of_term (TGMul t1 t2) ⊆ nonces_of_term t1 ∪ nonces_of_term t2.
Proof.
move=> x /elem_of_nonces_of_term_log [k []].
rewrite to_frac_log_TGMul log_TGMul => nk.
have in_t u : to_frac (log k u) ≠ Frac.zero →
    x ∈ nonces_of_term k ∨
    (∃ y, y ∈ atoms (log k u) ∧ x ∈ nonces_of_term y) →
    x ∈ nonces_of_term u.
  by move=> uk h; apply/elem_of_nonces_of_term_log; exists k.
case=> [xk|[y [/atoms_TSum [yu|yu] xy]]].
- case: (decide (to_frac (log k t1) = Frac.zero)) => [z1|n1].
    apply: elem_of_union_r; apply: (in_t t2); last by left.
    by move=> z2; apply: nk; rewrite z1 z2 (left_id Frac.zero Frac.add).
  by apply: elem_of_union_l; apply: (in_t t1) => //; left.
- apply: elem_of_union_l; apply: (in_t t1); first exact: atoms_nonzero yu.
  by right; exists y.
- apply: elem_of_union_r; apply: (in_t t2); first exact: atoms_nonzero yu.
  by right; exists y.
Qed.
Lemma nonces_of_term_TMul_subseteq t1 t2 :
  nonces_of_term (TMul t1 t2) ⊆ nonces_of_term t1 ∪ nonces_of_term t2.
Proof.
move=> x; rewrite nonces_of_term_atoms => /elem_of_union_list.
case=> X [/list_elem_of_fmap [z [-> /atoms_TMul zt]] xz].
apply/elem_of_union; case: zt => zt; [left|right];
  rewrite nonces_of_term_atoms; exact: elem_of_union_list_nonces zt xz.
Qed.

Lemma nonces_of_term_TSum_subseteq t1 t2 :
  nonces_of_term (TSum t1 t2) ⊆ nonces_of_term t1 ∪ nonces_of_term t2.
Proof.
move=> x; rewrite nonces_of_term_atoms => /elem_of_union_list.
case=> X [/list_elem_of_fmap [z [-> /atoms_TSum zt]] xz].
apply/elem_of_union; case: zt => zt; [left|right];
  rewrite nonces_of_term_atoms; exact: elem_of_union_list_nonces zt xz.
Qed.

Lemma nonces_of_term_TExp_subseteq t e :
  nonces_of_term (TExp t e) ⊆ nonces_of_term t ∪ nonces_of_term e.
Proof.
move=> x /elem_of_nonces_of_term_log [k []].
rewrite to_frac_log_TExp log_TExp => nk.
have tk : to_frac (log k t) ≠ Frac.zero.
  by move=> e0; apply: nk; rewrite e0 Frac.mul_zero_l.
case=> [xk|[y [/atoms_TMul [yt|ye] xy]]].
- apply: elem_of_union_l; apply/elem_of_nonces_of_term_log.
  by exists k; split=> //; left.
- apply: elem_of_union_l; apply/elem_of_nonces_of_term_log.
  by exists k; split=> //; right; exists y.
- apply: elem_of_union_r; rewrite nonces_of_term_atoms.
  exact: elem_of_union_list_nonces ye xy.
Qed.
Lemma nonces_of_term_TInv t : nonces_of_term (TInv t) = nonces_of_term t.
Proof.
apply: leibniz_equiv => x; rewrite !nonces_of_term_atoms !elem_of_union_list.
by split=> -[X [/list_elem_of_fmap [y [-> yt]] xy]]; exists (nonces_of_term y);
  split=> //; apply: list_elem_of_fmap_2; move: yt; rewrite atoms_TInv.
Qed.

Lemma nonces_of_term_TOpp t : nonces_of_term (TOpp t) = nonces_of_term t.
Proof.
apply: leibniz_equiv => x; rewrite !nonces_of_term_atoms !elem_of_union_list.
by split=> -[X [/list_elem_of_fmap [y [-> yt]] xy]]; exists (nonces_of_term y);
  split=> //; apply: list_elem_of_fmap_2; move: yt; rewrite atoms_TOpp.
Qed.

Lemma nonces_of_term_TGInv t : nonces_of_term (TGInv t) = nonces_of_term t.
Proof.
apply: leibniz_equiv => x; rewrite !elem_of_nonces_of_term_log.
have Z k :
    to_frac (log k (TGInv t)) ≠ Frac.zero ↔ to_frac (log k t) ≠ Frac.zero.
  rewrite to_frac_log_TGInv; split=> nz e; apply: nz.
    by rewrite e Frac.opp_zero.
  by rewrite -(Frac.opp_opp (to_frac (log k t))) e Frac.opp_zero.
have A k y : y ∈ atoms (log k (TGInv t)) ↔ y ∈ atoms (log k t).
  by rewrite log_TGInv atoms_TOpp.
split=> -[k [nk h]]; exists k; split; try by apply/Z.
- case: h => [xk|[y [ya xy]]]; [by left|right; exists y; split=> //].
  by rewrite -A.
- case: h => [xk|[y [ya xy]]]; [by left|right; exists y; split=> //].
  by rewrite A.
Qed.
Lemma nonces_of_term_TExp t e :
  negb (is_dh t) → to_frac e ≠ Frac.zero →
  nonces_of_term (TExp t e) = nonces_of_term t ∪ nonces_of_term e.
Proof.
move=> tD ne; apply: leibniz_equiv => x; split.
  exact: nonces_of_term_TExp_subseteq.
have lk : log t (TExp t e) = e.
  by rewrite log_TExp_atom // bool_decide_eq_true_2.
move=> /elem_of_union [xt|xe]; apply/elem_of_nonces_of_term_log.
- by exists t; rewrite lk; split=> //; left.
- exists t; rewrite lk; split=> //; right.
  move: xe; rewrite nonces_of_term_atoms => /elem_of_union_list.
  by case=> X [/list_elem_of_fmap [z [-> zt]] xz]; exists z.
Qed.
Definition nonces_of_termE :=
  (nonces_of_term_TInv, nonces_of_term_TOpp, nonces_of_term_TGInv,
   nonces_of_termE').
