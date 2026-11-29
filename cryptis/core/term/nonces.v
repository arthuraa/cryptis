From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat fmap mset sms.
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

(* The nonces of a pre-term are those of the leaves of its field ([fall]) or
   group ([gall]) structure; for a normal form, these leaves are the atoms of
   its reading. *)
#[local] Lemma fall_nonces_sub (N : gset nonce) pt :
  nonces_of_pre_term pt ⊆ N →
  PreTerm.fall (λ y, nonces_of_pre_term y ⊆ N) pt.
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2] h.
- by case: o h.
- by case: o h => [kt| | | |] h //=; apply: IH.
- case: o h => [| | | | |] h //=;
    by split; [apply: IH1|apply: IH2]; set_solver.
Qed.

#[local] Lemma fall_nonces (N : gset nonce) pt :
  PreTerm.fall (λ y, nonces_of_pre_term y ⊆ N) pt →
  nonces_of_pre_term pt ⊆ N.
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2].
- by case: o => //= _; set_solver.
- by case: o => //= /IH.
- by case: o => //= [[/IH1 h1 /IH2 h2]|[/IH1 h1 /IH2 h2]]; set_solver.
Qed.

#[local] Lemma gall_nonces_sub (N : gset nonce) pt :
  nonces_of_pre_term pt ⊆ N →
  PreTerm.gall (λ y, nonces_of_pre_term y ⊆ N)
    (λ y, nonces_of_pre_term y ⊆ N) pt.
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2] h.
- by case: o h.
- by case: o h => [kt| | | |] h //=; apply: IH.
- case: o h => [| | | | |] h //=; split.
  + by apply: IH1; set_solver.
  + by apply: IH2; set_solver.
  + by apply: IH1; set_solver.
  + by apply: fall_nonces_sub; set_solver.
Qed.

#[local] Lemma gall_nonces (N : gset nonce) pt :
  PreTerm.gall (λ y, nonces_of_pre_term y ⊆ N)
    (λ y, nonces_of_pre_term y ⊆ N) pt →
  nonces_of_pre_term pt ⊆ N.
Proof.
elim: pt => [o|o t IH|o t1 IH1 t2 IH2].
- by case: o => //= _; set_solver.
- by case: o => //= /IH.
- case: o => //=.
  + by case=> /IH1 h1 /IH2 h2; set_solver.
  + by case=> /IH1 h1 /fall_nonces h2; set_solver.
Qed.

#[local] Lemma nonces_of_pre_term_atoms pt :
  PreTerm.wf pt →
  nonces_of_pre_term pt ≡
  ⋃ map nonces_of_pre_term (Frac.vars (PreTerm.frac_of pt)).
Proof.
move=> wpt; apply/set_equiv_subseteq; split.
- rewrite -{1}(PreTerm.mod_of_frac_frac_of _ wpt).
  apply: fall_nonces; apply: PreTerm.fall_mod_of_frac => x xr; split.
    move=> y yx; apply/elem_of_union_list; exists (nonces_of_pre_term x).
    by split=> //; exact: list_elem_of_fmap_2.
  have := proj1 (Frac.all_vars_iff _ _) (PreTerm.frac_of_atoms _ wpt) x xr.
  by move=> /andb_True [_ /PreTerm.Is_true_negb].
- move=> y /elem_of_union_list [X [/list_elem_of_fmap [x [-> xr]] yx]].
  have := PreTerm.fall_vars _ _
    (@fall_nonces_sub (nonces_of_pre_term pt) pt ltac:(reflexivity)).
  by move=> /Frac.all_vars_iff /(_ x xr); apply.
Qed.

Lemma nonces_of_term_atoms t :
  nonces_of_term t = ⋃ map nonces_of_term (atoms t).
Proof.
apply: leibniz_equiv.
have E : nonces_of_term t ≡
    ⋃ map nonces_of_pre_term (Frac.vars (PreTerm.frac_of (unfold_term t))).
  by rewrite [nonces_of_term]unlock; apply: nonces_of_pre_term_atoms.
rewrite E => x; rewrite !elem_of_union_list.
split.
- case=> X [/list_elem_of_fmap [y [-> /elem_of_pre_frac_vars [z [-> zt]]]] xz].
  exists (nonces_of_term z); split.
    exact: (list_elem_of_fmap_2 nonces_of_term (atoms t) z zt).
  by rewrite [nonces_of_term]unlock.
- case=> X [/list_elem_of_fmap [z [-> /elem_of_atoms zt]] xz].
  exists (nonces_of_pre_term (unfold_term z)); split.
    exact: (list_elem_of_fmap_2 nonces_of_pre_term _ _ zt).
  by move: xz; rewrite [nonces_of_term]unlock.
Qed.

(** ** Diffie-Hellman maps *)

#[local] Definition dh_nonces (m : PreTerm.dhmap) : gset nonce :=
  ⋃ ((λ p, nonces_of_pre_term p.1 ∪
           ⋃ (nonces_of_pre_term <$> Frac.vars p.2))
       <$> FMap.to_list m).

#[local] Lemma elem_of_dh_nonces m x :
  x ∈ dh_nonces m ↔
  ∃ k : PreTerm.pre_term, m !!! k ≠ Frac.zero ∧
       (x ∈ nonces_of_pre_term k ∨
        ∃ y, y ∈ Frac.vars (m !!! k) ∧ x ∈ nonces_of_pre_term y).
Proof.
rewrite /dh_nonces elem_of_union_list; split.
- case=> X [/list_elem_of_fmap [[k r] [-> /FMap.elem_of_to_list [mk nr]]]].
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
    exact/FMap.elem_of_to_list.
  rewrite elem_of_union elem_of_union_list.
  case: h => [|[y [yr xy]]]; first tauto.
  right; exists (nonces_of_pre_term y); split=> //.
  exact: list_elem_of_fmap_2.
Qed.

#[local] Lemma dh_nonces_atom b x :
  x ∈ dh_nonces {[b := Frac.one]} ↔ x ∈ nonces_of_pre_term b.
Proof.
rewrite elem_of_dh_nonces; split.
- case=> k [nk h]; move: nk h; rewrite FMap.lookup_singleton.
  case: bool_decide_reflect => [->|_]; last by move=> /(_ eq_refl).
  by move=> _ [//|[y [/(Frac.vars_one y) []]]].
- move=> h; exists b; rewrite FMap.lookup_singleton bool_decide_eq_true_2 //.
  by split; [exact: Frac.one_neq0|left].
Qed.

#[local] Lemma nonces_of_pre_term_dh pt x :
  PreTerm.wf pt →
  x ∈ nonces_of_pre_term pt ↔ x ∈ dh_nonces (PreTerm.dh_map pt).
Proof.
move=> wpt; case D: (PreTerm.is_dh pt).
  2: by rewrite (PreTerm.dh_map_base _ D) dh_nonces_atom.
split; last first.
  have [K V] := PreTerm.gall_ok _ _ _
    (@gall_nonces_sub (nonces_of_pre_term pt) pt ltac:(reflexivity)).
  move=> /elem_of_dh_nonces [k [nk [xk|[y [yr xy]]]]].
    exact: K k nk x xk.
  exact: (proj1 (Frac.all_vars_iff _ _) (V k) y yr x xy).
move: x; rewrite -{1}(PreTerm.dh_of_dh_map _ wpt).
apply: gall_nonces; apply: PreTerm.gall_dh_of.
- move=> k nk; split.
    by move=> y yk; apply/elem_of_dh_nonces; exists k; split=> //; left.
  have [_ [gk _]] := PreTerm.wf_dh_map _ wpt k nk.
  by apply/PreTerm.Is_true_negb.
- move=> k y yk.
  have nk : PreTerm.dh_map pt !!! k ≠ Frac.zero.
    by move=> e; move: yk; rewrite e => /(Frac.vars_zero y).
  split.
    move=> z zy; apply/elem_of_dh_nonces; exists k; split=> //.
    by right; exists y.
  have [_ [_ ak]] := PreTerm.wf_dh_map _ wpt k nk.
  have := proj1 (Frac.all_vars_iff _ _) ak y yk.
  by move=> /andb_True [_ /PreTerm.Is_true_negb].
Qed.

#[local] Lemma nonces_of_term_dh t x :
  x ∈ nonces_of_term t ↔ x ∈ dh_nonces (dh_map t).
Proof.
rewrite [nonces_of_term]unlock /dh_map.
exact: nonces_of_pre_term_dh (wf_unfold_term t).
Qed.

Lemma elem_of_nonces_of_term_log x t :
  x ∈ nonces_of_term t ↔
  ∃ k, frac_of (log k t) ≠ Frac.zero ∧
       (x ∈ nonces_of_term k ∨
        ∃ y, y ∈ atoms (log k t) ∧ x ∈ nonces_of_term y).
Proof.
have E k : dh_map t !!! unfold_term k = PreTerm.frac_of (unfold_term (log k t)).
  by rewrite dh_map_log unfold_frac_of.
have Z k : frac_of (log k t) ≠ Frac.zero ↔
          dh_map t !!! unfold_term k ≠ Frac.zero.
  rewrite dh_map_log; split=> nz e; apply: nz.
    by apply: (Frac.map_inj _ unfold_term_inj); rewrite e Frac.map_zero.
  by rewrite e Frac.map_zero.
rewrite nonces_of_term_dh elem_of_dh_nonces; split.
- case=> pk [nk h].
  have [wk _] := PreTerm.wf_dh_map _ (wf_unfold_term t) _ nk.
  have ek : unfold_term (fold_term pk) = pk := fold_termK _ wk.
  exists (fold_term pk); split; first by apply/Z; rewrite ek.
  rewrite (nonces_of_term_fold wk).
  case: h => [xk|[py [pyv xpy]]]; first by left.
  have /elem_of_pre_frac_vars [y [Ey yl]] :
      py ∈ Frac.vars (PreTerm.frac_of (unfold_term (log (fold_term pk) t))).
    by rewrite -E ek.
  right; exists y; split=> //.
  by rewrite [nonces_of_term]unlock -Ey.
- case=> k [nk h]; exists (unfold_term k); split; first exact/Z.
  case: h => [xk|[y [/elem_of_atoms yl xy]]].
    by left; move: xk; rewrite [nonces_of_term]unlock.
  right; exists (unfold_term y); split; first by rewrite E.
  by move: xy; rewrite [nonces_of_term]unlock.
Qed.

Lemma elem_of_union_list_nonces x u ts :
  u ∈ ts → x ∈ nonces_of_term u → x ∈ ⋃ map nonces_of_term ts.
Proof.
move=> uts xu; apply/elem_of_union_list; exists (nonces_of_term u).
by split=> //; exact: (list_elem_of_fmap_2 nonces_of_term ts u uts).
Qed.

Lemma nonces_of_term_TGOne : nonces_of_term TGOne = ∅.
Proof.
apply: leibniz_equiv => x; rewrite nonces_of_term_dh elem_of_dh_nonces.
split=> [[k []]|]; last by rewrite elem_of_empty.
by rewrite dh_map_TGOne FMap.lookup_empty.
Qed.

Lemma nonces_of_term_TGMul_subseteq t1 t2 :
  nonces_of_term (TGMul t1 t2) ⊆ nonces_of_term t1 ∪ nonces_of_term t2.
Proof.
move=> x /nonces_of_term_dh /elem_of_dh_nonces [k [+ h]].
rewrite dh_map_TGMul Vec.lookup_add => nk; move: h.
rewrite dh_map_TGMul Vec.lookup_add.
have in_t u : dh_map u !!! k ≠ Frac.zero →
    x ∈ nonces_of_pre_term k ∨
    (∃ y, y ∈ Frac.vars (dh_map u !!! k) ∧ x ∈ nonces_of_pre_term y) →
    x ∈ nonces_of_term u.
  by move=> uk h; apply/nonces_of_term_dh/elem_of_dh_nonces; exists k.
have nz u y : y ∈ Frac.vars (dh_map u !!! k) → dh_map u !!! k ≠ Frac.zero.
  by move=> yu e; move: yu; rewrite e => /(Frac.vars_zero y).
case=> [xk|[y [yv xy]]].
- case: (decide (dh_map t1 !!! k = Frac.zero)) => [z1|n1].
    apply: elem_of_union_r; apply: (in_t t2); last by left.
    by move=> z2; apply: nk; rewrite z1 z2 (left_id Frac.zero Frac.add).
  by apply: elem_of_union_l; apply: (in_t t1) => //; left.
- case: (Frac.vars_add _ _ _ yv) => yu.
    apply: elem_of_union_l; apply: (in_t t1); first exact: nz yu.
    by right; exists y.
  apply: elem_of_union_r; apply: (in_t t2); first exact: nz yu.
  by right; exists y.
Qed.

#[local] Lemma nonces_of_frac_var t y x :
  y ∈ Frac.vars (PreTerm.frac_of (unfold_term t)) →
  x ∈ nonces_of_pre_term y → x ∈ nonces_of_term t.
Proof.
move=> /elem_of_pre_frac_vars [z [-> zt]] xz; rewrite nonces_of_term_atoms.
apply: (elem_of_union_list_nonces (u := z)) => //.
by rewrite [nonces_of_term]unlock.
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
move=> x /nonces_of_term_dh /elem_of_dh_nonces [k [+ h]].
rewrite dh_map_TExp unfold_frac_of => nk; move: h.
rewrite dh_map_TExp unfold_frac_of.
have tk : dh_map t !!! k ≠ Frac.zero.
  by move=> e0; apply: nk; rewrite e0 Frac.mul_zero_l.
case=> [xk|[y [/(Frac.vars_mul _ _ y) [yt|ye] xy]]].
- apply/elem_of_union; left; apply/nonces_of_term_dh/elem_of_dh_nonces.
  by exists k; split=> //; left.
- apply/elem_of_union; left; apply/nonces_of_term_dh/elem_of_dh_nonces.
  by exists k; split=> //; right; exists y.
- by apply/elem_of_union; right; exact: nonces_of_frac_var ye xy.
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
apply: leibniz_equiv.
have sub u : nonces_of_term (TGInv u) ⊆ nonces_of_term u.
  move=> x /nonces_of_term_dh /elem_of_dh_nonces [k []].
  rewrite dh_map_TGInv Vec.lookup_opp => nk h.
  apply/nonces_of_term_dh/elem_of_dh_nonces; exists k; split.
    by move=> e; apply: nk; rewrite e Frac.opp_zero.
  case: h => [|[y [yv xy]]]; first by left.
  right; exists y; split=> //; move: yv.
  by apply: Frac.vars_over; apply: Frac.over_opp; apply: Frac.over_vars_sub.
move=> x; split; first exact: sub.
by rewrite -{1}(TGInvK t); exact: sub.
Qed.

Lemma nonces_of_term_TExp t e :
  negb (is_exp t) → negb (is_gmul t) → frac_of e ≠ Frac.zero →
  nonces_of_term (TExp t e) = nonces_of_term t ∪ nonces_of_term e.
Proof.
move=> Nx Ng ne; apply: leibniz_equiv => x; split.
  exact: nonces_of_term_TExp_subseteq.
have Ht : dh_map t = {[unfold_term t := Frac.one]}.
  rewrite /dh_map PreTerm.dh_map_Ndh //.
  rewrite PreTerm.is_dh_exp_gmul -is_exp_unfold -is_gmul_unfold.
  by move: Nx Ng; case: (is_exp t); case: (is_gmul t).
have re : PreTerm.frac_of (unfold_term e) ≠ Frac.zero.
  rewrite -unfold_frac_of => h; apply: ne.
  by apply: (Frac.map_inj unfold_term unfold_term_inj); rewrite h Frac.map_zero.
have lk : dh_map (TExp t e) !!! unfold_term t = PreTerm.frac_of (unfold_term e).
  rewrite dh_map_TExp unfold_frac_of Ht FMap.lookup_singleton.
  by rewrite bool_decide_eq_true_2 // (left_id Frac.one Frac.mul).
move=> /elem_of_union [xt|xe]; apply/nonces_of_term_dh/elem_of_dh_nonces.
- exists (unfold_term t); rewrite lk; split=> //; left.
  by move: xt; rewrite [nonces_of_term]unlock.
- exists (unfold_term t); rewrite lk; split=> //; right.
  move: xe; rewrite nonces_of_term_atoms => /elem_of_union_list.
  case=> X [/list_elem_of_fmap [z [-> /elem_of_atoms zt]] xz].
  exists (unfold_term z); split=> //.
  by move: xz; rewrite [nonces_of_term]unlock.
Qed.

Definition nonces_of_termE :=
  (nonces_of_term_TInv, nonces_of_term_TOpp, nonces_of_term_TGInv,
   nonces_of_termE').
