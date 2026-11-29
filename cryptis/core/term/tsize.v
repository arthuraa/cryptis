From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat fmap mset sms.
From cryptis.lib Require Import poly poly_gcd frac.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base algebra.

Implicit Types (t k : term) (ts : list term).

(* The [tsize] measure and the well-founded induction principles it supports.
   [tsize] is [PreTerm.tsize] pulled back along [unfold_term]; the [tsize_*_lt]
   lemmas are the termination side conditions feeding [term_lt_rect] /
   [term_lt_ind].  It depends on core/term/algebra.v, which does not depend on
   it — no term-algebra lemma mentions [tsize]. *)

Definition tsize t := PreTerm.tsize (unfold_term t).

Lemma tsize_gt0 t : 0 < tsize t.
Proof. exact: PreTerm.tsize_pos. Qed.

Lemma tsize_eq t :
  tsize t =
  match t with
  | TInt _ => 1
  | TPair t1 t2 => S (tsize t1 + tsize t2)
  | TNonce _ => 1
  | TKey _ t => S (tsize t)
  | TSeal k t => S (tsize k + tsize t)
  | THash t => S (tsize t)
  | TNonFree pt _ _ => PreTerm.tsize pt
  end.
Proof.
by case: t => [n|t1 t2|a|kt t|k t|t|pt wpt npt] //;
  rewrite /tsize PreTerm.tsize_free.
Qed.

Definition tsizeE := tsize_eq.

Lemma tsize_atoms_lt x t : is_mod t → x ∈ atoms t → tsize x < tsize t.
Proof.
rewrite is_mod_unfold => Mt /elem_of_atoms [y [-> yt]].
have [wy _] := PreTerm.atoms_wf _ _ (wf_unfold_term t) yt.
rewrite /tsize fold_termK //; exact: PreTerm.tsize_atoms_lt.
Qed.

Lemma tsize_exp_term t :
  is_exp t → tsize t = S (tsize (base t) + tsize (expo t)).
Proof.
rewrite is_exp_unfold => xt.
by rewrite /tsize unfold_base unfold_expo PreTerm.tsize_exp.
Qed.

Lemma tsize_base_lt t : is_exp t → tsize (base t) < tsize t.
Proof. by move=> xt; rewrite (tsize_exp_term _ xt); lia. Qed.

Lemma tsize_expo_lt t : is_exp t → tsize (expo t) < tsize t.
Proof. by move=> xt; rewrite (tsize_exp_term _ xt); lia. Qed.

Lemma term_lt_rect (T : term -> Type) :
  (forall t, (forall t', (tsize t' < tsize t) -> T t') -> T t) ->
  forall t, T t.
Proof.
move=> H t.
move: {-1}(tsize t) (Nat.le_refl (tsize t)) => n.
elim: n / (lt_wf n) t => n _ IH t t_n.
apply: H => t' t'_t.
apply: (IH (tsize t')); lia.
Qed.

Lemma term_lt_ind (T : term -> Prop) :
  (forall t, (forall t', (tsize t' < tsize t) -> T t') -> T t) ->
  forall t, T t.
Proof. exact: term_lt_rect. Qed.

(** ** Logarithms of DH terms

    The bases, the atoms of the denominators and of the numerator monomials
    of the logarithms of a DH term are smaller than it, and so are the powers
    of a base by a numerator monomial missing one atom ([tsize_public_dh]). *)

#[local] Lemma tsize_dh_entry pt (k : PreTerm.pre_term) :
  PreTerm.wf pt → PreTerm.is_dh pt →
  PreTerm.dh_map pt !!! k ≠ Frac.zero →
  PreTerm.tsize k < PreTerm.tsize pt ∧
  PreTerm.poly_size (Frac.den (PreTerm.dh_map pt !!! k)) < PreTerm.tsize pt ∧
  ∀ ν, ν ∈ Poly.car (Frac.num (PreTerm.dh_map pt !!! k)) →
    PreTerm.mono_size ν < PreTerm.tsize pt ∧
    ((∃ x, ν = {[+ x +]}) ∨
     S (PreTerm.tsize k + PreTerm.mono_size ν) < PreTerm.tsize pt).
Proof.
move=> wpt D nr; case X: (PreTerm.is_exp pt).
- have xe : PreTerm.is_exp pt by rewrite X.
  move: nr; rewrite (PreTerm.dh_map_Ngmul _ wpt (PreTerm.is_exp_Ngmul _ xe)).
  rewrite FMap.lookup_singleton.
  case: bool_decide_reflect => [->|_] nr; last by case: nr.
  rewrite (PreTerm.tsize_exp _ xe).
  case: (PreTerm.is_expP pt) X => [b e ept me|//] _.
  have Eb : PreTerm.base pt = b by rewrite ept PreTerm.base_exp.
  have Ee : PreTerm.expo pt = e.
    by rewrite ept /PreTerm.expo [PreTerm.is_exp _]/= me.
  rewrite Eb Ee; case M: (PreTerm.is_mod e).
  + have [n0 en0] : ∃ n, Frac.num (PreTerm.frac_of e) = Poly.mono n.
      by apply/Poly.is_monoP; rewrite me.
    rewrite (PreTerm.tsize_mod e ltac:(by rewrite M)) en0.
    rewrite PreTerm.poly_size_monoE Poly.car_mono.
    split; first lia; split; first lia.
    move=> ν /SMS.elem_of_singleton ->; split; first lia.
    by right; lia.
  + have ef : PreTerm.frac_of e = Frac.var e.
      by apply: PreTerm.frac_of_Nmod; rewrite M.
    rewrite ef Frac.varE Frac.den_of_poly PreTerm.poly_size_one.
    rewrite Frac.num_of_poly Poly.varE Poly.car_mono.
    split; first lia; split; first lia.
    move=> ν /SMS.elem_of_singleton ->; rewrite PreTerm.mono_size_singleton.
    by split; [lia|left; exists e].
- rewrite (PreTerm.tsize_gmul _ D ltac:(by rewrite X)).
  set r := PreTerm.dh_map pt !!! k in nr *.
  have br : (k, r) ∈ FMap.to_list (PreTerm.dh_map pt).
    by apply/FMap.elem_of_to_list.
  have Ee : PreTerm.entry_size_with PreTerm.tsize k r ≤
            PreTerm.dh_size (PreTerm.dh_map pt).
    exact: (sum_list_with_in (k, r)
      (λ e, PreTerm.entry_size_with PreTerm.tsize e.1 e.2) _ br).
  have F ν : ν ∈ Poly.car (Frac.num r) →
      PreTerm.factor_size k ν (Frac.den r) ≤
      PreTerm.entry_size_with PreTerm.tsize k r.
    rewrite /PreTerm.entry_size_with.
    move=> /SMS.elem_of_pos_neg [] /MSet.elem_of_elements h.
    + set P := sum_list_with _ (elements (SMS.pos _)).
      have : PreTerm.factor_size k ν (Frac.den r) ≤ P :=
        sum_list_with_in _ _ _ h.
      lia.
    + set N := sum_list_with _ (elements (SMS.neg _)).
      have : PreTerm.factor_size k ν (Frac.den r) ≤ N :=
        sum_list_with_in _ _ _ h.
      lia.
  have [ν0 ν0r] := Frac.num_car_exists _ nr.
  have := F _ ν0r; rewrite /PreTerm.factor_size_with => F0.
  split; first lia; split; first lia.
  move=> ν νr; have := F _ νr; rewrite /PreTerm.factor_size_with => Fν.
  by split; [lia|right; lia].
Qed.

#[local] Lemma wf_frac_mono_map (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  PreTerm.wf_frac (Frac.of_poly (Poly.mono (MSet.map unfold_term ν))).
Proof.
move=> νA m x; rewrite Frac.num_of_poly Frac.den_of_poly Poly.oneE.
rewrite !Poly.car_mono.
case=> /SMS.elem_of_singleton -> xm; last first.
  by case: (MSet.not_elem_of_empty _ xm).
move: xm => /MSet.elem_of_map [y [-> yν]].
rewrite /PreTerm.wf_atom; apply/andb_True; split; first exact: wf_unfold_term.
by rewrite -is_mod_unfold; exact: νA.
Qed.

#[local] Lemma unfold_TExp_mono k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  unfold_term (TExp k (TMul (SMS.make ν ∅))) =
  PreTerm.mk_exp (unfold_term k)
    (Frac.of_poly (Poly.mono (MSet.map unfold_term ν))).
Proof.
move=> kD νA; have [N [B X]] := @TExp_mono_spec k ν kD νA.
set u := TExp k (TMul (SMS.make ν ∅)) in N B X *.
rewrite -(PreTerm.dh_of_dh_map _ (wf_unfold_term u)).
rewrite -/(dh_map u) (dh_map_Ngmul N) B X Frac.map_of_poly.
rewrite Poly.map_mono; apply: PreTerm.dh_of_singleton.
by apply: Frac.mono_num_neq0; exists (MSet.map unfold_term ν);
  rewrite Frac.num_of_poly.
Qed.

#[local] Lemma tsize_TExp_mono k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  tsize (TExp k (TMul (SMS.make ν ∅))) ≤
  S (tsize k + S (PreTerm.mono_size (MSet.map unfold_term ν))).
Proof.
move=> kD νA; rewrite /tsize (@unfold_TExp_mono k ν kD νA).
have A := @wf_frac_mono_map ν νA.
apply: Nat.le_trans (PreTerm.tsize_mk_exp_le _ _ _ A (Frac.num_of_poly _)) _.
have := PreTerm.tsize_mod_of_frac_le _ A.
rewrite Frac.num_of_poly Frac.den_of_poly PreTerm.poly_size_monoE.
rewrite PreTerm.poly_size_one; lia.
Qed.

Lemma tsize_public_dh t k :
  is_dh t → frac_of (log k t) ≠ Frac.zero →
  tsize k < tsize t ∧
  (∀ y, y ∈ Poly.vars (Frac.den (frac_of (log k t))) → tsize y < tsize t) ∧
  ∀ ν, ν ∈ Poly.car (Frac.num (frac_of (log k t))) →
    (∀ x, x ∈ ν → tsize x < tsize t) ∧
    (∀ x, x ∈ ν →
       tsize (TExp k (TMul (SMS.make (ν ∖ {[+ x +]}) ∅))) < tsize t).
Proof.
move=> D nz.
have kD := log_neq0_Ndh nz.
have wt := wf_unfold_term t.
have D' : PreTerm.is_dh (unfold_term t).
  move: D; rewrite /is_dh is_exp_unfold is_gmul_unfold.
  by rewrite PreTerm.is_dh_exp_gmul.
have E := dh_map_log k t.
set r := frac_of (log k t) in nz E *.
have nr : PreTerm.dh_map (unfold_term t) !!! unfold_term k ≠ Frac.zero.
  rewrite -/(dh_map t) E -(Frac.map_zero unfold_term).
  by move=> /(Frac.map_inj _ unfold_term_inj).
have [Lk [Ld Ln]] := tsize_dh_entry _ _ wt D' nr.
rewrite -/(dh_map t) E in Ld Ln.
have minj X Y : MSet.map unfold_term X = MSet.map unfold_term Y → X = Y.
  exact: (MSet.map_inj unfold_term X Y unfold_term_inj).
have nE := Frac.num_map unfold_term fold_term unfold_termK (λ a b h, h) r.
have dE := Frac.den_map unfold_term fold_term unfold_termK (λ a b h, h) r.
have ml ν x : x ∈ ν →
    PreTerm.tsize (unfold_term x) ≤ PreTerm.mono_size (MSet.map unfold_term ν).
  move=> xν; have : unfold_term x ∈ MSet.map unfold_term ν.
    by apply/MSet.elem_of_map; exists x.
  move=> /MSet.elem_of_elements h.
  exact: (sum_list_with_in _ PreTerm.tsize _ h).
have νA ν x : ν ∈ Poly.car (Frac.num r) → x ∈ ν → negb (is_mod x).
  by move=> νr; apply: (all_vars_frac_of (log k t) ν x); left.
split; first exact: Lk.
split.
  move=> y /Poly.elem_of_vars [m [mr ym]].
  have mr' : MSet.map unfold_term m ∈
      Poly.car (Frac.den (Frac.map unfold_term r)).
    rewrite dE Poly.car_map !SMS.elem_of_count (SMS.count_map_inj _ _ _ minj).
    by rewrite -SMS.elem_of_count.
  have := PreTerm.poly_size_ge _ _ mr'; have := ml m y ym.
  rewrite /tsize; lia.
move=> ν νr.
have νr' : MSet.map unfold_term ν ∈
    Poly.car (Frac.num (Frac.map unfold_term r)).
  rewrite nE Poly.car_map !SMS.elem_of_count (SMS.count_map_inj _ _ _ minj).
  by rewrite -SMS.elem_of_count.
have [Lν Sν] := Ln _ νr'.
split; first by move=> x xν; have := ml ν x xν; rewrite /tsize; lia.
move=> x xν.
have Eν : ν = {[+ x +]} ⊎ ν ∖ {[+ x +]}.
  move: xν => /MSet.elem_of_count xν; apply: MSet.count_inj => z.
  rewrite MSet.count_disj_union MSet.count_difference !MSet.count_singleton.
  by case: bool_decide_reflect => [->|_]; lia.
case: (decide (ν ∖ {[+ x +]} = ∅)) => [->|ne].
  by rewrite TExp_mono_empty /tsize.
have hμ y : y ∈ ν ∖ {[+ x +]} → negb (is_mod y).
  move=> yμ; apply: (νA ν y νr); rewrite Eν.
  by apply/MSet.elem_of_disj_union; right.
have Ms : PreTerm.mono_size (MSet.map unfold_term ν) =
          PreTerm.tsize (unfold_term x) +
          PreTerm.mono_size (MSet.map unfold_term (ν ∖ {[+ x +]})).
  rewrite {1}Eν MSet.map_disj_union MSet.map_singleton.
  by rewrite PreTerm.mono_size_disj_union PreTerm.mono_size_singleton.
have := @tsize_TExp_mono k _ kD hμ; have := PreTerm.tsize_pos (unfold_term x).
case: Sν => [[y Ey]|lt]; last by rewrite /tsize; lia.
exfalso; apply: ne.
have Ex : ν = {[+ x +]}.
  apply: minj; rewrite Ey MSet.map_singleton.
  have : unfold_term x ∈ MSet.map unfold_term ν.
    by apply/MSet.elem_of_map; exists x.
  by rewrite Ey => /MSet.elem_of_singleton ->.
rewrite Ex; apply: MSet.count_inj => z.
by rewrite MSet.count_difference MSet.count_empty; lia.
Qed.

(** The bases and the atoms of the logarithms of a DH term are smaller than
    it; any other term is its only base, with logarithm [1]. *)
Lemma tsize_log_lt k t :
  is_dh t → frac_of (log k t) ≠ Frac.zero →
  tsize k < tsize t ∧ ∀ x, x ∈ atoms (log k t) → tsize x < tsize t.
Proof.
move=> D nz; have [Lk [Ld Ln]] := tsize_public_dh t k D nz.
split=> // x /elem_of_atoms_frac; rewrite /Frac.vars elem_of_app.
case=> [/Poly.elem_of_vars [m [mr xm]]|xd]; last exact: Ld x xd.
by have [Lx _] := Ln m mr; exact: Lx x xm.
Qed.

Lemma tsize_log_le k t :
  frac_of (log k t) ≠ Frac.zero →
  tsize k ≤ tsize t ∧ ∀ x, x ∈ atoms (log k t) → tsize x ≤ tsize t.
Proof.
move=> nz; case D: (is_dh t).
  have [Lk La] := tsize_log_lt k t ltac:(by rewrite D) nz.
  by split; [lia|move=> x /La; lia].
have [tX tG] : negb (is_exp t) ∧ negb (is_gmul t).
  by move: D; rewrite /is_dh; case: (is_exp t); case: (is_gmul t).
move: nz; rewrite frac_of_log_atom //.
case: bool_decide_reflect => [<- _|_]; last by move=> /(_ eq_refl).
split; first lia.
move=> x /elem_of_atoms_frac; rewrite frac_of_log_atom //.
by rewrite bool_decide_eq_true_2 // => /(Frac.vars_one x).
Qed.
