(** Sizes of pre-terms

    [tsize] is the measure of the well-founded inductions on terms: every
    subterm and every atom of a pre-term is smaller than it. *)

From mathcomp Require Import ssreflect.
From stdpp Require Import list_numbers.
From cryptis.lib Require Import list_sort ffun mset sms poly poly_gcd frac vec.
From cryptis.core.pre_term Require Import base with_stdpp normalize.

Module PreTerm.
Import base.PreTerm normalize.PreTerm.

Local Abbreviation poly := (Poly.poly pre_term).
Local Abbreviation frac := (Frac.frac pre_term).

(* A polynomial is as large as its monomials plus one per [+] between them.
   Field and Diffie-Hellman terms are measured through their readings rather
   than their trees, because the tree of [2 * x] is no larger than that of [2];
   the leaves of a reading are lower than the pre-term, so [tsize] recurses on
   [height]. *)
Section Sizes.

Variable size : pre_term → nat.

Definition mono_size_with (n : MSet.mset pre_term) :=
  sum_list_with size (elements n).

Definition poly_size_with (p : poly) :=
  sum_list_with mono_size_with (elements (SMS.pos (Poly.car p))) +
  sum_list_with mono_size_with (elements (SMS.neg (Poly.car p))) +
  (length (elements (SMS.pos (Poly.car p))) +
   length (elements (SMS.neg (Poly.car p))) - 1).

Definition factor_size_with b (n : MSet.mset pre_term) (q : poly) :=
  S (size b + S (mono_size_with n + poly_size_with q)).

Definition entry_size_with b (r : frac) :=
  sum_list_with (λ n, factor_size_with b n (Frac.den r))
    (elements (SMS.pos (Poly.car (Frac.num r)))) +
  sum_list_with (λ n, factor_size_with b n (Frac.den r))
    (elements (SMS.neg (Poly.car (Frac.num r)))).

Definition dh_size_with (m : dhmap) :=
  sum_list_with (λ e, entry_size_with e.1 e.2) (FFun.to_list m).

Definition tsize_body (pt : pre_term) : nat :=
  if is_mod pt then
    S (poly_size_with (Frac.num (to_frac pt)) +
       poly_size_with (Frac.den (to_frac pt)))
  else if is_dh pt then S (dh_size_with (to_vec pt))
  else
    match pt with
    | PT0 _ => 1
    | PT1 _ t => S (size t)
    | PT2 _ t1 t2 => S (size t1 + size t2)
    end.

End Sizes.

Fixpoint tsize_rec (n : nat) (pt : pre_term) : nat :=
  if n is S n then tsize_body (tsize_rec n) pt else 0.

Definition tsize (pt : pre_term) : nat := tsize_rec (height pt) pt.

Abbreviation mono_size := (mono_size_with tsize).
Abbreviation poly_size := (poly_size_with tsize).
Abbreviation factor_size := (factor_size_with tsize).
Abbreviation dh_size := (dh_size_with tsize).

(** ** Unfolding *)

Lemma height_gt0 pt : 0 < height pt.
Proof. by case: pt => [?|? ?|? ? ?] /=; lia. Qed.

(** The leaves of the readings of a pre-term are no higher than it, and
    lower than it when they are not the pre-term itself. *)
#[local] Lemma to_frac_lower P t :
  (∀ x, height x ≤ height t → P x) → Frac.all_vars P (to_frac t).
Proof.
elim: t => [o|o t IH|o t1 IH1 t2 IH2] h.
- case: o h => [n|a| | |] h /=; try (apply: Frac.all_vars_var; apply: h; lia).
  + exact: Frac.all_vars_zero.
  + exact: Frac.all_vars_one.
- case: o h => [kt| | | |] h /=; try (apply: Frac.all_vars_var; apply: h; lia).
  + by apply: Frac.all_vars_opp; apply: IH => x hx; apply: h => /=; lia.
  + by apply: Frac.all_vars_inv; apply: IH => x hx; apply: h => /=; lia.
- case: o h => [| | | | |] h /=; try (apply: Frac.all_vars_var; apply: h; lia).
  + by apply: Frac.all_vars_add; [apply: IH1|apply: IH2] => x hx;
      apply: h => /=; lia.
  + by apply: Frac.all_vars_mul; [apply: IH1|apply: IH2] => x hx;
      apply: h => /=; lia.
Qed.

#[local] Lemma to_vec_lower Pb Pe t :
  (∀ x, height x ≤ height t → Pb x) → (∀ x, height x ≤ height t → Pe x) →
  (∀ k, to_vec t !!! k ≠ Frac.zero → Pb k) ∧
  (∀ k, Frac.all_vars Pe (to_vec t !!! k)).
Proof.
have leaf u : is_dh u = false → Pb u →
    (∀ k, to_vec u !!! k ≠ Frac.zero → Pb k) ∧
    (∀ k, Frac.all_vars Pe (to_vec u !!! k)).
  move=> gu pu; rewrite to_vec_base //.
  split=> k; rewrite FFun.lookup_singleton.
    by case: bool_decide_reflect => [->|].
  by case: bool_decide; [exact: Frac.all_vars_one|exact: Frac.all_vars_zero].
elim: t => [o|o t IH|o t1 IH1 t2 IH2] hb he.
- case: o hb he => [n|a| | |] hb he; try (apply: leaf => //; apply: hb; lia).
  split=> k; rewrite to_vec_O0GOne FFun.lookup_empty //.
  exact: Frac.all_vars_zero.
- case: o hb he => [kt| | | |] hb he; try (apply: leaf => //; apply: hb; lia).
  have [k1 v1] : (∀ k, to_vec t !!! k ≠ Frac.zero → Pb k) ∧
                 (∀ k, Frac.all_vars Pe (to_vec t !!! k)).
    by apply: IH => x hx; [apply: hb|apply: he] => /=; lia.
  split=> k; rewrite to_vec_O1GInv Vec.lookup_opp.
    by move=> nk; apply: k1 => e; apply: nk; rewrite e Frac.opp_zero.
  exact: Frac.all_vars_opp.
- case: o hb he => [| | | | |] hb he; try (apply: leaf => //; apply: hb; lia).
  + have [k1 v1] : (∀ k, to_vec t1 !!! k ≠ Frac.zero → Pb k) ∧
                   (∀ k, Frac.all_vars Pe (to_vec t1 !!! k)).
      by apply: IH1 => x hx; [apply: hb|apply: he] => /=; lia.
    have [k2 v2] : (∀ k, to_vec t2 !!! k ≠ Frac.zero → Pb k) ∧
                   (∀ k, Frac.all_vars Pe (to_vec t2 !!! k)).
      by apply: IH2 => x hx; [apply: hb|apply: he] => /=; lia.
    split=> k; rewrite to_vec_O2GMul.
      by case/lookup_add_neq0; [apply: k1|apply: k2].
    by rewrite Vec.lookup_add; apply: Frac.all_vars_add; [exact: v1|exact: v2].
  + have [k1 v1] : (∀ k, to_vec t1 !!! k ≠ Frac.zero → Pb k) ∧
                   (∀ k, Frac.all_vars Pe (to_vec t1 !!! k)).
      by apply: IH1 => x hx; [apply: hb|apply: he] => /=; lia.
    have fe : Frac.all_vars Pe (to_frac t2).
      by apply: to_frac_lower => x hx; apply: he => /=; lia.
    split=> k; rewrite to_vec_O2Exp Vec.lookup_scale.
      by move=> nk; apply: k1 => z; apply: nk; rewrite z Frac.mul_zero_l.
    by apply: Frac.all_vars_mul; [exact: v1|exact: fe].
Qed.

#[local] Lemma to_frac_lower_lt n t :
  height t < n → Frac.all_vars (λ x, height x < n) (to_frac t).
Proof. by move=> ht; apply: to_frac_lower => x /=; lia. Qed.

#[local] Lemma to_vec_lower_lt n t :
  height t < n →
  (∀ k, to_vec t !!! k ≠ Frac.zero → height k < n) ∧
  (∀ k, Frac.all_vars (λ x, height x < n) (to_vec t !!! k)).
Proof. by move=> ht; apply: to_vec_lower => x /=; lia. Qed.

#[local] Lemma to_frac_height t :
  is_mod t → Frac.all_vars (λ x, height x < height t) (to_frac t).
Proof.
move=> M; move: M (to_frac_lower_lt (height t)).
case: t => [o|o t|o t1 t2]; case: o => //= _ F.
- exact: Frac.all_vars_zero.
- exact: Frac.all_vars_one.
- by apply: Frac.all_vars_opp; apply: F; lia.
- by apply: Frac.all_vars_inv; apply: F; lia.
- by apply: Frac.all_vars_add; apply: F; lia.
- by apply: Frac.all_vars_mul; apply: F; lia.
Qed.

#[local] Lemma to_vec_height t :
  is_dh t →
  (∀ k, to_vec t !!! k ≠ Frac.zero → height k < height t) ∧
  (∀ k, Frac.all_vars (λ x, height x < height t) (to_vec t !!! k)).
Proof.
move=> D; move: D (to_vec_lower_lt (height t)) (to_frac_lower_lt (height t)).
case: t => [o|o t|o t1 t2]; case: o => //= _ L F.
- split=> k; rewrite FFun.lookup_empty //; exact: Frac.all_vars_zero.
- have [k1 v1] := L t ltac:(lia).
  split=> k; rewrite Vec.lookup_opp.
    by move=> nk; apply: k1 => e; apply: nk; rewrite e Frac.opp_zero.
  exact: Frac.all_vars_opp.
- have [k1 v1] := L t1 ltac:(lia); have [k2 v2] := L t2 ltac:(lia).
  split=> k; first by case/lookup_add_neq0; [apply: k1|apply: k2].
  by rewrite Vec.lookup_add; apply: Frac.all_vars_add; [exact: v1|exact: v2].
- have [k1 v1] := L t1 ltac:(lia); have fe := F t2 ltac:(lia).
  split=> k; rewrite Vec.lookup_scale.
    by move=> nk; apply: k1 => z; apply: nk; rewrite z Frac.mul_zero_l.
  by apply: Frac.all_vars_mul; [exact: v1|exact: fe].
Qed.

Lemma sum_list_with_ext {A} (f g : A → nat) l :
  (∀ x, x ∈ l → f x = g x) → sum_list_with f l = sum_list_with g l.
Proof.
elim: l => [|x l IH] //= h.
rewrite h; last by constructor.
by rewrite IH // => y yl; apply: h; constructor.
Qed.

Lemma mono_size_with_ext f g (n : MSet.mset pre_term) :
  (∀ x, x ∈ n → f x = g x) → mono_size_with f n = mono_size_with g n.
Proof.
move=> h; rewrite /mono_size_with.
by apply: sum_list_with_ext => x /MSet.elem_of_elements; apply: h.
Qed.

Lemma poly_size_with_ext f g (q : poly) :
  (∀ n x, n ∈ Poly.monos q → x ∈ n → f x = g x) →
  poly_size_with f q = poly_size_with g q.
Proof.
move=> h; rewrite /poly_size_with.
have E : ∀ X : MSet.mset (MSet.mset pre_term),
    (∀ n, n ∈ X → n ∈ Poly.car q) →
    sum_list_with (mono_size_with f) (elements X) =
    sum_list_with (mono_size_with g) (elements X).
  move=> X hX; apply: sum_list_with_ext => n /MSet.elem_of_elements nX.
  by apply: mono_size_with_ext => x; apply: h; apply/Poly.elem_of_monos/hX.
rewrite E; last by move=> n nq; apply/SMS.elem_of_pos_neg; left.
by rewrite E // => n nq; apply/SMS.elem_of_pos_neg; right.
Qed.

Lemma factor_size_with_ext f g b n q :
  f b = g b → (∀ x, x ∈ n → f x = g x) →
  poly_size_with f q = poly_size_with g q →
  factor_size_with f b n q = factor_size_with g b n q.
Proof.
move=> hb hn hq.
by rewrite /factor_size_with hb hq (mono_size_with_ext f g n hn).
Qed.

Lemma dh_size_with_ext f g m :
  (∀ k, m !!! k ≠ Frac.zero → f k = g k) →
  (∀ k, Frac.all_vars (λ x, f x = g x) (m !!! k)) →
  dh_size_with f m = dh_size_with g m.
Proof.
move=> hk hv; rewrite /dh_size_with.
apply: sum_list_with_ext => -[k v] /FFun.elem_of_to_list [mk nv].
have fk : f k = g k by apply: hk; rewrite mk.
have A := hv k; rewrite mk in A.
have hd : poly_size_with f (Frac.den v) = poly_size_with g (Frac.den v).
  by apply: poly_size_with_ext => n x nd xn; apply: (A n x) => //; right.
have F : ∀ X : MSet.mset (MSet.mset pre_term),
    (∀ n, n ∈ X → n ∈ Poly.car (Frac.num v)) →
    sum_list_with (λ n, factor_size_with f k n (Frac.den v)) (elements X) =
    sum_list_with (λ n, factor_size_with g k n (Frac.den v)) (elements X).
  move=> X hX; apply: sum_list_with_ext => n /MSet.elem_of_elements nX.
  apply: factor_size_with_ext => // x xn.
  by apply: (A n x) => //; left; apply/Poly.elem_of_monos/hX.
rewrite /entry_size_with [(k, v).1]/= [(k, v).2]/= F; last first.
  by move=> n nq; apply/SMS.elem_of_pos_neg; left.
by rewrite F // => n nq; apply/SMS.elem_of_pos_neg; right.
Qed.

Lemma tsize_body_ext f g pt :
  (∀ x, height x < height pt → f x = g x) → tsize_body f pt = tsize_body g pt.
Proof.
move=> h; rewrite /tsize_body.
case M: (is_mod pt).
  have A := to_frac_height pt ltac:(by rewrite M).
  have A' : ∀ n x, n ∈ Poly.monos (Frac.num (to_frac pt)) ∨
                   n ∈ Poly.monos (Frac.den (to_frac pt)) → x ∈ n → f x = g x.
    by move=> n x nr xn; apply: h; apply: (A n x nr xn).
  rewrite (poly_size_with_ext f g (Frac.num _));
    last by move=> n x nr; apply: A'; left.
  rewrite (poly_size_with_ext f g (Frac.den _)) //.
  by move=> n x nr; apply: A'; right.
case D: (is_dh pt).
  have [K V] := to_vec_height pt ltac:(by rewrite D).
  rewrite (dh_size_with_ext f g) //.
  - by move=> k /K; apply: h.
  - by move=> k; apply: Frac.all_vars_impl (V k) => x; apply: h.
case: pt h {M D} => [o|o t|o t1 t2] h //=.
- by rewrite h //=; lia.
- have h1 : f t1 = g t1 by apply: h => /=; lia.
  have h2 : f t2 = g t2 by apply: h => /=; lia.
  by rewrite h1 h2.
Qed.

Lemma tsize_rec_irrel n1 n2 pt :
  height pt ≤ n1 → height pt ≤ n2 → tsize_rec n1 pt = tsize_rec n2 pt.
Proof.
elim: n1 n2 pt => [|n1 IH] [|n2] pt h1 h2; try by have := height_gt0 pt; lia.
apply: tsize_body_ext => x hx; apply: IH; lia.
Qed.

Lemma tsize_unfold pt : tsize pt = tsize_body tsize pt.
Proof.
rewrite {1}/tsize; case E: (height pt) => [|n].
  by have := height_gt0 pt; lia.
apply: tsize_body_ext => x hx; apply: tsize_rec_irrel; lia.
Qed.

Lemma tsize_free pt : is_non_free pt = false →
  tsize pt =
    match pt with
    | PT0 _ => 1
    | PT1 _ t => S (tsize t)
    | PT2 _ t1 t2 => S (tsize t1 + tsize t2)
    end.
Proof. by rewrite tsize_unfold; case: pt => [[]|[] ?|[] ? ?]. Qed.

Lemma tsize_mod pt : is_mod pt →
  tsize pt = S (poly_size (Frac.num (to_frac pt)) +
                poly_size (Frac.den (to_frac pt))).
Proof. by rewrite tsize_unfold /tsize_body; case: (is_mod pt). Qed.

Lemma tsize_dh pt : is_dh pt → tsize pt = S (dh_size (to_vec pt)).
Proof.
move=> /Is_true_true_1 D.
by rewrite tsize_unfold /tsize_body (dh_not_mod _ D) D.
Qed.

Lemma tsize_pos pt : 0 < tsize pt.
Proof.
rewrite tsize_unfold /tsize_body.
case: (is_mod pt) => /=; first lia.
case: (is_dh pt) => /=; first lia.
by case: pt => * /=; lia.
Qed.

(** ** Polynomial sizes *)

Lemma mono_size_singleton x : mono_size {[+ x +]} = tsize x.
Proof. by rewrite /mono_size_with MSet.elements_singleton /=; lia. Qed.

Lemma mono_size_disj_union (m n : MSet.mset pre_term) :
  mono_size (m ⊎ n) = mono_size m + mono_size n.
Proof.
rewrite /mono_size_with -sum_list_with_app; apply: sum_list_with_Permutation.
exact: MSet.elements_disj_union.
Qed.

Lemma poly_size_monoE X : poly_size (Poly.mono X) = mono_size X.
Proof.
rewrite /poly_size_with Poly.car_mono SMS.pos_singleton SMS.neg_singleton.
by rewrite MSet.elements_singleton MSet.elements_empty /=; lia.
Qed.

Lemma poly_size_one : poly_size Poly.one = 0.
Proof.
by rewrite Poly.oneE poly_size_monoE /mono_size_with MSet.elements_empty.
Qed.

Lemma poly_size_ge (q : poly) n :
  n ∈ Poly.monos q → mono_size n ≤ poly_size q.
Proof.
move=> /Poly.elem_of_monos; rewrite /poly_size_with.
move=> /SMS.elem_of_pos_neg [] /MSet.elem_of_elements h.
- set P := sum_list_with _ (elements (SMS.pos _)).
  have : mono_size n ≤ P := sum_list_with_in _ _ _ h.
  lia.
- set N := sum_list_with _ (elements (SMS.neg _)).
  have : mono_size n ≤ N := sum_list_with_in _ _ _ h.
  lia.
Qed.

(** ** Sizes of encodings *)

Lemma tsize_mk_exp_mono b n :
  negb (is_dh b) → wf_frac (Poly.mono n) →
  tsize (mk_exp b (Poly.mono n)) ≤ S (S (tsize b + S (mono_size n))).
Proof.
move=> bD wr; rewrite /mk_exp; case: bool_decide_reflect => [_|n1]; first lia.
have nz : (Poly.mono n : frac) ≠ Frac.zero.
  by apply: Frac.mono_num_neq0; exists n; rewrite Frac.num_of_poly.
rewrite (tsize_dh (PT2 O2Exp b (of_frac (Poly.mono n)))) // to_vec_O2Exp.
rewrite (to_frac_of_frac _ wr) (to_vec_Ndh _ bD) Vec.scale_singleton.
rewrite (left_id Frac.one Frac.mul) /dh_size_with FFun.to_list_singleton //=.
rewrite /entry_size_with Frac.num_of_poly Frac.den_of_poly Poly.car_mono.
rewrite SMS.pos_singleton SMS.neg_singleton MSet.elements_singleton.
rewrite MSet.elements_empty /= /factor_size_with poly_size_one; lia.
Qed.

(** ** Sizes of the variables of fractions *)

Lemma tsize_vars_lt pt x :
  is_mod pt → x ∈ Frac.vars (to_frac pt) → tsize x < tsize pt.
Proof.
move=> M; rewrite /Frac.vars (tsize_mod _ M) elem_of_app.
case=> /Poly.elem_of_vars [m [mr /MSet.elem_of_elements xm]].
- have : tsize x ≤ mono_size m := sum_list_with_in _ _ _ xm.
  have := poly_size_ge _ _ mr; lia.
- have : tsize x ≤ mono_size m := sum_list_with_in _ _ _ xm.
  have := poly_size_ge _ _ mr; lia.
Qed.

End PreTerm.
