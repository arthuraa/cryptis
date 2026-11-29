From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From stdpp Require Import namespaces.
From iris.algebra Require Import agree auth csum gset gmap excl frac.
From iris.heap_lang Require Import notation proofmode.
From cryptis Require Import lib.
From cryptis Require Import cryptis primitives tactics.
From cryptis.lib Require Import poly poly_gcd frac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Pure facts about shares: a share is a base raised to a single atom, and
    its logarithm at that base is that atom. *)

#[local] Lemma base_Ndh g : negb (is_exp g) → negb (is_gmul g) → negb (is_dh g).
Proof. by rewrite /is_dh; case: (is_exp g); case: (is_gmul g). Qed.

#[local] Lemma single_atoms (x : term) :
  negb (is_mod x) → ∀ y, y ∈ ({[+ x +]} : MSet.mset term) → negb (is_mod y).
Proof. by move=> nx y /MSet.elem_of_singleton ->. Qed.

#[local] Lemma TExp_single k x :
  negb (is_mod x) →
  TExp k x = TExp k (TFrac (Frac.of_poly (Poly.mono {[+ x +]}))).
Proof.
move=> nx; congr TExp; apply: frac_of_inj.
rewrite (frac_of_mono (single_atoms nx)) frac_of_Nmod //.
by rewrite Frac.varE Poly.varE.
Qed.

#[local] Lemma mono_car (ν : MSet.mset term) :
  ν ∈ Poly.car (Frac.num (Frac.of_poly (Poly.mono ν))).
Proof.
by rewrite Frac.num_of_poly Poly.car_mono; apply/SMS.elem_of_singleton.
Qed.

#[local] Lemma of_poly_mono_inj (μ ν : MSet.mset term) :
  Frac.of_poly (Poly.mono μ) = Frac.of_poly (Poly.mono ν) → μ = ν.
Proof.
move=> /Frac.of_poly_inj /(f_equal Poly.car); rewrite !Poly.car_mono => e.
have : μ ∈ ({[+ μ +]} : SMS.sms (MSet.mset term)).
  exact/SMS.elem_of_singleton.
by rewrite e => /SMS.elem_of_singleton.
Qed.

#[local] Lemma of_poly_mono_neq0 (ν : MSet.mset term) :
  Frac.of_poly (Poly.mono ν) ≠ Frac.zero.
Proof.
move=> /(f_equal Frac.num); rewrite Frac.num_of_poly Frac.num_zero.
exact: PolyGcd.mono_neq0.
Qed.

Lemma log_TExp_single g x :
  negb (is_dh g) → negb (is_mod x) →
  {[+ x +]} ∈ Poly.car (Frac.num (frac_of (log g (TExp g x)))).
Proof.
move=> gD nx.
rewrite (TExp_single _ nx) (frac_of_log_TExp_mono _ gD (single_atoms nx)).
by rewrite bool_decide_eq_true_2 //; exact: mono_car.
Qed.

Lemma log_TExp_pair g a b :
  negb (is_dh g) → negb (is_mod a) → negb (is_mod b) →
  {[+ a; b +]} ∈
  Poly.car (Frac.num (frac_of (log g (TExp g (TMul a b))))).
Proof.
move=> gD Nm_a Nm_b.
have abA y : y ∈ ({[+ a; b +]} : MSet.mset term) → negb (is_mod y).
  by case/MSet.elem_of_disj_union => /MSet.elem_of_singleton ->.
have -> : TMul a b = TFrac (Frac.of_poly (Poly.mono {[+ a; b +]})).
  apply: frac_of_inj; rewrite frac_of_TMul (frac_of_mono abA) !frac_of_Nmod //.
  by rewrite !Frac.varE -Frac.of_poly_mul !Poly.varE Poly.mul_mono.
rewrite (frac_of_log_TExp_mono _ gD abA) bool_decide_eq_true_2 //.
exact: mono_car.
Qed.

#[local] Lemma TNonce_neq_TExp g (a : nonce) :
  negb (is_dh g) → TNonce a ≠ TExp g a.
Proof.
move=> gD e.
have := frac_of_log_TExp_mono (TNonce a) gD (single_atoms (x := TNonce a) I).
rewrite -(@TExp_single g (TNonce a) I) -e frac_of_log_atom //.
rewrite bool_decide_eq_true_2 //.
case: bool_decide_reflect => _ e'; last exact: Frac.one_neq0 e'.
move: e'; rewrite Frac.oneE Poly.oneE => /of_poly_mono_inj.
exact: MSet.empty_neq_singleton.
Qed.

(** A share has one atom in each monomial of its logarithms, so a monomial
    with two atoms never comes from a share. *)
#[local] Lemma share_mono k μ :
  negb (is_dh k) → (∀ x, x ∈ μ → negb (is_mod x)) →
  (∃ k' x, negb (is_dh k') ∧ negb (is_mod x) ∧
           TExp k (TFrac (Frac.of_poly (Poly.mono μ))) = TExp k' x) →
  ∃ x, μ = {[+ x +]}.
Proof.
move=> kD μA [k' [x [k'D [nx E]]]]; exists x.
have := frac_of_log_TExp_mono k kD μA.
rewrite E (TExp_single _ nx).
rewrite (frac_of_log_TExp_mono _ k'D (single_atoms nx)).
rewrite (bool_decide_eq_true_2 (k = k)) //.
case: bool_decide_reflect => _ e; last by case: (of_poly_mono_neq0 (eq_sym e)).
by move/of_poly_mono_inj: e => ->.
Qed.

#[local] Lemma share_pair k μ a b :
  negb (is_dh k) → (∀ x, x ∈ μ → negb (is_mod x)) → {[+ a; b +]} ⊆ μ →
  ¬ (∃ k' x, negb (is_dh k') ∧ negb (is_mod x) ∧
             TExp k (TFrac (Frac.of_poly (Poly.mono μ))) = TExp k' x).
Proof.
move=> kD μA ab /(share_mono kD μA) [x ex].
move: (MSet.subseteq_size _ _ ab); rewrite ex.
by rewrite MSet.size_disj_union !MSet.size_singleton; lia.
Qed.

#[local] Lemma pair_ne (a b : term) : ({[+ a; b +]} : MSet.mset term) ≠ ∅.
Proof.
move=> e; case: (MSet.not_elem_of_empty a); rewrite -e.
by apply/MSet.elem_of_disj_union; left; apply/MSet.elem_of_singleton.
Qed.

Section DH.

Context `{!cryptisGS Σ, !heapGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types t : term.

Implicit Types Ψ : val → iProp.
Implicit Types kA kB : term.

Variable P : term → iProp.

(** [t] is a Diffie-Hellman share: a base raised to a single atom.  This is
    the whole of what the secrecy lemmas at the end of this file read off a
    seed's [exp_pred], and [dh_publ] is it plus whatever invariant [P] the
    protocol wants to attach. *)
Definition dh_key_share t : iProp :=
  ⌜∃ k x, negb (is_dh k) ∧ negb (is_mod x) ∧ t = TExp k x⌝.

Definition dh_publ t : iProp :=
  dh_key_share t ∧ P t.

Definition dh_seed t : iProp :=
  minted t ∧
  ⌜negb (is_mod t)⌝ ∧
  □ (public t ↔ ▷ False) ∧
  □ (∀ t', exp_pred t t' ↔ ▷ □ dh_publ t') ∧
  □ (∀ t', exp_pred (TInv t) t' ↔ ▷ False).

Lemma dh_seed_elim0 a :
  dh_seed a -∗
  public a -∗
  ▷ False.
Proof.
iIntros "#(_ & _ & aP & _) #p_t".
by iApply "aP".
Qed.

Lemma dh_seed_elim1 g a :
  negb (is_exp g) → negb (is_gmul g) →
  dh_seed a -∗
  public (TExp g a) -∗
  ▷ P (TExp g a).
Proof.
iIntros "%gNX %gNm #aP #p_t".
iAssert ⌜negb (is_mod a)⌝%I as %Nm_a; first by iDestruct "aP" as "(_ & $ & _)".
have gD := base_Ndh gNX gNm.
have aa : a ∈ ({[+ a +]} : MSet.mset term) by apply/MSet.elem_of_singleton.
iPoseProof (public_inv_same (log_TExp_single gD Nm_a) aa with "p_t")
  as "[#contra|(%μ & %aμ & %μa & H)]".
  by iDestruct (dh_seed_elim0 with "aP contra") as ">[]".
have -> : μ = {[+ a +]}.
  apply: MSet.count_inj => z; move/MSet.subseteq_count: μa => /(_ z).
  have := proj1 (MSet.elem_of_count a μ) aμ.
  rewrite !MSet.count_singleton.
  by case: bool_decide_reflect => [->|_]; lia.
rewrite -(TExp_single _ Nm_a).
iDestruct "aP" as "(_ & _ & _ & #dh & _)".
iSpecialize ("dh" with "H"); iNext.
by iDestruct "dh" as "#[_ $]".
Qed.

Lemma dh_seed_elim2 g a b :
  negb (is_exp g) → negb (is_gmul g) →
  dh_seed a -∗
  dh_seed b -∗
  public (TExp g (TMul a b)) -∗
  ▷ False.
Proof.
iIntros "%gXN %gNm #aP #bP #p".
iAssert ⌜negb (is_mod a)⌝%I as %Nm_a; first by iDestruct "aP" as "(_ & $ & _)".
iAssert ⌜negb (is_mod b)⌝%I as %Nm_b; first by iDestruct "bP" as "(_ & $ & _)".
have gD := base_Ndh gXN gNm.
iPoseProof (public_inv (log_TExp_pair gD Nm_a Nm_b) (reflexivity _)
              (@pair_ne a b) with "p") as (c) "[%c_ab H]".
rewrite MSet.elem_of_disj_union !MSet.elem_of_singleton in c_ab.
iDestruct "H" as "[p_c|(%μ & %abμ & %μν & contra)]".
  case: c_ab => ->.
  - iDestruct (dh_seed_elim0 with "aP p_c") as ">[]".
  - iDestruct (dh_seed_elim0 with "bP p_c") as ">[]".
iAssert (▷ □ dh_publ (TExp g (TFrac (Frac.of_poly (Poly.mono μ)))))%I
  as "[>%ks _]".
  iDestruct "aP" as "(_ & _ & _ & #aP & _)".
  iDestruct "bP" as "(_ & _ & _ & #bP & _)".
  by case: c_ab => ->; [iApply "aP"|iApply "bP"].
have μA y : y ∈ μ → negb (is_mod y).
  move=> /(MSet.elem_of_subseteq _ _ _ μν) /MSet.elem_of_disj_union.
  by case=> /MSet.elem_of_singleton ->.
by case: (share_pair gD μA abμ ks).
Qed.

Lemma dh_public_TExp g a :
  negb (is_exp g) → negb (is_gmul g) →
  minted g -∗
  dh_seed a -∗
  ▷ □ P (TExp g a) -∗
  public (TExp g a).
Proof.
iIntros "%gXN %gNm #gP (#m & %Nm_a & #aP1 & #aP2 & _) #P_a".
rewrite public_TExp_iff //; do !iSplit => //.
- iRight. iApply "aP2"; do 2!iModIntro; iSplit => //.
  by iPureIntro; exists g, a; split; first exact: base_Ndh.
- iModIntro; iIntros "#p".
  by iApply False_public; last iApply "aP1".
Qed.

Definition mk_dh : val := mk_nonce.

Lemma wp_mk_dh (T : gset term) g (Ψ : val → iProp) :
  negb (is_exp g) -> negb (is_gmul g) ->
  cryptis_ctx -∗
  minted g -∗
  □ (∀ t, ⌜t ∈ T⌝ -∗ minted t) -∗
  (∀ a, minted a -∗
        dh_seed a -∗
        term_token a ⊤ -∗
        term_token (TExp g a) ⊤ -∗
        ⌜∀ t t', t ∈ T → subterm t' t → a ≠ TInv t'⌝ -∗
        Ψ a) -∗
  WP mk_dh #() {{ Ψ }}.
Proof.
iIntros "%gNX %gNm #ctx #minted_g #minted_T post".
iApply (wp_mk_nonce_freshN T (λ _, False%I) dh_publ
         (λ t : nonce, {[t : term; TExp g t]})
  with "[//]" ) => //.
  iIntros "%t".
  rewrite big_sepS_forall; iIntros (t').
  rewrite elem_of_union !elem_of_singleton; iIntros "[->|->]"; eauto.
  rewrite minted_TExp //; last by apply: atom_frac_neq0.
  iIntros "!>"; iSplit; eauto.
  by iIntros "[??]".
iIntros (a) "%a_T #m_a #aP #? #? token".
have Nm_a : negb (is_mod a) by [].
have a_ga : TNonce a ≠ TExp g a by apply: TNonce_neq_TExp; exact: base_Ndh.
rewrite big_sepS_union ?big_sepS_singleton; last set_solver.
iDestruct "token" as "[t1 t3]".
iApply ("post" with "[$] [] [$] [$]") => //.
  iFrame "#"; rewrite bi.intuitionistic_intuitionistically.
  by eauto.
iPureIntro => t t' t_T t'_t contra.
rewrite -[t']TInvK -contra in t'_t.
apply: (a_T _ t_T); apply: subterm_trans t'_t.
apply: (@subterm_atoms _ _ (TNonce a)) => //.
by apply/atoms_TInv; apply/(@atoms_atom (TNonce a) (TNonce a) Nm_a).
Qed.

End DH.

(** [P] plays no role below, so these live outside [Section DH]: inside it the
    unused section variable would be generalised into every statement. *)
Section DHKeyShare.

Context `{!cryptisGS Σ, !heapGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types t : term.

(** ** Shares and secrets of a [dh_key_share] seed

    A protocol that does not want [dh_seed]'s "the seed is never public" clause
    -- ISO-DH and OPAQUE both need a weaker, conditional secrecy -- still gets
    the two facts that matter from the bare
    [∀ t, exp_pred a t ↔ ▷ □ dh_key_share t]: its share [g^a] is public,
    and [g^ab] stays secret as long as both seeds do. *)

Lemma dh_key_share_pair k μ a b :
  negb (is_dh k) → (∀ x, x ∈ μ → negb (is_mod x)) → {[+ a; b +]} ⊆ μ →
  dh_key_share (TExp k (TFrac (Frac.of_poly (Poly.mono μ)))) ⊢@{iProp} False.
Proof. by move=> kD μA ab; iIntros "%ks"; case: (share_pair kD μA ab ks). Qed.

(* [dh_public_TExp] without [dh_seed]'s secrecy clause on [a].  That clause is
   what discharges [public a → public g] by absurdity, so without it the
   generator has to be public -- which it always is. *)
Lemma public_dh_share g a :
  negb (is_exp g) → negb (is_gmul g) →
  negb (is_mod a) →
  public g -∗
  minted a -∗
  □ (∀ t, exp_pred a t ↔ ▷ □ dh_key_share t) -∗
  public (TExp g a).
Proof.
move=> gNx gNm Nm; iIntros "#p_g #m_a #pred_a".
iPoseProof (public_minted with "p_g") as "#m_g".
rewrite public_TExp_iff //.
do !iSplit => //; last by iIntros "!> _".
iRight.
iApply "pred_a". iPureIntro.
by exists g, a; split; first exact: base_Ndh.
Qed.

(* Either seed being public makes the shared secret public. *)
Lemma public_dh_secret1 g a b :
  negb (is_exp g) → negb (is_gmul g) →
  negb (is_mod a) →
  negb (is_mod b) →
  public g -∗
  minted a -∗
  minted b -∗
  □ (∀ t, exp_pred a t ↔ ▷ □ dh_key_share t) -∗
  □ (∀ t, exp_pred b t ↔ ▷ □ dh_key_share t) -∗
  public a ∨ public b -∗
  public (TExp g (TMul a b)).
Proof.
move=> gNx gNm Nm_a Nm_b.
iIntros "#p_g #m_a #m_b #pred_a #pred_b #[H|H]".
- rewrite -TExpA TExpC.
  iApply public_TExp => //. by iApply (public_dh_share gNx gNm Nm_b).
- rewrite -TExpA.
  iApply public_TExp => //. by iApply (public_dh_share gNx gNm Nm_a).
Qed.

(* The general form of [public_dh_secret2]: [a] and [b] need only *occur* in a
   monomial [ν] of a logarithm of [t], not exhaust it.  [public_inv] already
   takes an arbitrary sub-multiset of [ν], so the other atoms -- which may well
   be public, as HMQV's hash multipliers are -- are simply skipped.  A version
   that concluded only "*some* atom of [ν] is public" would be vacuous there.
   Since multiplicities count, [a] may equal [b]: a share has a single atom, so
   its monomial never contains [a] twice. *)
Lemma public_dh_secret_gen2 a b t k ν :
  ν ∈ Poly.car (Frac.num (frac_of (log k t))) → {[+ a; b +]} ⊆ ν →
  □ (∀ u, exp_pred a u ↔ ▷ □ dh_key_share u) -∗
  □ (∀ u, exp_pred b u ↔ ▷ □ dh_key_share u) -∗
  public t -∗
  public a ∨ public b.
Proof.
iIntros "%νr %ab_ν #pred_a #pred_b #p".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
have νA y : y ∈ ν → negb (is_mod y).
  by apply: (all_vars_frac_of (log k t) ν y); left.
iPoseProof (public_minted with "p") as "#m".
iDestruct (minted_dh nr with "m") as "[_ #mv]".
iAssert (minted a ∧ minted b)%I as "#[ma mb]".
{ iSplit; iApply "mv"; iPureIntro; rewrite /Frac.vars elem_of_app; left;
    apply/Poly.elem_of_vars; exists ν; split => //;
    apply: (MSet.elem_of_subseteq _ _ _ ab_ν);
    apply/MSet.elem_of_disj_union; [left|right];
    exact/MSet.elem_of_singleton. }
iAssert (◇ (public a ∨ public b))%I as "[H|H]"; first last.
- by iRight; iApply except_0_public.
- by iLeft; iApply except_0_public.
iPoseProof (public_inv νr ab_ν (@pair_ne a b) with "p") as (c) "[%c_ab H]".
rewrite MSet.elem_of_disj_union !MSet.elem_of_singleton in c_ab.
iDestruct "H" as "[H|(%μ & %abμ & %μν & H)]".
  by case: c_ab => ->; eauto.
have μA y : y ∈ μ → negb (is_mod y).
  by move=> /(MSet.elem_of_subseteq _ _ _ μν); exact: νA.
iAssert (▷ □ dh_key_share (TExp k (TFrac (Frac.of_poly (Poly.mono μ)))))%I
  as ">%contra".
  by case: c_ab => ->; [iApply "pred_a"|iApply "pred_b"].
by case: (share_pair kD μA abμ contra).
Qed.

Lemma public_dh_secret_gen a b t k ν (Q : iProp) :
  ν ∈ Poly.car (Frac.num (frac_of (log k t))) → {[+ a; b +]} ⊆ ν →
  □ (public a ↔ Q) -∗
  □ (∀ u, exp_pred a u ↔ ▷ □ dh_key_share u) -∗
  □ (public b ↔ Q) -∗
  □ (∀ u, exp_pred b u ↔ ▷ □ dh_key_share u) -∗
  (public t → Q).
Proof.
move=> νr ab_ν.
iIntros "#s_a #pred_a #s_b #pred_b #p".
iPoseProof (public_dh_secret_gen2 νr ab_ν with "pred_a pred_b p") as "H".
by iDestruct "H" as "[H|H]"; [iApply "s_a"|iApply "s_b"].
Qed.

Lemma public_dh_secret2 g a b :
  negb (is_exp g) → negb (is_gmul g) →
  negb (is_mod a) →
  negb (is_mod b) →
  □ (∀ t, exp_pred a t ↔ ▷ □ dh_key_share t) -∗
  □ (∀ t, exp_pred b t ↔ ▷ □ dh_key_share t) -∗
  public (TExp g (TMul a b)) -∗
  public a ∨ public b.
Proof.
move=> gNx gNm Nm_a Nm_b; iIntros "#pred_a #pred_b #p".
have νr := log_TExp_pair (base_Ndh gNx gNm) Nm_a Nm_b.
by iApply (public_dh_secret_gen2 νr (reflexivity _) with "pred_a pred_b p").
Qed.

Lemma public_dh_secret' g a b (Q : iProp) :
  negb (is_exp g) → negb (is_gmul g) →
  negb (is_mod a) →
  negb (is_mod b) →
  □ (public a ↔ Q) -∗
  □ (∀ t, exp_pred a t ↔ ▷ □ dh_key_share t) -∗
  □ (public b ↔ Q) -∗
  □ (∀ t, exp_pred b t ↔ ▷ □ dh_key_share t) -∗
  (public (TExp g (TMul a b)) → Q).
Proof.
move=> gNx gNm Nm_a Nm_b.
iIntros "#s_a #pred_a #s_b #pred_b #p_share".
iPoseProof (public_dh_secret2 gNx gNm Nm_a Nm_b
              with "pred_a pred_b p_share") as "H".
by iDestruct "H" as "[H|H]"; [iApply "s_a"|iApply "s_b"].
Qed.

End DHKeyShare.
