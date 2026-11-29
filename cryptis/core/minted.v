From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From stdpp Require Import gmap.
From iris.algebra Require Import agree auth gset gmap list reservation_map excl.
From iris.algebra Require Import functions.
From iris.base_logic.lib Require Import saved_prop invariants.
From iris.heap_lang Require Import notation proofmode.
From cryptis Require Import lib.
From cryptis.lib Require Import sms frac.
From cryptis.core Require Import term.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Minted.

Context `{heapGS Σ}.

Abbreviation iProp := (iProp Σ).

lock Definition minted t : iProp :=
  [∗ set] a ∈ nonces_of_term t, meta (nonce_loc a) (nroot.@"minted") ().

#[global] Instance Persistent_minted t : Persistent (minted t).
Proof. rewrite unlock; apply _. Qed.

#[global] Instance Timeless_minted t : Timeless (minted t).
Proof. rewrite unlock; apply _. Qed.

Lemma subterm_minted t1 t2 :
  subterm t1 t2 → minted t2 -∗ minted t1.
Proof.
rewrite unlock !big_sepS_forall; iIntros "%sub m_t2 %t %t_t1".
move/subterm_nonces_of_term in sub.
iApply "m_t2". iPureIntro. set_solver.
Qed.

Lemma minted_TInt n : minted (TInt n) ⊣⊢ True.
Proof. by rewrite unlock nonces_of_termE big_sepS_empty. Qed.

Lemma minted_TPair t1 t2 : minted (TPair t1 t2) ⊣⊢ minted t1 ∧ minted t2.
Proof. by rewrite unlock nonces_of_termE !big_sepS_union_pers. Qed.

Lemma minted_TNonce a :
  minted (TNonce a) ⊣⊢ meta (nonce_loc a) (nroot.@"minted") ().
Proof. by rewrite unlock nonces_of_termE big_sepS_singleton. Qed.

Lemma minted_TKey kt t : minted (TKey kt t) ⊣⊢ minted t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_TSeal k t : minted (TSeal k t) ⊣⊢ minted k ∧ minted t.
Proof. by rewrite unlock nonces_of_termE !big_sepS_union_pers. Qed.

Lemma minted_THash t : minted (THash t) ⊣⊢ minted t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_TInv t : minted (TInv t) ⊣⊢ minted t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_TGInv t : minted (TGInv t) ⊣⊢ minted t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_TMul s :
  (∀ u, u ∈ s → negb (is_mod u)) ->
  minted (TMul s) ⊣⊢ [∗ list] t ∈ elements s, minted t.
Proof.
move => ic.
rewrite unlock (nonces_of_term_TMul ic).
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma minted_base_exps t :
  minted t ⊣⊢
  minted (base t) ∧ [∗ list] t' ∈ elements (exps t), minted t'.
Proof.
rewrite unlock (nonces_of_term_base_exps t) big_sepS_union_pers.
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma all_minted_TMul s :
  ([∗ list] t ∈ elements s, minted t) ⊢ minted (TMul s).
Proof.
rewrite unlock !big_sepS_forall.
iIntros "Hts" (l) "%l_in".
have /elem_of_subseteq in_nonces := @nonces_of_term_TMul_subseteq s.
move: l_in => /(in_nonces l); rewrite elem_of_union_list.
case => _ [] /list_elem_of_fmap [] t' [] -> ??.
rewrite big_sepL_elem_of // big_sepS_forall.
by iApply "Hts".
Qed.

Lemma all_minted_TSum s :
  ([∗ list] t ∈ elements s, minted t) ⊢ minted (TSum s).
Proof.
rewrite unlock !big_sepS_forall.
iIntros "Hts" (l) "%l_in".
have /elem_of_subseteq in_nonces := @nonces_of_term_TSum_subseteq s.
move: l_in => /(in_nonces l); rewrite elem_of_union_list.
case => _ [] /list_elem_of_fmap [] t' [] -> ??.
rewrite big_sepL_elem_of // big_sepS_forall.
by iApply "Hts".
Qed.

Lemma all_minted_TGMul s :
  ([∗ list] t ∈ elements s, minted t) ⊢ minted (TGMul s).
Proof.
rewrite unlock !big_sepS_forall.
iIntros "Hts" (l) "%l_in".
have /elem_of_subseteq in_nonces := @nonces_of_term_TGMul_subseteq s.
move: l_in => /(in_nonces l); rewrite elem_of_union_list.
case => _ [] /list_elem_of_fmap [] t' [] -> ??.
rewrite big_sepL_elem_of // big_sepS_forall.
by iApply "Hts".
Qed.

Lemma all_minted_TMul2 t1 t2 :
  minted t1 ∧ minted t2 ⊢ minted (TMul {[+ t1; t2 +]}).
Proof.
iIntros "#[m1 m2]"; iApply all_minted_TMul.
iApply big_sepL_intro; iIntros "!>" (k u Hk).
move: (list_elem_of_lookup_2 _ _ _ Hk) => /SMS.elem_of_elements.
by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton ->.
Qed.

Lemma all_minted_TSum2 t1 t2 :
  minted t1 ∧ minted t2 ⊢ minted (TSum {[+ t1; t2 +]}).
Proof.
iIntros "#[m1 m2]"; iApply all_minted_TSum.
iApply big_sepL_intro; iIntros "!>" (k u Hk).
move: (list_elem_of_lookup_2 _ _ _ Hk) => /SMS.elem_of_elements.
by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton ->.
Qed.

Lemma all_minted_TGMul2 t1 t2 :
  minted t1 ∧ minted t2 ⊢ minted (TGMul {[+ t1; t2 +]}).
Proof.
iIntros "#[m1 m2]"; iApply all_minted_TGMul.
iApply big_sepL_intro; iIntros "!>" (k u Hk).
move: (list_elem_of_lookup_2 _ _ _ Hk) => /SMS.elem_of_elements.
by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton ->.
Qed.

Lemma minted_factors t :
  minted t ⊣⊢ [∗ list] t' ∈ elements (factors t), minted t'.
Proof.
rewrite unlock (nonces_of_term_factors t).
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma minted_gfactors t :
  minted t ⊣⊢ [∗ list] t' ∈ elements (gfactors t), minted t'.
Proof.
rewrite unlock (nonces_of_term_gfactors t).
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma minted_TGMul s :
  (∀ u, u ∈ s → negb (is_gmul u)) → (∀ u, u ∈ s → mono_den_logs u) →
  minted (TGMul s) ⊣⊢ [∗ list] t ∈ elements s, minted t.
Proof.
move=> Ng L; rewrite minted_gfactors (gfactors_TGMul _ L).
rewrite (SMS.bind_ext _ (λ u, {[+ u +]})) ?SMS.bind_unit //.
by move=> u us; rewrite gfactors_Ngmul //; exact: Ng.
Qed.

Lemma minted_atoms t :
  minted t ⊣⊢ [∗ list] t' ∈ atoms t, minted t'.
Proof.
rewrite unlock (nonces_of_term_atoms t).
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma minted_TExp t1 t2 :
  negb (is_exp t1) -> negb (is_gmul t1) -> frac_of t2 ≠ Frac.zero ->
  minted (TExp t1 t2) ⊣⊢ minted t1 ∧ minted t2.
Proof.
move => nx nm ne.
by rewrite unlock (nonces_of_term_TExp nx nm ne) big_sepS_union_pers.
Qed.

Lemma all_minted_TExp t1 t2 :
  minted t1 ∧ minted t2 ⊢ minted (TExp t1 t2).
Proof.
rewrite unlock !big_sepS_forall.
iIntros "[H1 H2]" (l) "%l_in".
move: l_in => /nonces_of_term_TExp_subseteq /elem_of_union [?|?].
- by iApply "H1".
- by iApply "H2".
Qed.

Lemma all_minted_TExp_mono k (ν : MSet.mset term) :
  minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗
  minted (TExp k (TMul (SMS.make ν ∅))).
Proof.
iIntros "#mk #mν"; iApply all_minted_TExp; iSplit => //.
iApply all_minted_TMul; rewrite SMS.elements_make_empty_r.
iApply big_sepL_forall; iIntros (? x xν%list_elem_of_lookup_2).
by iApply "mν"; iPureIntro; apply/MSet.elem_of_elements.
Qed.

Lemma minted_dh t k :
  frac_of (log k t) ≠ Frac.zero →
  minted t ⊢ minted k ∧
    □ ∀ y, ⌜y ∈ Frac.vars (frac_of (log k t))⌝ → minted y.
Proof.
move=> nk; iIntros "#m"; iSplit.
  by iApply (subterm_minted with "m"); exact: subterm_log_base.
iIntros "!> %y %yv"; iApply (subterm_minted with "m").
by apply: subterm_log; apply/elem_of_atoms_frac.
Qed.

Lemma minted_nonces_of_term t :
  minted t ⊣⊢ [∗ set] a ∈ nonces_of_term t, minted (TNonce a).
Proof.
rewrite {1}unlock. apply: big_sepS_proper => a a_t.
by rewrite minted_TNonce.
Qed.

Lemma minted_to_list t ts :
  Spec.to_list t = Some ts →
  minted t -∗ [∗ list] t' ∈ ts, minted t'.
Proof.
elim/term_ind': t ts => //=.
  by case=> // [] ts [<-] /=; iIntros "?".
move=> t _ tl IH ts.
case e: (Spec.to_list tl) => [ts'|] // [<-] /=.
rewrite minted_TPair /=; iIntros "[??]"; iFrame.
by iApply IH.
Qed.

Lemma minted_of_list ts :
  minted (Spec.of_list ts) ⊣⊢
  [∗ list] t ∈ ts, minted t.
Proof.
rewrite [Spec.of_list]unlock.
elim: ts => [|t ts IH]; first by rewrite minted_TInt.
by rewrite minted_TPair /= IH bi.persistent_and_sep.
Qed.

Lemma minted_Tag N : ⊢ minted (Tag N).
Proof. by rewrite [Tag]unlock minted_TInt. Qed.

Lemma minted_tag N t : minted (Spec.tag (Tag N) t) ⊣⊢ minted t.
Proof.
rewrite [Spec.tag]unlock minted_TPair; iSplit.
- by iIntros "[_ ?]".
- iIntros "?"; iSplit => //. iApply minted_Tag.
Qed.

Lemma minted_pkey k : minted (Spec.pkey k) ⊣⊢ minted k.
Proof.
by case: k => // - [] //= ?; rewrite !minted_TKey.
Qed.

Lemma minted_aenc k : minted (AEncKey k) ⊣⊢ minted k.
Proof. by rewrite [term_of_aenc_key]unlock minted_TKey. Qed.

Lemma minted_senc k : minted (SEncKey k) ⊣⊢ minted k.
Proof. by rewrite [term_of_senc_key]unlock minted_TKey. Qed.

Lemma minted_sign k : minted (SignKey k) ⊣⊢ minted k.
Proof. by rewrite [term_of_sign_key]unlock minted_TKey. Qed.

End Minted.
