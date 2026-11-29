From mathcomp Require Import ssreflect.
From stdpp Require Import gmap.
From iris.algebra Require Import agree auth gset gmap list excl.
From iris.algebra Require Import functions.
From iris.base_logic.lib Require Import invariants.
From iris.heap_lang Require Import notation proofmode.
From cryptis Require Import lib.
From cryptis.lib Require Import gmeta nown saved_prop size_rec_pred sms.
From cryptis.lib Require Import list_sort fmap poly poly_gcd frac poly_restrict.
From cryptis.core Require Import term minted term_meta.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Class publicGpreS Σ := PublicGPreS {
  #[local] publicGpreS_nonce :: savedPredG Σ nonce;
  #[local] publicGpreS_term  :: savedPredG Σ term;
  #[local] publicGpreS_seal  :: savedPredG Σ (term * term);
  #[local] publicGpreS_meta  :: metaGS Σ;
}.

Class publicGS Σ := PublicGS {
  #[global] public_inG :: publicGpreS Σ;
  public_hash_name  : gname;
  public_aenc_name  : gname;
  public_sign_name  : gname;
  public_senc_name  : gname;
}.

Definition publicΣ : gFunctors :=
  #[savedPredΣ nonce;
    savedPredΣ term;
    savedPredΣ (term * term);
    metaΣ].

#[global] Instance subG_publicGpreS Σ : subG publicΣ Σ → publicGpreS Σ.
Proof. solve_inG. Qed.

Section Helpers.

Implicit Types (μ ν : MSet.mset term).

#[local] Lemma impl_proper_L (PROP : bi) (P : Prop) (φ ψ : PROP) :
  (P → φ ⊣⊢ ψ) → (⌜P⌝ → φ) ⊣⊢ (⌜P⌝ → ψ).
Proof.
move=> E; apply: (anti_symm _); iIntros "H %p";
  [rewrite -(E p)|rewrite (E p)]; by iApply "H".
Qed.

#[local] Lemma mset_split x ν : x ∈ ν → ν = {[+ x +]} ⊎ ν ∖ {[+ x +]}.
Proof.
move=> /MSet.elem_of_count xν; apply: MSet.count_inj => z.
rewrite MSet.count_disj_union MSet.count_difference !MSet.count_singleton.
by case: bool_decide_reflect => [->|_]; lia.
Qed.

#[local] Lemma elem_of_difference_l x μ ν : x ∈ μ ∖ ν → x ∈ μ.
Proof. by move=> /MSet.elem_of_difference h; apply/MSet.elem_of_count; lia. Qed.

#[local] Lemma mset_length_remove x ν :
  x ∈ ν → length (elements (ν ∖ {[+ x +]})) < length (elements ν).
Proof.
move=> xν; rewrite {2}(mset_split xν).
rewrite (Permutation_length (MSet.elements_disj_union _ _)).
by rewrite MSet.elements_singleton /=; lia.
Qed.

#[local] Lemma mset_nonempty ν : ν ≠ ∅ → ∃ x, x ∈ ν.
Proof.
move=> ne; case E: (MSet.car ν) => [|x l].
  by case: ne; apply: MSet.car_inj; rewrite MSet.car_empty; exact: E.
exists x; apply/MSet.elem_of_elements.
by change (x ∈ MSet.car ν); rewrite E; left.
Qed.

#[local] Lemma num_atoms t ν x :
  ν ∈ Poly.car (Frac.num (frac_of t)) → x ∈ ν → negb (is_mod x).
Proof. by move=> νr; apply: (all_vars_frac_of t ν x); left. Qed.

End Helpers.

Section Public.

Context `{!heapGS Σ, !publicGS Σ, !term_metaGS Σ}.
Abbreviation iProp := (iProp Σ).
Abbreviation iPropO := (iPropO Σ).

Abbreviation iPropI := (iPropI Σ).

Definition pnonce a : iProp :=
  ∃ γ P, meta (nonce_loc a) (nroot.@"nonce") γ ∧
         own γ (saved_pred DfracDiscarded P) ∧
         ▷ □ P a.

#[global] Instance Persistent_pnonce a : Persistent (pnonce a).
Proof. apply _. Qed.

Definition exp_pred (t t' : term) : iProp :=
  match t with
  | TNonce a =>
    ∃ γ φ, meta (nonce_loc a) (nroot.@"dh") γ ∧
           own γ (saved_pred DfracDiscarded φ) ∧
           ▷ □ φ t'
  | _ => ▷ False
  end.

Lemma exp_pred_TInv t t' :
  negb (is_mod t) →
  exp_pred (TInv t) t' ⊣⊢ ▷ False.
Proof.
move=> /is_mod_TInv_atom; rewrite /exp_pred.
by case: (TInv t).
Qed.

#[global] Instance exp_pred_persistent t t' :
  Persistent (exp_pred t t').
Proof. by case: t; apply _. Qed.

Definition name_of_functionality F :=
  match F with
  | AENC => public_aenc_name
  | SIGN => public_sign_name
  | SENC => public_senc_name
  end.

Definition seal_pred F N Φ : iProp :=
  nown (name_of_functionality F) N
    (saved_pred DfracDiscarded (fun '(k, t) => Φ k t)).

Definition aenc_pred N (Φ : aenc_key → term → iProp) :=
  seal_pred AENC N (λ k t, ∃ k' : aenc_key, ⌜k = k'⌝ ∗ Φ k' t)%I.

Definition sign_pred N (Φ : sign_key → term → iProp) :=
  seal_pred SIGN N (λ k t, ∃ k' : sign_key, ⌜k = k'⌝ ∗ Φ k' t)%I.

Definition senc_pred N (Φ : senc_key → term → iProp) :=
  seal_pred SENC N (λ k t, ∃ k' : senc_key, ⌜k = k'⌝ ∗ Φ k' t)%I.

Definition seal_pred_token F E :=
  gmeta_token (name_of_functionality F) E.

Lemma seal_pred_token_difference F E1 E2 :
  E1 ⊆ E2 →
  seal_pred_token F E2 ⊣⊢ seal_pred_token F E1 ∗ seal_pred_token F (E2 ∖ E1).
Proof.
move=> sub; rewrite /seal_pred_token; exact: gmeta_token_difference.
Qed.

Lemma seal_pred_token_drop E1 E2 F :
  E1 ⊆ E2 →
  seal_pred_token F E2 -∗
  seal_pred_token F E1.
Proof.
iIntros (sub) "t".
rewrite seal_pred_token_difference //.
by iDestruct "t" as "[t _]".
Qed.

#[global] Instance seal_pred_persistent F N Φ : Persistent (seal_pred F N Φ).
Proof. apply _. Qed.

Lemma seal_pred_agree k t F N Φ1 Φ2 :
  seal_pred F N Φ1 -∗
  seal_pred F N Φ2 -∗
  ▷ (Φ1 k t ≡ Φ2 k t).
Proof.
rewrite /seal_pred. iIntros "#own1 #own2".
iPoseProof (nown_valid_2 with "own1 own2") as "#valid".
iPoseProof (saved_pred_op_validI with "valid") as "[_ #agree]".
by iApply ("agree" $! (k, t)).
Qed.

Lemma seal_pred_set F E (N : namespace) Φ :
  ↑N ⊆ E →
  seal_pred_token F E ==∗
  seal_pred F N Φ ∗
  seal_pred_token F (E ∖ ↑N).
Proof. iIntros (?) "token". by iApply nown_alloc. Qed.

Lemma aenc_pred_set E N Φ :
  ↑N ⊆ E →
  seal_pred_token AENC E ==∗
  aenc_pred N Φ ∗
  seal_pred_token AENC (E ∖ ↑N).
Proof. move=> ?. by iApply seal_pred_set. Qed.

Lemma sign_pred_set E N Φ :
  ↑N ⊆ E →
  seal_pred_token SIGN E ==∗
  sign_pred N Φ ∗
  seal_pred_token SIGN (E ∖ ↑N).
Proof. move=> ?. by iApply seal_pred_set. Qed.

Lemma senc_pred_set E N Φ :
  ↑N ⊆ E →
  seal_pred_token SENC E ==∗
  senc_pred N Φ ∗
  seal_pred_token SENC (E ∖ ↑N).
Proof. move=> ?. by iApply seal_pred_set. Qed.

Definition wf_seal F k t : iProp :=
  ∃ N t' Φ, ⌜t = Spec.tag (Tag N) t'⌝ ∧ seal_pred F N Φ ∧ □ ▷ Φ k t'.

#[global] Instance wf_seal_persistent F k t : Persistent (wf_seal F k t).
Proof. by apply _. Qed.

Lemma wf_seal_elim F k N t Φ :
  wf_seal F k (Spec.tag (Tag N) t) -∗
  seal_pred F N Φ -∗
  □ ▷ Φ k t.
Proof.
iDestruct 1 as (N' t' Φ') "(%t_t' & #HΦ' & #inv)"; iIntros "#HΦ".
case/Spec.tag_inj: t_t' => /Tag_inj <- <-.
iPoseProof (seal_pred_agree k t with "HΦ HΦ'") as "e".
by iIntros "!> !>"; iRewrite "e".
Qed.

Definition hash_pred N (P : term → iProp) : iProp :=
  nown public_hash_name N (saved_pred DfracDiscarded P).

Definition hash_pred_token E :=
  gmeta_token public_hash_name E.

Lemma hash_pred_token_difference E1 E2 :
  E1 ⊆ E2 →
  hash_pred_token E2 ⊣⊢ hash_pred_token E1 ∗ hash_pred_token (E2 ∖ E1).
Proof.
move=> sub; rewrite /hash_pred_token; exact: gmeta_token_difference.
Qed.

Lemma hash_pred_token_drop E1 E2 :
  E1 ⊆ E2 →
  hash_pred_token E2 -∗
  hash_pred_token E1.
Proof.
iIntros (sub) "t".
rewrite hash_pred_token_difference //.
by iDestruct "t" as "[t _]".
Qed.

#[global] Instance hash_pred_persistent N P : Persistent (hash_pred N P).
Proof. apply _. Qed.

Lemma hash_pred_agree t N P₁ P₂ :
  hash_pred N P₁ -∗
  hash_pred N P₂ -∗
  ▷ (P₁ t ≡ P₂ t).
Proof.
rewrite /hash_pred. iIntros "#own1 #own2".
iPoseProof (nown_valid_2 with "own1 own2") as "#valid".
iPoseProof (saved_pred_op_validI with "valid") as "[_ #agree]".
by iApply ("agree" $! t).
Qed.

Lemma hash_pred_set E N P :
  ↑N ⊆ E →
  hash_pred_token E ==∗
  hash_pred N P ∗
  hash_pred_token (E ∖ ↑N).
Proof. iIntros (?) "token". by iApply nown_alloc. Qed.

Definition wf_hash t : iProp :=
  ∃ N t' P, ⌜t = Spec.tag (Tag N) t'⌝ ∧ hash_pred N P ∧ □ ▷ P t'.

#[global] Instance wf_hash_persistent t : Persistent (wf_hash t).
Proof. by apply _. Qed.

Lemma wf_hash_elim N t P :
  wf_hash (Spec.tag (Tag N) t) -∗
  hash_pred N P -∗
  □ ▷ P t.
Proof.
iDestruct 1 as (N' t' P') "(%t_t' & #HP' & #inv)"; iIntros "#HP".
case/Spec.tag_inj: t_t' => /Tag_inj <- <-.
iPoseProof (hash_pred_agree t with "HP HP'") as "e".
by iIntros "!> !>"; iRewrite "e".
Qed.

Inductive decompose (T : gset term) (t : term) : Prop :=
| DInt n of T = ∅ & t = TInt n

| DPair t1 t2 of T = {[t1; t2]} & t = TPair t1 t2

| DKey kt t' of T = {[t']} & t = TKey kt t'

| DSeal k t' of T = {[k; t']} & t = TSeal k t'

| DHash t' of T = {[t']} & t = THash t'.

Lemma decompose_tsize T t t' : decompose T t → t' ∈ T → tsize t' < tsize t.
Proof.
case; try by move =>> -> -> //;
          try move => /elem_of_union [];
          move => /elem_of_singleton ->;
          rewrite [X in _ < X]tsize_eq;
          lia.
Qed.

Lemma decompose_Nmod T t : decompose T t → negb (is_mod t).
Proof. by case => *; subst. Qed.

Lemma decompose_Ngmul T t : decompose T t → negb (is_gmul t).
Proof. by case => *; subst. Qed.

Lemma decompose_Nexp T t : decompose T t → negb (is_exp t).
Proof. by case => *; subst. Qed.

(** ** The DH clause

    A DH term is public base by base.  At every base [k], the denominator
    of the fraction of the logarithm of [t] has public atoms, and every
    monomial [ν] of its numerator is allowed ([allows]): the attacker can
    strip any exponent it knows from [k ^ ν] ([mpow k ν]), and [k ^ ν] is a
    public base, or its last exponent was added by the attacker or by its
    owner, or all its owners agree to publish it.  Neither condition depends
    on the signs of the numerator and the denominator. *)

Definition allows (P : term → iProp) k (ν : MSet.mset term) : iProp :=
  ([∗ list] x ∈ elements ν, □ (P x → P (mpow k (ν ∖ {[+ x +]})))) ∧
  ((⌜ν = ∅⌝ ∧ P k) ∨
   (∃ x, ⌜x ∈ ν⌝ ∧ (P x ∨ exp_pred x (mpow k ν)) ∧
      P (mpow k (ν ∖ {[+ x +]}))) ∨
   (⌜ν ≠ ∅⌝ ∧ [∗ list] x ∈ elements ν, exp_pred x (mpow k ν))).

Definition glogs (P : term → iProp) t : iProp :=
  ∀ k, ([∗ list] y ∈ Poly.vars (Frac.den (frac_of (log k t))), P y) ∧
       ∀ ν, ⌜ν ∈ Poly.car (Frac.num (frac_of (log k t)))⌝ → allows P k ν.

(* A field element is public when the variables of its fraction are, and a
   DH term when its logarithms are ([glogs]). *)
Definition public_pre_aux P t : iProp :=
  minted t ∧ (
   (∃ T, ⌜decompose T t⌝ ∧ [∗ set] t' ∈ T, P t')
   ∨ (⌜is_mod t⌝ ∧ [∗ list] x ∈ Frac.vars (frac_of t), P x)
   ∨ (⌜is_dh t⌝ ∧ □ glogs P t)
   ∨ match t with
     | TNonce a => ◇ pnonce a
     | TKey kt t => ⌜Spec.public_key_type kt⌝
     | THash t => wf_hash t
     | TSeal k t =>
         match func_of_term k with
         | Some F =>
             ⌜Spec.is_seal_key k⌝ ∧
             wf_seal F (Spec.skey k) t ∧
             match Spec.open_key k with
             | Some k' => □ (P k' → P t)
             | None => True
             end
         | None => True
         end
     | _ => False
     end%I
  ).

Lemma public_pre_aux_wf :
  (∀ P1 P2 t,
    (∀ t', tsize t' < tsize t → P1 t' ≡ P2 t') →
    public_pre_aux P1 t ≡ public_pre_aux P2 t).
Proof.
move => P1 P2 {}t HP; rewrite /public_pre_aux.
f_equiv.
f_equiv; last (f_equiv; last f_equiv).
- f_equiv => T; apply: and_proper_L => T_t.
  apply: big_sepS_proper => t' T_t'.
  by move: (decompose_tsize T_t T_t') => ?; eauto.
- apply: and_proper_L => mod_t.
  apply: big_sepL_proper => _ x /(list_elem_of_lookup_2 _ _ _) x_in.
  apply: HP; apply: (tsize_atoms_lt _ _ mod_t).
  exact/elem_of_atoms_frac.
- apply: and_proper_L => D; f_equiv; rewrite /glogs; f_equiv => k; f_equiv.
  + apply: big_sepL_proper => _ y /(list_elem_of_lookup_2 _ _ _) yD.
    have [_ [L _]] := tsize_glogs _ _ D (Frac.den_vars_neq0 _ _ yD).
    exact: HP (L y yD).
  + f_equiv => ν; apply: impl_proper_L => νr.
    have [Lk [_ Ln]] := tsize_glogs _ _ D (Frac.num_car_neq0 _ _ νr).
    have [Lx Ls] := Ln ν νr.
    rewrite /allows; f_equiv.
    * apply: big_sepL_proper => _ x /(list_elem_of_lookup_2 _ _ _).
      move=> /MSet.elem_of_elements xν.
      by f_equiv; f_equiv; apply: HP; [exact: Lx|exact: Ls].
    * f_equiv; first by apply: and_proper_L => _; apply: HP.
      f_equiv.
      f_equiv => x; apply: and_proper_L => xν.
      f_equiv; last by apply: HP; exact: Ls.
      by f_equiv; apply: HP; exact: Lx.
- case: t => // k t in HP *.
  case: func_of_term => // F; f_equiv; f_equiv.
  case e_k: Spec.open_key => [k'|] //=.
  have ? := Spec.open_key_tsize e_k.
  have ?: tsize (TSeal k t) = S (tsize k + tsize t).
    by rewrite tsize_eq.
  f_equiv; f_equiv; apply: HP; lia.
Qed.

Lemma public_pre_aux_persistent P :
  □ (∀ t, P t -∗ <pers> P t) -∗
  ∀ t, public_pre_aux P t -∗ <pers> public_pre_aux P t.
Proof.
iIntros "#wand %t [#m [H | [H | [H | H]]]]"; iSplit => //.
- iDestruct "H" as (T ?) "H"; iLeft; iExists T; iSplit; eauto.
  iAssert ([∗ set] t' ∈ T, <pers> P t')%I as "{H} #H".
  { iApply (big_sepS_impl with "H"); iIntros "!> %t' _".
    by iApply "wand". }
  by iModIntro; iApply (big_sepS_impl with "H"); eauto.
- iDestruct "H" as "(% & H)"; iRight; iLeft.
  iAssert ([∗ list] x ∈ Frac.vars (frac_of t), <pers> P x)%I as "{H} #H".
  { iApply (big_sepL_impl with "H"); iIntros "!> %k %x _".
    by iApply "wand". }
  by iModIntro; iSplit => //; iApply (big_sepL_impl with "H"); eauto.
- iDestruct "H" as "(% & #H)"; iRight; iRight; iLeft.
  by iModIntro; iSplit.
- iRight; iRight; iRight; case: t; by move=> *; iPoseProof "H" as "#H".
Qed.

Definition public_def := size_rec_pred tsize public_pre_aux.
#[local] Definition public_aux : seal (@public_def). Proof. by eexists. Qed.
Definition public := public_aux.(unseal).
#[local] Lemma public_unseal : public = public_def.
Proof. rewrite -public_aux.(seal_eq) //. Qed.

Lemma public_eq t :
  public t ⊣⊢
  minted t ∧ (
      (∃ T, ⌜decompose T t⌝ ∧ [∗ set] t' ∈ T, public t')
     ∨ (⌜is_mod t⌝ ∧ [∗ list] x ∈ Frac.vars (frac_of t), public x)
     ∨ (⌜is_dh t⌝ ∧ □ glogs public t)
     ∨ match t with
       | TNonce a => ◇ pnonce a
       | TKey kt t => ⌜Spec.public_key_type kt⌝
       | THash t => wf_hash t
       | TSeal k t =>
           match func_of_term k with
           | Some F =>
               ⌜Spec.is_seal_key k⌝ ∧
               wf_seal F (Spec.skey k) t ∧
               match Spec.open_key k with
               | Some k' => □ (public k' → public t)
               | None => True
               end
           | None => True
           end
       | _ => False
       end%I
  ).
Proof.
rewrite public_unseal /public_def.
exact: (size_rec_pred_unfold public_pre_aux_wf t).
Qed.

#[global] Instance Persistent_public t : Persistent (public t).
Proof.
rewrite /Persistent public_unseal /public_def; iIntros "H".
iApply (size_rec_pred_persistent with "[] H"); iIntros "!> %P #HP".
by iApply public_pre_aux_persistent.
Qed.

#[global] Instance allows_persistent k (ν : MSet.mset term) :
  Persistent (allows public k ν).
Proof. rewrite /allows; apply _. Qed.

Lemma public_minted t : public t ⊢ minted t.
Proof. by rewrite public_eq; iIntros "[? _]". Qed.

Lemma public_TInt n : public (TInt n) ⊣⊢ True.
Proof.
apply: (anti_symm _); iIntros "_" => //.
rewrite public_eq minted_TInt; iSplit => //.
iLeft; iExists ∅; rewrite big_sepS_empty; iSplit => //.
by iPureIntro; econstructor.
Qed.

Lemma public_TPair t1 t2 : public (TPair t1 t2) ⊣⊢ public t1 ∧ public t2.
Proof.
apply: (anti_symm _); iIntros "#Ht" => //.
- rewrite public_eq minted_TPair.
  iDestruct "Ht" as "([Ht1 Ht2] & publ)".
  iDestruct "publ" as "[publ | [(? & _) | [(? & _) | publ]]]" => //=.
  iDestruct "publ" as (T) "[%dec publ]".
  case: dec => //= {}t1 {}t2 -> [-> ->].
  by rewrite big_sepS_union_pers !big_sepS_singleton.
- iDestruct "Ht" as "[Ht1 Ht2]".
  rewrite [public (TPair t1 t2)]public_eq minted_TPair -!public_minted.
  iSplit; eauto.
  iLeft; iExists _; iSplit.
    iPureIntro; by econstructor.
  by rewrite big_sepS_union_pers !big_sepS_singleton; eauto.
Qed.

Lemma public_TNonce a :
  public (TNonce a) ⊣⊢ ◇ pnonce a ∗ meta (nonce_loc a) (nroot.@"minted") ().
Proof.
apply: (anti_symm _); iIntros "Ht".
- rewrite public_eq; iDestruct "Ht" as "[? Ht]".
  rewrite minted_TNonce. iFrame.
  iDestruct "Ht" as "[publ | [ (? & _) | [ (? & _) | ? ] ]]" => //.
  iDestruct "publ" as (T) "[%dec _]".
  by case: dec.
- rewrite public_eq minted_TNonce /pnonce.
  iDestruct "Ht" as "[Ht ?]". iFrame.
Qed.

Lemma public_mod_atoms t :
  is_mod t -> public t ⊢ [∗ list] t' ∈ atoms t, public t'.
Proof.
move=> mod_t; rewrite public_eq.
iIntros "[_ [publ | [ [_ Hfs] | [ [%dh_t _] | Hstr ]]]]".
- iDestruct "publ" as (T) "[%dec _]".
  by case: (is_mod t) (decompose_Nmod dec) mod_t.
- iApply big_sepL_forall; iIntros (? x xa%list_elem_of_lookup_2).
  by iApply (big_sepL_elem_of with "Hfs"); apply/elem_of_atoms_frac.
- by move: mod_t (is_dh_Nmod dh_t); case: (is_mod t).
- by case: (t) mod_t => // *; iDestruct "Hstr" as "[]".
Qed.

Lemma public_atoms t :
  public t ⊣⊢ minted t ∧ [∗ list] t' ∈ atoms t, public t'.
Proof.
case Emod: (is_mod t); last first.
- have Nm : negb (is_mod t) by rewrite Emod.
  apply: (anti_symm _).
  + iIntros "#p"; iSplit; first by iApply public_minted.
    iApply big_sepL_forall; iIntros (k x Hx).
    by move: (list_elem_of_lookup_2 _ _ _ Hx); rewrite atoms_atom // => ->.
  + iIntros "[_ #H]"; iApply (big_sepL_elem_of with "H").
    exact/atoms_atom.
- have modt : is_mod t by rewrite Emod.
  apply: (anti_symm _).
  + iIntros "#p"; iSplit; first by iApply public_minted.
    by iApply (public_mod_atoms modt with "p").
  + iIntros "[#m #fs]"; rewrite [public t]public_eq; iSplit => //.
    iRight; iLeft; iSplit => //.
    iApply big_sepL_forall; iIntros (? x xv%list_elem_of_lookup_2).
    by iApply (big_sepL_elem_of with "fs"); apply/elem_of_atoms_frac.
Qed.

(** An exponent is public exactly when its atoms are. *)
Lemma public_atoms_iff t :
  public t ⊣⊢ [∗ list] t' ∈ atoms t, public t'.
Proof.
rewrite public_atoms; apply: (anti_symm _); first by iIntros "[_ $]".
iIntros "#H"; iSplit => //; rewrite minted_atoms.
iApply (big_sepL_impl with "H"); iIntros "!> %k %x _ #p".
by iApply public_minted.
Qed.

Lemma public_TInv t : public (TInv t) ⊣⊢ public t.
Proof.
rewrite !public_atoms_iff; apply: (anti_symm _); iIntros "#H";
  iApply big_sepL_forall; iIntros (k x Hx); iApply (big_sepL_elem_of with "H");
  have := list_elem_of_lookup_2 _ _ _ Hx; by rewrite atoms_TInv.
Qed.

Lemma public_TMul0 : ⊢ public (TMul ∅).
Proof.
rewrite public_atoms_iff; iApply big_sepL_forall; iIntros (k x Hx).
move: (list_elem_of_lookup_2 _ _ _ Hx) => /elem_of_atoms_frac.
by rewrite frac_of_TMul_empty => /(Frac.vars_one x).
Qed.

Lemma public_TKey kt t :
  public (TKey kt t) ⊣⊢ public t ∨ minted t ∧ ⌜Spec.public_key_type kt⌝.
Proof.
apply: (anti_symm _).
- rewrite public_eq minted_TKey; iDestruct 1 as "[Ht publ]".
  iDestruct "publ" as "[publ | [(? & _) | [(? & _) | publ]]]" => //.
  + iDestruct "publ" as (T) "[%dec publ]".
    case: dec => //= {}kt {}t -> [-> ->].
    by rewrite big_sepS_singleton; eauto.
  + by eauto.
- iDestruct 1 as "# [publ | [s_t publ]]".
    rewrite [public (TKey _ _)]public_eq minted_TKey -public_minted.
    iSplit => //; iLeft.
    iExists {[t]}; iSplit; first by iPureIntro; econstructor.
    by rewrite big_sepS_singleton.
  rewrite public_eq; iSplit; eauto.
  by rewrite minted_TKey.
Qed.

Lemma public_TSeal k t :
  public (TSeal k t) ⊣⊢
  public k ∧ public t ∨
  minted (TSeal k t) ∧
  match func_of_term k with
  | Some F =>
      ⌜Spec.is_seal_key k⌝ ∧
      wf_seal F (Spec.skey k) t ∧
      match Spec.open_key k with
      | Some k' => □ (public k' → public t)
      | None => True
      end
  | None => True
  end.
Proof.
apply: (anti_symm _).
- rewrite public_eq minted_TSeal.
  iDestruct 1 as "[[Hk Ht] publ]".
  iDestruct "publ" as "[publ | [(? & _) | [(? & _) | publ]]]" => //.
  + iDestruct "publ" as (T) "[%dec ?]".
    case: dec => // {}k {}t -> [-> ->].
    by rewrite big_sepS_union_pers !big_sepS_singleton; iLeft.
  + iRight. iSplit; first by eauto.
    by case: k => // kt k.
- iDestruct 1 as "[#[Hk Ht] | (#Ht & inv)]".
  { rewrite [public (TSeal _ _)]public_eq minted_TSeal.
    rewrite -!public_minted.
    iSplit; eauto; iLeft.
    iExists {[k; t]}; rewrite big_sepS_union_pers !big_sepS_singleton.
    iSplit; eauto; iPureIntro; by econstructor. }
  rewrite [public (TSeal _ _)]public_eq; iSplit => //. by eauto.
Qed.

Lemma public_open k t t' :
  Spec.open k t = Some t' →
  public k -∗
  public t -∗
  public t'.
Proof.
rewrite /Spec.open.
case: t => // k_t t.
rewrite public_TSeal.
case: decide => // k_t_k [<-]. rewrite k_t_k.
iIntros "p_k [[??]|(? & p_t)] //".
case e: func_of_term => [F|].
- iDestruct "p_t" as "(_ & _ & p_t)". by iApply "p_t".
- by case: k_t => // ?? in k_t_k e *.
Qed.

Lemma public_THash t :
  public (THash t) ⊣⊢ public t ∨ minted t ∧ wf_hash t.
Proof.
apply: (anti_symm _).
- rewrite public_eq minted_THash.
  iDestruct 1 as "[Ht [publ | [(? & _) | [(? & _) | publ]]]]" => //; eauto.
  iDestruct "publ" as (T) "[%dec ?]".
  case: dec => //= {}t -> [->].
  by rewrite big_sepS_singleton; eauto.
- iDestruct 1 as "[Ht | [? publ]]".
    rewrite [public (THash _)]public_eq minted_THash -public_minted.
    iSplit => //=; iLeft.
    iExists {[t]}; rewrite big_sepS_singleton; iSplit => //.
    iPureIntro; by econstructor.
  rewrite public_eq; iSplit.
    by rewrite minted_THash.
  by eauto.
Qed.

Lemma public_THashIS N φ t :
  hash_pred N φ -∗
  minted t -∗
  ▷ □ φ t -∗
  public (THash (Spec.tag (Tag N) t)).
Proof.
  iIntros "#Hpred #Hminted #Hφ".
  rewrite public_THash.
  iRight.
  rewrite minted_tag. iSplit => //.
  iExists _, _, _.
  eauto.
Qed.

(** ** Group elements *)

Section Group.

Implicit Types (k : term) (μ ν : MSet.mset term).

(** A term that is not a DH term is its own base, with logarithm [1]. *)
Lemma public_glogs t : public t ⊣⊢ minted t ∧ □ glogs public t.
Proof.
case D: (is_dh t).
- rewrite public_eq; apply: (anti_symm _); last first.
    iIntros "[#m #g]"; iSplit => //; iRight; iRight; iLeft; iSplit => //.
    by rewrite D.
  iIntros "[#m H]"; iSplit => //.
  iDestruct "H" as "[H | [H | [H | H]]]".
  + iDestruct "H" as (T) "[%dec _]".
    move: D (decompose_Nexp dec) (decompose_Ngmul dec).
    by rewrite /is_dh; case: (is_exp t); case: (is_gmul t).
  + iDestruct "H" as "[%mt _]".
    have := @is_dh_Nmod t; rewrite D => /(_ I) nm.
    by move: mt nm; case: (is_mod t).
  + by iDestruct "H" as "[_ $]".
  + by case: t D => //.
- have [tX tG] : negb (is_exp t) ∧ negb (is_gmul t).
    by move: D; rewrite /is_dh; case: (is_exp t); case: (is_gmul t).
  have El k : frac_of (log k t) =
      if bool_decide (t = k) then Frac.one else Frac.zero.
    exact: frac_of_log_atom.
  have N1 : Poly.car (Frac.num (Frac.one : tfrac)) = {[+ ∅ +]}.
    by rewrite Frac.num_one Poly.oneE Poly.car_mono.
  apply: (anti_symm _).
  + iIntros "#p"; iSplit; first by iApply public_minted.
    iIntros "!> %k"; rewrite El.
    case: bool_decide_reflect => [<-|_].
    * iSplit.
        iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
        by move: yv; rewrite Frac.den_one => yv; case: (Poly.vars_one _ yv).
      iIntros (ν) "%νr"; move: νr; rewrite N1 => /SMS.elem_of_singleton ->.
      rewrite /allows MSet.elements_empty; iSplit; first done.
      by iLeft; iSplit.
    * iSplit.
        iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
        by move: yv; rewrite Frac.den_zero => yv; case: (Poly.vars_one _ yv).
      iIntros (ν) "%νr"; move: νr.
      by rewrite Frac.num_zero Poly.car_zero => /SMS.elem_of_count;
        rewrite SMS.count_empty.
  + iIntros "[#m #g]"; iSpecialize ("g" $! t).
    rewrite El bool_decide_eq_true_2 //.
    iDestruct "g" as "[_ g]".
    iDestruct ("g" $! ∅ with "[%]")
      as "[_ [[_ p] | [(%x & %xe & _) | (%ne & _)]]]".
    * by rewrite N1; apply/SMS.elem_of_singleton.
    * done.
    * by case: (MSet.not_elem_of_empty _ xe).
    * by case: ne.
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

Lemma minted_mpow k ν :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗ minted (mpow k ν).
Proof.
move=> νA; iIntros "#mk #mν"; rewrite /mpow.
iApply all_minted_TExp; iSplit => //.
iEval (rewrite minted_atoms); iApply big_sepL_forall.
iIntros (? x xa%list_elem_of_lookup_2); iApply "mν"; iPureIntro.
move: xa; rewrite elem_of_atoms_frac (frac_of_mono νA).
rewrite /Frac.vars Frac.num_of_poly Frac.den_of_poly elem_of_app.
case=> /Poly.elem_of_vars [m [mr xm]]; last first.
  move: mr xm; rewrite Poly.oneE Poly.car_mono => /SMS.elem_of_singleton ->.
  by move=> xm; case: (MSet.not_elem_of_empty _ xm).
by move: mr xm; rewrite Poly.car_mono => /SMS.elem_of_singleton ->.
Qed.

Lemma public_mpow k ν :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  public (mpow k ν) ⊣⊢ minted (mpow k ν) ∧ allows public k ν.
Proof.
move=> kD νA; rewrite public_glogs /glogs.
apply: (anti_symm _).
- iIntros "[#m #g]"; iSplit => //.
  iDestruct ("g" $! k) as "[_ g']"; iApply "g'"; iPureIntro.
  rewrite (frac_of_log_mpow _ kD νA) bool_decide_eq_true_2 //.
  by rewrite Frac.num_of_poly Poly.car_mono; apply/SMS.elem_of_singleton.
- iIntros "[#m #j]"; iSplit => //; iIntros "!> %k'".
  rewrite (frac_of_log_mpow _ kD νA); case: bool_decide_reflect => [<-|_].
  + rewrite Frac.den_of_poly Frac.num_of_poly Poly.car_mono; iSplit.
      iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
      by case: (Poly.vars_one _ yv).
    by iIntros (ν') "%e"; move: e => /SMS.elem_of_singleton ->.
  + iSplit.
      iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
      by move: yv; rewrite Frac.den_zero => yv; case: (Poly.vars_one _ yv).
    iIntros (ν') "%νr"; move: νr.
    by rewrite Frac.num_zero Poly.car_zero => /SMS.elem_of_count;
      rewrite SMS.count_empty.
Qed.

Lemma allows_strip k ν x :
  negb (is_dh k) → (∀ y, y ∈ ν → negb (is_mod y)) → x ∈ ν →
  public x -∗ allows public k ν -∗ allows public k (ν ∖ {[+ x +]}).
Proof.
move=> kD νA xν; iIntros "#px [#s _]".
have νA' y : y ∈ ν ∖ {[+ x +]} → negb (is_mod y).
  by move=> /elem_of_difference_l; exact: νA.
iPoseProof (big_sepL_elem_of _ _ x (proj2 (MSet.elem_of_elements _ _) xν)
  with "s") as "sx".
iPoseProof ("sx" with "px") as "p".
by iEval (rewrite (public_mpow kD νA')) in "p"; iDestruct "p" as "[_ $]".
Qed.

Lemma allows_add k ν y :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) → negb (is_mod y) →
  minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗ public y -∗
  allows public k ν -∗ allows public k ({[+ y +]} ⊎ ν).
Proof.
move=> kD νA ny.
have [n En] : ∃ n, length (elements ν) = n by eexists.
elim/lt_wf_ind: n ν En νA => n IH ν En νA.
iIntros "#mk #mν #py #jν".
have Ey : ({[+ y +]} ⊎ ν) ∖ {[+ y +]} = ν.
  apply: MSet.count_inj => z.
  rewrite MSet.count_difference MSet.count_disj_union MSet.count_singleton; lia.
iAssert (public (mpow k ν)) as "#pν".
{ rewrite (public_mpow kD νA); iSplit => //.
  by iApply (minted_mpow k νA with "mk mν"). }
iSplit; last first.
{ iRight; iLeft; iExists y; rewrite Ey; iSplit.
    by iPureIntro; apply/MSet.elem_of_disj_union; left;
      apply/MSet.elem_of_singleton.
  by iSplit; [iLeft|]. }
iApply big_sepL_forall; iIntros (? x xe%list_elem_of_lookup_2) "!> #px".
move/MSet.elem_of_elements: xe => xe.
case: (decide (x = y)) => [->|xy]; first by rewrite Ey.
have xν : x ∈ ν.
  by case/MSet.elem_of_disj_union: xe => // /MSet.elem_of_singleton.
have E2 : ({[+ y +]} ⊎ ν) ∖ {[+ x +]} = {[+ y +]} ⊎ ν ∖ {[+ x +]}.
  apply: MSet.count_inj => z.
  rewrite !(MSet.count_difference, MSet.count_disj_union, MSet.count_singleton).
  case: (bool_decide_reflect (z = x)) => [->|_]; last lia.
  by rewrite bool_decide_eq_false_2.
rewrite E2.
have hx z : z ∈ ν ∖ {[+ x +]} → negb (is_mod z).
  by move=> /elem_of_difference_l; exact: νA.
iPoseProof (allows_strip kD νA xν with "px jν") as "jx".
have lt : length (elements (ν ∖ {[+ x +]})) < n.
  by rewrite -En; exact: mset_length_remove.
iAssert (□ ∀ z, ⌜z ∈ ν ∖ {[+ x +]}⌝ → minted z)%I as "#mx".
{ iIntros "!> %z %zμ"; iApply "mν"; iPureIntro.
  exact: elem_of_difference_l zμ. }
iPoseProof (IH _ lt _ eq_refl hx with "mk mx py jx") as "j'".
have hyx z : z ∈ {[+ y +]} ⊎ ν ∖ {[+ x +]} → negb (is_mod z).
  by case/MSet.elem_of_disj_union => [/MSet.elem_of_singleton ->|/hx].
rewrite (public_mpow kD hyx); iSplit => //.
iApply (minted_mpow k hyx with "mk").
iIntros "!> %z %zμ".
case/MSet.elem_of_disj_union: zμ => [/MSet.elem_of_singleton ->|zμ].
- by iApply public_minted.
- by iApply "mx".
Qed.

Lemma allows_strips k ν δ :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) → δ ⊆ ν →
  □ (∀ x, ⌜x ∈ δ⌝ → public x) -∗
  allows public k ν -∗ allows public k (ν ∖ δ).
Proof.
move=> kD νA; induction δ as [|x δ IH] using MSet.mset_ind => sub;
  iIntros "#pδ #j".
  have -> : ν ∖ ∅ = ν.
    apply: MSet.count_inj => z.
    by rewrite MSet.count_difference MSet.count_empty; lia.
  done.
have sub' : δ ⊆ ν.
  apply/MSet.subseteq_count => z; move/MSet.subseteq_count: sub => /(_ z).
  rewrite MSet.count_disj_union; lia.
iPoseProof (IH sub' with "[] j") as "j'".
{ iIntros "!> %z %zδ"; iApply "pδ"; iPureIntro.
  by apply/MSet.elem_of_disj_union; right. }
have hδ z : z ∈ ν ∖ δ → negb (is_mod z).
  by move=> /elem_of_difference_l; exact: νA.
have xνδ : x ∈ ν ∖ δ.
  apply/MSet.elem_of_difference; move/MSet.subseteq_count: sub => /(_ x).
  rewrite MSet.count_disj_union MSet.count_singleton.
  by rewrite bool_decide_eq_true_2 //; lia.
have -> : ν ∖ ({[+ x +]} ⊎ δ) = (ν ∖ δ) ∖ {[+ x +]}.
  apply: MSet.count_inj => z.
  by rewrite !MSet.count_difference MSet.count_disj_union; lia.
iApply (allows_strip kD hδ xνδ with "[] j'").
iApply "pδ"; iPureIntro.
by apply/MSet.elem_of_disj_union; left; apply/MSet.elem_of_singleton.
Qed.

Lemma allows_adds k ν β :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  (∀ x, x ∈ β → negb (is_mod x)) →
  minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗
  □ (∀ x, ⌜x ∈ β⌝ → public x) -∗
  allows public k ν -∗ allows public k (β ⊎ ν).
Proof.
move=> kD νA; induction β as [|y β IH] using MSet.mset_ind => βA;
  iIntros "#mk #mν #pβ #j".
  have -> : ∅ ⊎ ν = ν.
    apply: MSet.count_inj => z.
    by rewrite MSet.count_disj_union MSet.count_empty.
  done.
have βA' x : x ∈ β → negb (is_mod x).
  by move=> xβ; apply: βA; apply/MSet.elem_of_disj_union; right.
iPoseProof (IH βA' with "mk mν [] j") as "j'".
{ iIntros "!> %x %xβ"; iApply "pβ"; iPureIntro.
  by apply/MSet.elem_of_disj_union; right. }
have -> : ({[+ y +]} ⊎ β) ⊎ ν = {[+ y +]} ⊎ (β ⊎ ν).
  by apply: MSet.count_inj => z; rewrite !MSet.count_disj_union; lia.
have βνA x : x ∈ β ⊎ ν → negb (is_mod x).
  by case/MSet.elem_of_disj_union => [/βA'|/νA].
have ny : negb (is_mod y).
  apply: βA; apply/MSet.elem_of_disj_union; left.
  exact/MSet.elem_of_singleton.
iApply (allows_add kD βνA ny with "mk [] [] j'").
- iIntros "!> %x %xβν"; case/MSet.elem_of_disj_union: xβν => [xβ|xν].
  + iApply public_minted; iApply "pβ"; iPureIntro.
    by apply/MSet.elem_of_disj_union; right.
  + by iApply "mν".
- iApply "pβ"; iPureIntro.
  by apply/MSet.elem_of_disj_union; left; apply/MSet.elem_of_singleton.
Qed.

Lemma allows_shift k μ ν (A : list term) :
  negb (is_dh k) →
  (∀ x, x ∈ μ → negb (is_mod x)) → (∀ x, x ∈ ν → negb (is_mod x)) →
  PolyRestrict.secret_part (λ y, bool_decide (y ∈ A)) μ =
  PolyRestrict.secret_part (λ y, bool_decide (y ∈ A)) ν →
  □ (∀ y, ⌜y ∈ A⌝ → public y) -∗
  minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗
  allows public k μ -∗ allows public k ν.
Proof.
move=> kD μA νA es; iIntros "#pA #mk #mν #j".
have inA z : MSet.count z μ ≠ MSet.count z ν → z ∈ A.
  move=> ne; case: (decide (z ∈ A)) => // zA; case: ne.
  have := f_equal (MSet.count z) es.
  by rewrite !PolyRestrict.count_secret_part bool_decide_eq_false_2.
have sub : μ ∖ ν ⊆ μ.
  by apply/MSet.subseteq_count => z; rewrite MSet.count_difference; lia.
iPoseProof (allows_strips kD μA sub with "[] j") as "j1".
{ iIntros "!> %x %xδ"; iApply "pA"; iPureIntro; apply: inA.
  by move: xδ => /MSet.elem_of_difference; lia. }
have Eν : ν = ν ∖ μ ⊎ μ ∖ (μ ∖ ν).
  apply: MSet.count_inj => z.
  by rewrite MSet.count_disj_union !MSet.count_difference; lia.
have μδA x : x ∈ μ ∖ (μ ∖ ν) → negb (is_mod x).
  by move=> /elem_of_difference_l; exact: μA.
have βA x : x ∈ ν ∖ μ → negb (is_mod x).
  by move=> /elem_of_difference_l; exact: νA.
iEval (rewrite Eν).
iApply (allows_adds kD μδA βA with "mk [] [] j1").
- iIntros "!> %x %xμδ"; iApply "mν"; iPureIntro.
  move: xμδ => /MSet.elem_of_difference; rewrite !MSet.count_difference => ?.
  by apply/MSet.elem_of_count; lia.
- iIntros "!> %x %xβ"; iApply "pA"; iPureIntro; apply: inA.
  by move: xβ => /MSet.elem_of_difference; lia.
Qed.

#[local] Lemma glogs_TGInv P t : glogs P (TGInv t) ⊣⊢ glogs P t.
Proof.
rewrite /glogs; f_equiv => k.
rewrite frac_of_log_TGInv Frac.den_opp Frac.num_opp Poly.car_opp.
f_equiv; f_equiv => ν; f_equiv; f_equiv.
by rewrite !SMS.elem_of_count SMS.count_inv; lia.
Qed.

Lemma public_TGInv t : public (TGInv t) ⊣⊢ public t.
Proof. by rewrite !public_glogs minted_TGInv glogs_TGInv. Qed.

Lemma public_TGMul2 t1 t2 :
  public t1 -∗ public t2 -∗ public (TGMul {[+ t1; t2 +]}).
Proof.
iIntros "#p1 #p2".
iAssert (minted (TGMul {[+ t1; t2 +]})) as "#m".
{ by iApply all_minted_TGMul2; iSplit; iApply public_minted. }
rewrite [public (TGMul _)]public_glogs; iSplit => //.
iEval (rewrite public_glogs) in "p1"; iDestruct "p1" as "[_ #g1]".
iEval (rewrite public_glogs) in "p2"; iDestruct "p2" as "[_ #g2]".
iIntros "!> %k".
set t := TGMul {[+ t1; t2 +]}.
set r1 := frac_of (log k t1); set r2 := frac_of (log k t2).
have Er : frac_of (log k t) = Frac.add r1 r2.
  by rewrite /t log_TGMul2 frac_of_TSum2.
iDestruct ("g1" $! k) as "[d1 n1]"; iDestruct ("g2" $! k) as "[d2 n2]".
set A := Poly.vars (Frac.den r1) ++ Poly.vars (Frac.den r2).
iAssert (□ ∀ y, ⌜y ∈ A⌝ → public y)%I as "#pA".
{ iIntros "!> %y %yA"; case/elem_of_app: yA => yA.
  - by iApply (big_sepL_elem_of with "d1").
  - by iApply (big_sepL_elem_of with "d2"). }
iSplit.
  iApply big_sepL_forall; iIntros (? y yD%list_elem_of_lookup_2).
  iApply "pA"; iPureIntro; move: yD; rewrite Er => yD.
  by case: (Frac.vars_den_add _ _ _ yD) => ?; apply/elem_of_app; [left|right].
iIntros (ν) "%νr".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
iPoseProof (minted_dh nr with "m") as "[mk #mv]".
set pub := λ y, bool_decide (y ∈ A).
have opub D : (∀ y, y ∈ Poly.vars D → y ∈ A) → PolyRestrict.over_pub pub D.
  move=> h; apply: PolyRestrict.over_pub_vars => y /h yA.
  exact: bool_decide_pack.
have res : PolyRestrict.restrict pub (PolyRestrict.secret_part pub ν)
             (Frac.num (Frac.add r1 r2)) ≠ Poly.zero.
  by rewrite -Er; apply/PolyRestrict.restrict_neq0; exists ν.
have o1 : PolyRestrict.over_pub pub (Frac.den r1).
  by apply: opub => y yD; apply/elem_of_app; left.
have o2 : PolyRestrict.over_pub pub (Frac.den r2).
  by apply: opub => y yD; apply/elem_of_app; right.
have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
iAssert (□ ∀ x, ⌜x ∈ ν⌝ → minted x)%I as "#mν".
{ iIntros "!> %x %xν"; iApply "mv"; iPureIntro.
  rewrite /Frac.vars elem_of_app; left.
  by apply/Poly.elem_of_vars; exists ν. }
case: (PolyRestrict.restrict_add_frac _ _ _ _ o1 o2 res)
  => /PolyRestrict.restrict_neq0 [μ [μN eμ]].
- have μA x : x ∈ μ → negb (is_mod x) by exact: num_atoms μN.
  iApply (allows_shift kD μA νA eμ with "pA mk mν").
  by iApply "n1".
- have μA x : x ∈ μ → negb (is_mod x) by exact: num_atoms μN.
  iApply (allows_shift kD μA νA eμ with "pA mk mν").
  by iApply "n2".
Qed.

Lemma public_TExp t1 t2 :
  public t1 -∗ public t2 -∗ public (TExp t1 t2).
Proof.
iIntros "#p1 #p2".
iAssert (minted (TExp t1 t2)) as "#m".
{ by iApply all_minted_TExp; iSplit; iApply public_minted. }
iAssert (public t2) as "#a2"; first done.
iEval (rewrite public_atoms_iff) in "a2".
rewrite [public (TExp _ _)]public_glogs; iSplit => //.
iEval (rewrite public_glogs) in "p1"; iDestruct "p1" as "[_ #g1]".
iIntros "!> %k".
set t := TExp t1 t2.
set r1 := frac_of (log k t1); set ε := frac_of t2.
have Er : frac_of (log k t) = Frac.mul r1 ε by rewrite /t frac_of_log_TExp.
iDestruct ("g1" $! k) as "[d1 n1]".
set A := Poly.vars (Frac.den r1) ++ Frac.vars ε.
iAssert (□ ∀ y, ⌜y ∈ A⌝ → public y)%I as "#pA".
{ iIntros "!> %y %yA"; case/elem_of_app: yA => yA.
  - by iApply (big_sepL_elem_of with "d1").
  - iApply (big_sepL_elem_of with "a2").
    by apply/elem_of_atoms_frac. }
iSplit.
  iApply big_sepL_forall; iIntros (? y yD%list_elem_of_lookup_2).
  iApply "pA"; iPureIntro; move: yD; rewrite Er => yD.
  case: (Frac.vars_den_mul _ _ _ yD) => ?; apply/elem_of_app;
    [left|right] => //.
  by rewrite /Frac.vars; apply/elem_of_app; right.
iIntros (ν) "%νr".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
iPoseProof (minted_dh nr with "m") as "[mk #mv]".
set pub := λ y, bool_decide (y ∈ A).
have opub D : (∀ y, y ∈ Poly.vars D → y ∈ A) → PolyRestrict.over_pub pub D.
  move=> h; apply: PolyRestrict.over_pub_vars => y /h yA.
  exact: bool_decide_pack.
have res : PolyRestrict.restrict pub (PolyRestrict.secret_part pub ν)
             (Frac.num (Frac.mul r1 ε)) ≠ Poly.zero.
  by rewrite -Er; apply/PolyRestrict.restrict_neq0; exists ν.
have o1 : PolyRestrict.over_pub pub (Frac.den r1).
  by apply: opub => y yD; apply/elem_of_app; left.
have on : PolyRestrict.over_pub pub (Frac.num ε).
  apply: opub => y yD; apply/elem_of_app; right.
  by rewrite /Frac.vars; apply/elem_of_app; left.
have od : PolyRestrict.over_pub pub (Frac.den ε).
  apply: opub => y yD; apply/elem_of_app; right.
  by rewrite /Frac.vars; apply/elem_of_app; right.
have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
iAssert (□ ∀ x, ⌜x ∈ ν⌝ → minted x)%I as "#mν".
{ iIntros "!> %x %xν"; iApply "mv"; iPureIntro.
  rewrite /Frac.vars elem_of_app; left.
  by apply/Poly.elem_of_vars; exists ν. }
move: (PolyRestrict.restrict_mul_frac _ _ _ _ o1 on od res).
move=> /PolyRestrict.restrict_neq0 [μ [μN eμ]].
have μA x : x ∈ μ → negb (is_mod x) by exact: num_atoms μN.
iApply (allows_shift kD μA νA eμ with "pA mk mν").
by iApply "n1".
Qed.

Lemma public_TGMul0 : ⊢ public (TGMul ∅).
Proof.
rewrite public_glogs; iSplit.
  by iApply all_minted_TGMul; rewrite SMS.elements_empty.
iIntros "!> %k"; rewrite frac_of_log_TGMul Frac.ssum_empty; iSplit.
  iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
  by move: yv; rewrite Frac.den_zero => yv; case: (Poly.vars_one _ yv).
iIntros (ν) "%νr"; move: νr.
by rewrite Frac.num_zero Poly.car_zero => /SMS.elem_of_count;
  rewrite SMS.count_empty.
Qed.

Lemma False_public t : minted t -∗ ▷ False -∗ public t.
Proof.
elim/term_lt_ind: t => t IH; iIntros "#m #contra".
case D: (is_dh t).
  have Dt : is_dh t by rewrite D.
  rewrite public_glogs; iSplit => //; iIntros "!> %k".
  iSplit.
    iApply big_sepL_forall; iIntros (? y yD%list_elem_of_lookup_2).
    have nr := Frac.den_vars_neq0 _ _ yD.
    have [_ [L _]] := tsize_glogs _ _ Dt nr.
    iPoseProof (minted_dh nr with "m") as "[_ mv]".
    iApply (IH _ (L y yD) with "[] contra"); iApply "mv"; iPureIntro.
    by rewrite /Frac.vars elem_of_app; right.
  iIntros (ν) "%νr".
  have nr := Frac.num_car_neq0 _ _ νr.
  have [Lk [_ Ln]] := tsize_glogs _ _ Dt nr; have [Lx Ls] := Ln ν νr.
  have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
  iPoseProof (minted_dh nr with "m") as "[mk #mv]".
  iAssert (□ ∀ x, ⌜x ∈ ν⌝ → minted x)%I as "#mν".
  { iIntros "!> %x %xν"; iApply "mv"; iPureIntro.
    rewrite /Frac.vars elem_of_app; left.
    by apply/Poly.elem_of_vars; exists ν. }
  iAssert (□ ∀ x, ⌜x ∈ ν⌝ → public (mpow k (ν ∖ {[+ x +]})))%I as "#ps".
  { iIntros "!> %x %xν".
    have hx z : z ∈ ν ∖ {[+ x +]} → negb (is_mod z).
      by move=> /elem_of_difference_l; exact: νA.
    iApply (IH _ (Ls x xν) with "[] contra").
    iApply (minted_mpow k hx with "mk").
    iIntros "!> %z %zμ"; iApply "mν"; iPureIntro.
    exact: elem_of_difference_l zμ. }
  iSplit.
    iApply big_sepL_forall; iIntros (? x xν%list_elem_of_lookup_2) "!> _".
    by iApply "ps"; iPureIntro; apply/MSet.elem_of_elements.
  case: (decide (ν = ∅)) => [->|ne].
    by iLeft; iSplit => //; iApply (IH _ Lk with "mk contra").
  have [x xν] := mset_nonempty ne.
  iRight; iLeft; iExists x; iSplit => //; iSplit; last by iApply "ps".
  by iLeft; iApply (IH _ (Lx x xν) with "[] contra"); iApply "mν".
case M: (is_mod t).
  have mt : is_mod t by rewrite M.
  rewrite public_eq; iSplit => //; iRight; iLeft; iSplit => //.
  iApply big_sepL_forall; iIntros (? x x_t%list_elem_of_lookup_2).
  have xa : x ∈ atoms t by apply/elem_of_atoms_frac.
  iApply (IH _ (tsize_atoms_lt _ _ mt xa) with "[] contra").
  iEval (rewrite minted_atoms) in "m".
  by iApply (big_sepL_elem_of with "m").
rewrite public_eq; iSplit => //.
case: t IH D M => [n|t1 t2|a|kt t|k t|t|pt wf nf] IH D M.
- iLeft; iExists ∅; iSplit; first by iPureIntro; econstructor.
  by rewrite big_sepS_empty.
- iEval (rewrite minted_TPair) in "m"; iDestruct "m" as "[m1 m2]".
  iLeft; iExists {[t1; t2]}; iSplit; first by iPureIntro; econstructor.
  rewrite big_sepS_union_pers !big_sepS_singleton; iSplit.
  + iApply (IH with "m1 contra"); rewrite [tsize (TPair _ _)]tsize_eq; lia.
  + iApply (IH with "m2 contra"); rewrite [tsize (TPair _ _)]tsize_eq; lia.
- by iRight; iRight; iRight; rewrite /bi_except_0; iLeft.
- iEval (rewrite minted_TKey) in "m".
  iLeft; iExists {[t]}; iSplit; first by iPureIntro; econstructor.
  rewrite big_sepS_singleton.
  iApply (IH with "m contra"); rewrite [tsize (TKey _ _)]tsize_eq; lia.
- iEval (rewrite minted_TSeal) in "m"; iDestruct "m" as "[m1 m2]".
  iLeft; iExists {[k; t]}; iSplit; first by iPureIntro; econstructor.
  rewrite big_sepS_union_pers !big_sepS_singleton; iSplit.
  + iApply (IH with "m1 contra"); rewrite [tsize (TSeal _ _)]tsize_eq; lia.
  + iApply (IH with "m2 contra"); rewrite [tsize (TSeal _ _)]tsize_eq; lia.
- iEval (rewrite minted_THash) in "m".
  iLeft; iExists {[t]}; iSplit; first by iPureIntro; econstructor.
  rewrite big_sepS_singleton.
  iApply (IH with "m contra"); rewrite [tsize (THash _)]tsize_eq; lia.
- have := nf; rewrite /is_non_free PreTerm.is_dh_exp_gmul.
  by move: D M; rewrite /is_dh /= => -> -> [].
Qed.

Lemma except_0_public t : minted t -∗ ◇ public t -∗ public t.
Proof.
rewrite /bi_except_0.
by iIntros "#m #[contra|?]"; eauto; iApply False_public.
Qed.

Lemma public_TExp_iff t1 t2 :
  negb (is_exp t1) → negb (is_gmul t1) → negb (is_mod t2) →
  public (TExp t1 t2) ⊣⊢
  minted t1 ∧ minted t2 ∧ (public t2 ∨ exp_pred t2 (TExp t1 t2)) ∧
  □ (public t2 → public t1).
Proof.
move=> Ne Ng Nm.
have kD : negb (is_dh t1).
  by rewrite /is_dh; move: Ne Ng; case: (is_exp t1); case: (is_gmul t1).
have hX y : y ∈ ({[+ t2 +]} : MSet.mset term) → negb (is_mod y).
  by move=> /MSet.elem_of_singleton ->.
have E : TExp t1 t2 = mpow t1 {[+ t2 +]} := mpow_atom t1 Nm.
have Ex : ({[+ t2 +]} : MSet.mset term) ∖ {[+ t2 +]} = ∅.
  apply: MSet.count_inj => z.
  by rewrite MSet.count_difference MSet.count_empty; lia.
have ne : ({[+ t2 +]} : MSet.mset term) ≠ ∅.
  move=> e; case: (MSet.not_elem_of_empty t2); rewrite -e.
  exact/MSet.elem_of_singleton.
have nz2 : frac_of t2 ≠ Frac.zero := atom_frac_neq0 Nm.
rewrite E (public_mpow kD hX) -E (minted_TExp Ne Ng nz2).
rewrite /allows MSet.elements_singleton big_sepL_singleton Ex mpow_empty -E.
apply: (anti_symm _).
- iIntros "[[m1 m2] [#s [[%e _] | [(%y & %yx & #j & #p) | (_ & #c)]]]]".
  + by case: ne.
  + move/MSet.elem_of_singleton: yx => ->.
    by iFrame "m1 m2 j s".
  + rewrite big_sepL_singleton.
    by iFrame "m1 m2 s"; iRight.
- iIntros "(m1 & m2 & #j & #s)"; iSplit; first by iSplit.
  iSplit; first done.
  iDestruct "j" as "[j|j]".
  + iRight; iLeft; iExists t2; iSplit.
      by iPureIntro; apply/MSet.elem_of_singleton.
    rewrite Ex mpow_empty.
    by iSplit; [iLeft|iApply "s"].
  + iRight; iRight; iSplit; first done.
    by rewrite big_sepL_singleton.
Qed.

Lemma allows_inv k ν X :
  negb (is_dh k) → (∀ x, x ∈ ν → negb (is_mod x)) →
  X ⊆ ν → X ≠ ∅ →
  allows public k ν -∗
  ∃ x, ⌜x ∈ X⌝ ∧
    (public x ∨ ∃ μ, ⌜X ⊆ μ⌝ ∧ ⌜μ ⊆ ν⌝ ∧ exp_pred x (mpow k μ)).
Proof.
move=> kD.
have [n En] : ∃ n, length (elements ν) = n by eexists.
elim/lt_wf_ind: n ν En => n IH ν En νA sub nX.
have refl : ν ⊆ ν by apply/MSet.subseteq_count.
iIntros "[_ [[%e _] | [(%y & %yν & #j & #p) | (_ & #all)]]]".
- exfalso; apply: nX; apply: MSet.count_inj => z.
  by move/MSet.subseteq_count: sub => /(_ z); rewrite e MSet.count_empty; lia.
- case: (decide (y ∈ X)) => [yX|yX].
    iExists y; iSplit => //; iDestruct "j" as "[j|j]"; first by iLeft.
    by iRight; iExists ν; do 2!(iSplit => //).
  have hy z : z ∈ ν ∖ {[+ y +]} → negb (is_mod z).
    by move=> /elem_of_difference_l; exact: νA.
  have sub' : X ⊆ ν ∖ {[+ y +]}.
    apply/MSet.subseteq_count => z; move/MSet.subseteq_count: sub => /(_ z).
    rewrite MSet.count_difference MSet.count_singleton.
    case: bool_decide_reflect => [->|_]; last lia.
    have : MSet.count y X = 0.
      case E: (MSet.count y X) => //; case: yX.
      by apply/MSet.elem_of_count; lia.
    lia.
  iEval (rewrite (public_mpow kD hy)) in "p"; iDestruct "p" as "[_ p]".
  have lt : length (elements (ν ∖ {[+ y +]})) < n.
    by rewrite -En; exact: mset_length_remove.
  iDestruct (IH _ lt _ eq_refl hy sub' nX with "p")
    as (x) "[%xX [px | (%μ & %Xμ & %μν & c)]]".
    by iExists x; iSplit => //; iLeft.
  iExists x; iSplit => //; iRight; iExists μ; do 2!(iSplit => //).
  iPureIntro; apply/MSet.subseteq_count => z.
  move/MSet.subseteq_count: μν => /(_ z); rewrite MSet.count_difference; lia.
- have [x xX] := mset_nonempty nX.
  iExists x; iSplit => //; iRight; iExists ν; do 2!(iSplit => //).
  iApply (big_sepL_elem_of with "all"); apply/MSet.elem_of_elements.
  apply/MSet.elem_of_count; move/MSet.subseteq_count: sub => /(_ x).
  by have := proj1 (MSet.elem_of_count x X) xX; lia.
Qed.

Lemma public_inv t k ν X :
  ν ∈ Poly.car (Frac.num (frac_of (log k t))) → X ⊆ ν → X ≠ ∅ →
  public t -∗
  ∃ x, ⌜x ∈ X⌝ ∧
    (public x ∨ ∃ μ, ⌜X ⊆ μ⌝ ∧ ⌜μ ⊆ ν⌝ ∧ exp_pred x (mpow k μ)).
Proof.
move=> νr sub nX; iIntros "#p".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
iEval (rewrite public_glogs) in "p"; iDestruct "p" as "[_ #g]".
iDestruct ("g" $! k) as "[_ g']".
by iApply (allows_inv kD νA sub nX); iApply "g'".
Qed.

Lemma public_monomial t k ν :
  ν ∈ Poly.car (Frac.num (frac_of (log k t))) →
  public t ⊢ public (mpow k ν).
Proof.
move=> νr; iIntros "#p".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
iPoseProof (public_minted with "p") as "m".
iPoseProof (minted_dh nr with "m") as "[mk #mv]".
rewrite (public_mpow kD νA); iSplit.
  iApply (minted_mpow k νA with "mk"); iIntros "!> %x %xν".
  iApply "mv"; iPureIntro; rewrite /Frac.vars elem_of_app; left.
  by apply/Poly.elem_of_vars; exists ν.
iEval (rewrite public_glogs) in "p"; iDestruct "p" as "[_ #g]".
by iDestruct ("g" $! k) as "[_ g']"; iApply "g'".
Qed.

Lemma public_TGMul_make (P N : MSet.mset term) :
  □ (∀ t, ⌜t ∈ P ∨ t ∈ N⌝ → public t) -∗ public (TGMul (SMS.make P N)).
Proof.
induction P as [|x P IH] using MSet.mset_ind.
  induction N as [|y N IHN] using MSet.mset_ind; iIntros "#H".
    have -> : SMS.make (∅ : MSet.mset term) ∅ = ∅.
      apply: SMS.count_inj => z.
      by rewrite SMS.count_make ?SMS.count_empty !MSet.count_empty.
    by iApply public_TGMul0.
  have -> : SMS.make ∅ ({[+ y +]} ⊎ N) = SMS.inv {[+ y +]} ⊎ SMS.make ∅ N.
    apply: SMS.count_inj => z.
    rewrite SMS.count_disj_union SMS.count_inv SMS.count_singleton.
    rewrite !SMS.count_make MSet.count_disj_union MSet.count_singleton.
    by rewrite !MSet.count_empty; case: bool_decide => /=; lia.
  rewrite TGMul_disj_union; iApply public_TGMul2.
    rewrite (_ : TGMul (SMS.inv {[+ y +]}) = TGInv y) // public_TGInv.
    iApply "H"; iPureIntro; right.
    by apply/MSet.elem_of_disj_union; left; apply/MSet.elem_of_singleton.
  iApply IHN; iIntros "!> %t [%tE|%tN]".
    by case: (MSet.not_elem_of_empty _ tE).
  by iApply "H"; iPureIntro; right; apply/MSet.elem_of_disj_union; right.
iIntros "#H".
have -> : SMS.make ({[+ x +]} ⊎ P) N = {[+ x +]} ⊎ SMS.make P N.
  apply: SMS.count_inj => z.
  rewrite SMS.count_disj_union SMS.count_singleton !SMS.count_make.
  rewrite MSet.count_disj_union MSet.count_singleton.
  by case: bool_decide => /=; lia.
rewrite TGMul_disj_union TGMul_singleton; iApply public_TGMul2.
  iApply "H"; iPureIntro; left.
  by apply/MSet.elem_of_disj_union; left; apply/MSet.elem_of_singleton.
iApply IH; iIntros "!> %t [%tP|%tN]"; iApply "H"; iPureIntro.
  by left; apply/MSet.elem_of_disj_union; right.
by right.
Qed.

Lemma public_TGMul s :
  □ (∀ t, ⌜t ∈ s⌝ → public t) -∗ public (TGMul s).
Proof.
rewrite -{2}(SMS.make_pos_neg s); iIntros "#H".
iApply public_TGMul_make; iIntros "!> %t [%tp|%tn]"; iApply "H"; iPureIntro.
- exact: SMS.elem_of_pos.
- exact: SMS.elem_of_neg.
Qed.

Lemma public_exp_inv_gen X t1 t2 :
  t1 ∈ X →
  X ⊆ SMS.pos (exps t2) →
  public t2 -∗
  ∃ t, ⌜t ∈ X⌝ ∧ (
    public t ∨
    ∃ t3, ⌜base t3 = base t2⌝ ∧ ⌜X ⊆ SMS.pos (exps t3)⌝ ∧
      exp_pred t t3).
Proof.
move=> t1X Xt2; iIntros "#p".
have t1t2 := MSet.elem_of_subseteq _ _ _ Xt2 t1X.
have xt2 := is_exp_of_exps (SMS.elem_of_pos _ _ t1t2).
have [n [en En]] := exp_log xt2.
have Xn : X ⊆ n by rewrite -En.
have nX : X ≠ ∅.
  by move=> e; case: (MSet.not_elem_of_empty t1); rewrite -e.
have νr : n ∈ Poly.car (Frac.num (frac_of (log (base t2) t2))).
  by rewrite en Poly.car_mono; apply/SMS.elem_of_singleton.
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
iDestruct (public_inv νr Xn nX with "p")
  as (x) "[%xX [#px | (%μ & %Xμ & %μn & #c)]]".
  by iExists x; iSplit => //; iLeft.
have μA y : y ∈ μ → negb (is_mod y).
  move=> yμ; apply: (num_atoms νr).
  exact: MSet.elem_of_subseteq _ _ _ μn yμ.
iExists x; iSplit => //; iRight; iExists (mpow (base t2) μ).
iSplit; first by iPureIntro; rewrite (base_mpow kD μA).
by iSplit => //; iPureIntro; rewrite (pos_exps_mpow kD μA).
Qed.

Lemma public_gfactors t :
  public t ⊣⊢ minted t ∧ [∗ list] t' ∈ elements (gfactors t), public t'.
Proof.
apply: (anti_symm _); last first.
  iIntros "[#m #fs]"; have E := gfactorsK t; iEval (rewrite -E).
  iApply public_TGMul; iIntros "!> %u %ut".
  by iApply (big_sepL_elem_of with "fs"); apply/SMS.elem_of_elements.
iIntros "#p"; iSplit; first by iApply public_minted.
iApply big_sepL_forall; iIntros (i u Hu).
have ut : u ∈ gfactors t.
  by apply/SMS.elem_of_elements; exact: list_elem_of_lookup_2 _ _ _ Hu.
have [k [ν [νr Eu]]] := elem_of_gfactors_log ut.
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
have [kX kG] := log_neq0_base nr.
have νA x : x ∈ ν → negb (is_mod x) by exact: num_atoms νr.
pose proof (Frac.den_neq0 (frac_of (log k t))) as nD.
have [K [Kν [en eD]]] := Frac.make_mono_canon ν _ nD (Frac.den_first_neg _).
set r' := Frac.make (Poly.mono ν) (Frac.den (frac_of (log k t))) in en eD Eu.
have A : Frac.all_vars (λ x, negb (is_mod x)) r'.
  exact: Frac.all_vars_make_mono _ _ _ νr (all_vars_frac_of (log k t)).
have El k' : frac_of (log k' u) =
    if bool_decide (k = k') then r' else Frac.zero.
  rewrite Eu frac_of_log_TExp (frac_of_TFrac _ A) frac_of_log_atom //.
  case: bool_decide; first exact: (left_id Frac.one Frac.mul).
  exact: Frac.mul_zero_l.
iPoseProof (public_minted with "p") as "#m".
iAssert (public t) as "#p'"; first done.
iEval (rewrite public_glogs) in "p'"; iDestruct "p'" as "[_ #g]".
iDestruct ("g" $! k) as "[#d #n]".
iEval (rewrite (public_glogs u)); iSplit.
  iEval (rewrite minted_gfactors) in "m".
  by iApply (big_sepL_elem_of with "m"); apply/SMS.elem_of_elements.
iIntros "!> %k'"; rewrite El.
case: bool_decide_reflect => [<-|_]; last first.
  iSplit.
    iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
    by move: yv; rewrite Frac.den_zero => yv; case: (Poly.vars_one _ yv).
  iIntros (ν') "%νr'"; move: νr'.
  by rewrite Frac.num_zero Poly.car_zero => /SMS.elem_of_count;
    rewrite SMS.count_empty.
iSplit.
  iApply big_sepL_forall; iIntros (? y yv%list_elem_of_lookup_2).
  iApply (big_sepL_elem_of with "d").
  by rewrite -eD; apply: PolyGcd.vars_divisor => //; exact: PolyGcd.mono_neq0.
iIntros (ν') "%νr'"; move: νr'; rewrite en Poly.car_mono.
move=> /SMS.elem_of_singleton ->.
iApply (allows_strips kD νA Kν with "[] [n]").
  iIntros "!> %x %xK"; iApply (big_sepL_elem_of with "d").
  rewrite -eD (comm Poly.mul); apply: PolyGcd.vars_divisor.
    exact: Frac.den_neq0.
  apply/Poly.elem_of_vars; exists K; rewrite Poly.car_mono; split => //.
  exact/SMS.elem_of_singleton.
by iApply "n".
Qed.

Lemma public_exp_inv t1 t2 :
  t1 ∈ SMS.pos (exps t2) →
  public t2 -∗
  ∃ t, ⌜t ∈ SMS.pos (exps t2)⌝ ∧ (
    public t ∨
    ∃ t3, ⌜base t3 = base t2⌝ ∧
      ⌜SMS.pos (exps t2) ⊆ SMS.pos (exps t3)⌝ ∧
      exp_pred t t3).
Proof. move=> t1_t2; exact: public_exp_inv_gen t1_t2 (reflexivity _). Qed.

Lemma public_exp_inv_same t1 t2 :
  t1 ∈ SMS.pos (exps t2) →
  public t2 -∗
  public t1 ∨
  ∃ t2', ⌜base t2' = base t2⌝ ∗ ⌜t1 ∈ SMS.pos (exps t2')⌝ ∗
    exp_pred t1 t2'.
Proof.
iIntros "%t1_t2 #p".
have t1_t1 : t1 ∈ ({[+ t1 +]} : MSet.mset term).
  exact/MSet.elem_of_singleton.
move/MSet.singleton_subseteq: t1_t2 => t1_t2.
iPoseProof (public_exp_inv_gen t1_t1 t1_t2 with "p") as "(%t & %t_t1 & H)".
move: t_t1; rewrite MSet.elem_of_singleton => {t} ->.
iDestruct "H" as "[H|(%t3 & #? & %t1_t3 & #base)]"; first by eauto.
iRight; iExists t3; iFrame "#"; iPureIntro.
exact/MSet.singleton_subseteq.
Qed.

Lemma allows_consent k ν x :
  negb (is_dh k) → (∀ y, y ∈ ν → negb (is_mod y)) → negb (is_mod x) →
  minted k -∗ □ (∀ y, ⌜y ∈ ν⌝ → minted y) -∗ minted x -∗
  □ (∀ μ, ⌜∀ y, y ∈ μ → negb (is_mod y)⌝ → public (mpow k μ) -∗
          exp_pred x (mpow k ({[+ x +]} ⊎ μ))) -∗
  allows public k ν -∗ allows public k ({[+ x +]} ⊎ ν).
Proof.
move=> kD νA nx.
have [n En] : ∃ n, length (elements ν) = n by eexists.
elim/lt_wf_ind: n ν En νA => n IH ν En νA.
iIntros "#mk #mν #mx #c #jν".
have Ex : ({[+ x +]} ⊎ ν) ∖ {[+ x +]} = ν.
  apply: MSet.count_inj => z.
  rewrite MSet.count_difference MSet.count_disj_union MSet.count_singleton; lia.
iAssert (public (mpow k ν)) as "#pν".
{ rewrite (public_mpow kD νA); iSplit => //.
  by iApply (minted_mpow k νA with "mk mν"). }
iSplit; last first.
{ iRight; iLeft; iExists x; rewrite Ex; iSplit.
    by iPureIntro; apply/MSet.elem_of_disj_union; left;
      apply/MSet.elem_of_singleton.
  by iSplit; [iRight; iApply ("c" with "[%] pν")|]. }
iApply big_sepL_forall; iIntros (? z ze%list_elem_of_lookup_2) "!> #pz".
move/MSet.elem_of_elements: ze => ze.
case: (decide (z = x)) => [->|zx]; first by rewrite Ex.
have zν : z ∈ ν.
  by case/MSet.elem_of_disj_union: ze => // /MSet.elem_of_singleton.
have E2 : ({[+ x +]} ⊎ ν) ∖ {[+ z +]} = {[+ x +]} ⊎ ν ∖ {[+ z +]}.
  apply: MSet.count_inj => w.
  rewrite !(MSet.count_difference, MSet.count_disj_union, MSet.count_singleton).
  case: (bool_decide_reflect (w = z)) => [->|_]; last lia.
  by rewrite bool_decide_eq_false_2.
rewrite E2.
have hz w : w ∈ ν ∖ {[+ z +]} → negb (is_mod w).
  by move=> /elem_of_difference_l; exact: νA.
iPoseProof (allows_strip kD νA zν with "pz jν") as "jz".
have lt : length (elements (ν ∖ {[+ z +]})) < n.
  by rewrite -En; exact: mset_length_remove.
iAssert (□ ∀ w, ⌜w ∈ ν ∖ {[+ z +]}⌝ → minted w)%I as "#mz".
{ iIntros "!> %w %wμ"; iApply "mν"; iPureIntro.
  exact: elem_of_difference_l wμ. }
iPoseProof (IH _ lt _ eq_refl hz with "mk mz mx c jz") as "j'".
have hxz w : w ∈ {[+ x +]} ⊎ ν ∖ {[+ z +]} → negb (is_mod w).
  by case/MSet.elem_of_disj_union => [/MSet.elem_of_singleton ->|/hz].
rewrite (public_mpow kD hxz); iSplit => //.
iApply (minted_mpow k hxz with "mk").
iIntros "!> %w %wμ".
case/MSet.elem_of_disj_union: wμ => [/MSet.elem_of_singleton ->|wμ] //.
by iApply "mz".
Qed.

Lemma public_TExp_consent_mpow t1 t2 :
  negb (is_mod t2) →
  minted t2 -∗
  □ (∀ k μ, ⌜frac_of (log k t1) ≠ Frac.zero⌝ →
          ⌜∀ y, y ∈ μ → negb (is_mod y)⌝ →
          public (mpow k μ) -∗ exp_pred t2 (TExp (mpow k μ) t2)) -∗
  public t1 -∗ public (TExp t1 t2).
Proof.
move=> Nm2; iIntros "#m2 #c #p1".
have ex : frac_of t2 = Frac.var t2 := frac_of_Nmod _ Nm2.
iAssert (minted (TExp t1 t2)) as "#m".
{ by iApply all_minted_TExp; iSplit => //; iApply public_minted. }
iPoseProof (public_minted with "p1") as "#m1".
iAssert (public t1) as "#p1'"; first done.
rewrite [public (TExp _ _)]public_glogs; iSplit => //.
iEval (rewrite public_glogs) in "p1'"; iDestruct "p1'" as "[_ #g1]".
iIntros "!> %k".
set t := TExp t1 t2.
set r1 := frac_of (log k t1).
have Er : frac_of (log k t) = Frac.mul r1 (Frac.var t2).
  by rewrite /t frac_of_log_TExp ex.
iDestruct ("g1" $! k) as "[#d1 #n1]".
case: (decide (t2 ∈ Poly.vars (Frac.den r1))) => [xD|xD].
  iAssert (public t2) as "#p2".
  { by iApply (big_sepL_elem_of with "d1"). }
  iPoseProof (public_TExp with "p1 p2") as "pt".
  iEval (rewrite public_glogs) in "pt"; iDestruct "pt" as "[_ #gt]".
  by iApply "gt".
set A := Poly.vars (Frac.den r1).
iAssert (□ ∀ y, ⌜y ∈ A⌝ → public y)%I as "#pA".
{ by iIntros "!> %y %yA"; iApply (big_sepL_elem_of with "d1"). }
iSplit.
  iApply big_sepL_forall; iIntros (? y yD%list_elem_of_lookup_2).
  iApply "pA"; iPureIntro; move: yD; rewrite Er => yD.
  case: (Frac.vars_den_mul _ _ _ yD) => // yv.
  by move: yv; rewrite Frac.varE Frac.den_of_poly => yv;
    case: (Poly.vars_one _ yv).
iIntros (ν) "%νr".
have nr := Frac.num_car_neq0 _ _ νr.
have kD := log_neq0_Ndh nr.
iPoseProof (minted_dh nr with "m") as "[mk #mv]".
have νA y : y ∈ ν → negb (is_mod y) by exact: num_atoms νr.
iAssert (□ ∀ y, ⌜y ∈ ν⌝ → minted y)%I as "#mν".
{ iIntros "!> %y %yν"; iApply "mv"; iPureIntro.
  rewrite /Frac.vars elem_of_app; left.
  by apply/Poly.elem_of_vars; exists ν. }
set pub := λ y, bool_decide (y ∈ A).
have res : PolyRestrict.restrict pub (PolyRestrict.secret_part pub ν)
             (Frac.num (Frac.mul r1 (Frac.var t2))) ≠ Poly.zero.
  by rewrite -Er; apply/PolyRestrict.restrict_neq0; exists ν.
have o1 : PolyRestrict.over_pub pub (Frac.den r1).
  apply: PolyRestrict.over_pub_vars => y yD; exact: bool_decide_pack.
have od : PolyRestrict.over_pub pub (Frac.den (Frac.var t2)).
  apply: PolyRestrict.over_pub_vars => y.
  by rewrite Frac.varE Frac.den_of_poly => yv; case: (Poly.vars_one _ yv).
move: (PolyRestrict.restrict_mul_frac_num _ _ _ _ o1 od res).
rewrite Frac.varE Frac.num_of_poly Poly.varE (comm Poly.mul).
move=> /PolyRestrict.restrict_mul_mono [μ [μN eμ]].
have nr1 := Frac.num_car_neq0 _ _ μN.
have μA y : y ∈ μ → negb (is_mod y) by exact: num_atoms μN.
iPoseProof (minted_dh nr1 with "m1") as "[mk1 #mv1]".
iAssert (□ ∀ y, ⌜y ∈ μ⌝ → minted y)%I as "#mμ".
{ iIntros "!> %y %yμ"; iApply "mv1"; iPureIntro.
  rewrite /Frac.vars elem_of_app; left.
  by apply/Poly.elem_of_vars; exists μ. }
iPoseProof (allows_consent kD μA Nm2 with "mk mμ m2 [] [n1]") as "jx".
- iIntros "!> %μ' %hμ' #pμ'"; rewrite -(mpow_TExp _ hμ' Nm2).
  by iApply ("c" with "[%] [%] pμ'").
- by iApply "n1".
have hxμ y : y ∈ {[+ t2 +]} ⊎ μ → negb (is_mod y).
  by case/MSet.elem_of_disj_union => [/MSet.elem_of_singleton ->|/μA].
have es : PolyRestrict.secret_part pub ({[+ t2 +]} ⊎ μ) =
          PolyRestrict.secret_part pub ν.
  by rewrite PolyRestrict.secret_part_disj_union.
iApply (allows_shift kD hxμ νA es with "pA mk mν jx").
Qed.

Lemma public_TExp_consent t1 t2 :
  negb (is_mod t2) →
  minted t2 -∗
  □ (∀ t, ⌜base t ∈ base <$> elements (gfactors t1)⌝ -∗ public t -∗
          exp_pred t2 (TExp t t2)) -∗
  public t1 -∗
  public (TExp t1 t2).
Proof.
move=> Nm2; iIntros "#m2 #c #p1".
iApply (public_TExp_consent_mpow t1 Nm2 with "m2 [] p1").
iIntros "!> %k %μ %nk %hμ #pμ"; iApply ("c" with "[%] pμ").
have [ν νr] := Frac.num_car_exists _ nk.
have [u [ut G]] := gfactors_of_log νr.
have kD := log_neq0_Ndh nk.
apply/list_elem_of_fmap; exists u; split; last exact/SMS.elem_of_elements.
by rewrite (base_gfactor_of G) (base_mpow kD hμ).
Qed.

End Group.

Lemma public_TMul_intro s :
  ([∗ list] t' ∈ elements s, public t') ⊢ public (TMul s).
Proof.
iIntros "#H"; rewrite public_atoms_iff; iApply big_sepL_forall.
iIntros (k y y_s%list_elem_of_lookup_2).
have [u [us yu]] := atoms_TMul_sub y_s.
iAssert (public u) as "pu".
  by iApply (big_sepL_elem_of with "H"); apply/SMS.elem_of_elements.
iEval (rewrite public_atoms_iff) in "pu".
by iApply (big_sepL_elem_of with "pu").
Qed.

Lemma public_TSum_intro s :
  ([∗ list] t' ∈ elements s, public t') ⊢ public (TSum s).
Proof.
iIntros "#H"; rewrite public_atoms_iff; iApply big_sepL_forall.
iIntros (k y y_s%list_elem_of_lookup_2).
have [u [us yu]] := atoms_TSum_sub y_s.
iAssert (public u) as "pu".
  by iApply (big_sepL_elem_of with "H"); apply/SMS.elem_of_elements.
iEval (rewrite public_atoms_iff) in "pu".
by iApply (big_sepL_elem_of with "pu").
Qed.

#[local] Lemma big_sepL_pair (Φ : term → iProp) `{!∀ t, Persistent (Φ t)} t1 t2
  :
  Φ t1 -∗ Φ t2 -∗ [∗ list] t' ∈ elements ({[+ t1; t2 +]} : tsms), Φ t'.
Proof.
iIntros "#H1 #H2"; iApply big_sepL_intro; iIntros "!>" (k u Hk).
move: (list_elem_of_lookup_2 _ _ _ Hk) => /SMS.elem_of_elements.
by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton ->.
Qed.

Lemma public_TMul2 t1 t2 :
  public t1 -∗ public t2 -∗ public (TMul {[+ t1; t2 +]}).
Proof.
iIntros "#p1 #p2"; iApply public_TMul_intro.
by iApply (big_sepL_pair with "p1 p2").
Qed.

Lemma public_TSum2 t1 t2 :
  public t1 -∗ public t2 -∗ public (TSum {[+ t1; t2 +]}).
Proof.
iIntros "#p1 #p2"; iApply public_TSum_intro.
by iApply (big_sepL_pair with "p1 p2").
Qed.

Lemma public_to_list t ts :
  Spec.to_list t = Some ts →
  public t -∗ [∗ list] t' ∈ ts, public t'.
Proof.
elim/term_ind': t ts => //=.
  by case=> // [] ts [<-] /=; iIntros "?".
move=> t _ tl IH ts.
case e: (Spec.to_list tl) => [ts'|] // [<-] /=.
rewrite public_TPair /=; iIntros "[??]"; iFrame.
by iApply IH.
Qed.

Lemma public_of_list ts :
  public (Spec.of_list ts) ⊣⊢
  [∗ list] t ∈ ts, public t.
Proof.
rewrite [Spec.of_list]unlock.
elim: ts => [|t ts IH]; first by rewrite public_TInt.
by rewrite public_TPair /= IH bi.persistent_and_sep.
Qed.

Lemma public_Tag N : public (Tag N) ⊣⊢ True.
Proof. by rewrite [Tag]unlock public_TInt. Qed.

Lemma public_tag N t : public (Spec.tag (Tag N) t) ⊣⊢ public t.
Proof.
by rewrite [Spec.tag]unlock public_TPair public_Tag bi.emp_and.
Qed.

Lemma public_THashE N φ t :
  hash_pred N φ -∗
  public (THash (Spec.tag (Tag N) t)) -∗
  public t ∨ minted t ∗ ▷ □ φ t.
Proof.
  iIntros "#Hpred #Hpub".
  rewrite public_THash.
  iDestruct "Hpub" as "[Hpub | [Hmint Hwfhash]]".
  rewrite public_tag.
  by iLeft.
  rewrite minted_tag.
  iRight.
  iSplit => //.
  iDestruct (wf_hash_elim N t φ with "Hwfhash Hpred") as "H".
  by iNext.
Qed.

Lemma public_TSeal_tag k N t :
public (TSeal k (Spec.tag (Tag N) t)) ⊣⊢
public k ∧ public t ∨
minted k ∧ minted t ∧
match func_of_term k with
| Some F => ∃ Φ,
      ⌜Spec.is_seal_key k⌝ ∧
      seal_pred F N Φ ∧
      □ ▷ Φ (Spec.skey k) t ∧
      match Spec.open_key k with
      | Some k' => □ (public k' → public t)
      | None => True
      end
  | None => True
  end.
Proof.
rewrite public_TSeal {1}public_tag minted_TSeal minted_tag.
rewrite [(_ ∧ _ ∧ _)%I]assoc.
apply: bi.or_proper => //.
apply: bi.and_proper => //.
case: func_of_term => // F.
apply (anti_symm _).
- iIntros "(? & (%N' & %t' & %Φ & %e & ? & ?) & ?)".
  case/Spec.tag_inj: e => [/Tag_inj <- <-].
  iExists Φ. do !iSplit => //.
  case: Spec.open_key => // k'. by rewrite public_tag.
- iIntros "(%Φ & ? & ? & ? & ?)".
  do !iSplit => //.
  + iExists N, t, Φ. by eauto.
  + case: Spec.open_key => // k'. by rewrite public_tag.
Qed.

Lemma public_TSealE N Φ k t F :
  public (TSeal k (Spec.tag (Tag N) t)) -∗
  ⌜func_of_term k = Some F ∧ Spec.is_seal_key k⌝ -∗
  seal_pred F N Φ -∗
  public k ∧ public t ∨
  □ ▷ Φ (Spec.skey k) t ∧
  match Spec.open_key k with
  | Some k' => □ (public k' → public t)
  | None => True
  end.
Proof.
iIntros "#Ht %kP #HΦ"; rewrite public_TSeal; case: kP => [-> k_seal].
iDestruct "Ht" as "[[? Ht] | [_ Ht]]"; first by rewrite public_tag; eauto.
iDestruct "Ht" as "(_ & inv & ?)".
iPoseProof (wf_seal_elim with "inv HΦ") as "?".
iRight. iSplit => //. case: Spec.open_key => // ?.
by rewrite public_tag.
Qed.

Lemma public_TSealIS F N Φ k t :
  ⌜func_of_term k = Some F ∧ Spec.is_seal_key k⌝ -∗
  seal_pred F N Φ -∗
  □ Φ (Spec.skey k) t -∗
  minted k -∗
  minted t -∗
  match Spec.open_key k with
  | Some k' => □ (public k' → public t)
  | None => True
  end -∗
  public (TSeal k (Spec.tag (Tag N) t)).
Proof.
iIntros "[%k_F %kP] #HΦ #HΦt #m_k #m_t #Hopenl".
rewrite public_TSeal k_F. iRight. rewrite minted_TSeal minted_tag.
iSplit; first by eauto. iSplit => //. iSplit; last first.
{ case: Spec.open_key => // ?. by rewrite public_tag. }
iExists N, t, Φ. eauto.
Qed.

Lemma public_TSealIP k t :
  public k -∗
  public t -∗
  public (TSeal k t).
Proof. by iIntros "? ?"; rewrite public_TSeal; eauto. Qed.

Lemma nonce_alloc P Q a :
  meta_token (nonce_loc a) ⊤ -∗
  (minted (TNonce a) -∗ False) ∧
  |==> minted (TNonce a) ∗
    □ (public (TNonce a) ↔ ▷ □ P a) ∗
    □ (∀ t, exp_pred (TNonce a) t ↔ ▷ □ Q t).
Proof.
iIntros "token".
iSplit.
{ rewrite minted_TNonce. iIntros "contra".
  by iDestruct (meta_meta_token with "token contra") as "[]". }
iMod (own_alloc (saved_pred DfracDiscarded P)) as (γP) "#own_P" => //.
iMod (own_alloc (saved_pred DfracDiscarded Q)) as (γQ) "#own_Q" => //.
rewrite (meta_token_difference (nonce_loc a) (↑nroot.@"nonce")) //.
iDestruct "token" as "[nonce token]".
iMod (meta_set _ _ γP with "nonce") as "#nonce"; eauto.
rewrite (meta_token_difference (nonce_loc a) (↑nroot.@"dh")); last solve_ndisj.
iDestruct "token" as "[dh token]".
iMod (meta_set _ _ γQ with "dh") as "#dh"; eauto.
rewrite (meta_token_difference (nonce_loc a) (↑nroot.@"minted")); last solve_ndisj.
iDestruct "token" as "[minted token]".
iMod (meta_set _ _ () (nroot.@"minted") with "minted") as "#minted" => //.
iSplitR.
  by rewrite minted_TNonce.
iSplitR.
  rewrite public_TNonce; do 2!iModIntro; iSplit.
  + iIntros "[#public _]".
    iDestruct "public" as (γP' P') ">(#meta_γP' & #own_P' & ?)".
    iPoseProof (meta_agree with "nonce meta_γP'") as "->".
    iPoseProof (own_valid_2 with "own_P own_P'") as "valid".
    iPoseProof (saved_pred_op_validI with "valid") as "[_ #e]".
    iSpecialize ("e" $! a). iModIntro. by iRewrite "e".
  + iIntros "#?". iSplit => //. iExists γP, P; eauto.
iIntros "!> !> %t"; iSplit.
- iDestruct 1 as (γQ' Q') "(#meta_γQ' & #own_Q' & ?)".
  iPoseProof (meta_agree with "dh meta_γQ'") as "->".
  iPoseProof (own_valid_2 with "own_Q own_Q'") as "valid".
  iPoseProof (saved_pred_op_validI with "valid") as "[_ #e]".
  iSpecialize ("e" $! t). iModIntro. by iRewrite "e".
- by iIntros "#?"; iExists _, _; eauto.
Qed.

Lemma public_pkey k : public k ⊢ public (Spec.pkey k).
Proof.
iIntros "#p_k".
iPoseProof (public_minted with "p_k") as "m_k".
case: k => // - [] // t; iClear "p_k";
rewrite minted_TKey public_TKey /=; eauto.
Qed.

Lemma public_senc_key k : public (SEncKey k) ⊣⊢ public k.
Proof.
rewrite [term_of_senc_key]unlock public_TKey /=.
iSplit; eauto.
by iIntros "[#p_k|[? []]]"; eauto.
Qed.

Lemma public_senc_key' (sk : senc_key) :
  public sk ⊣⊢ public (seed_of_senc_key sk).
Proof.
case: sk => seed. by rewrite public_senc_key.
Qed.

Lemma public_aenc_key (sk : aenc_key) : public (Spec.pkey sk) ⊣⊢ minted sk.
Proof.
rewrite [term_of_aenc_key]unlock; case: sk => [seed] /=.
rewrite public_TKey /= minted_TKey. iSplit; eauto.
iIntros "[#p_k|[? ?]]"; eauto.
by iApply public_minted.
Qed.

Lemma public_adec_key k : public (AEncKey k) ⊣⊢ public k.
Proof.
rewrite [term_of_aenc_key]unlock public_TKey /=.
iSplit; eauto.
by iIntros "[#p_k|[? []]]"; eauto.
Qed.

Lemma public_adec_key' (sk : aenc_key) :
  public sk ⊣⊢ public (seed_of_aenc_key sk).
Proof. case: sk => seed. by rewrite public_adec_key. Qed.

Lemma public_verify_key (sk : sign_key) : public (Spec.pkey sk) ⊣⊢ minted sk.
Proof.
rewrite [term_of_sign_key]unlock; case: sk => seed /=. rewrite public_TKey /= minted_TKey.
iSplit; eauto.
iIntros "[#p_k|[? ?]]"; eauto.
by iApply public_minted.
Qed.

Lemma public_sign_key k : public (SignKey k) ⊣⊢ public k.
Proof.
rewrite [term_of_sign_key]unlock public_TKey /=.
iSplit; eauto.
by iIntros "[#p_k|[? []]]"; eauto.
Qed.

Lemma public_sign_key' (sk : sign_key) :
  public sk ⊣⊢ public (seed_of_sign_key sk).
Proof.
case: sk => seed. by rewrite public_sign_key.
Qed.

Definition pending γ : iProp :=
  gmeta_token γ ⊤.

Definition shot γ (x : positive) : iProp :=
  gmeta γ nroot x.

#[global] Instance persistent_shot γ x : Persistent (shot γ x).
Proof. apply _. Qed.

#[global] Instance timeless_shot γ x : Timeless (shot γ x).
Proof. apply _. Qed.

Lemma pending_alloc : ⊢ |==> ∃ γ, pending γ.
Proof. apply gmeta_token_alloc. Qed.

Lemma shot_alloc γ x : pending γ ==∗ shot γ x.
Proof. by apply gmeta_set. Qed.

Lemma pending_shot γ x : pending γ -∗ shot γ x -∗ False.
Proof. by apply gmeta_gmeta_token. Qed.

Lemma shot_agree γ x y : shot γ x -∗ shot γ y -∗ ⌜x = y⌝.
Proof. apply gmeta_agree. Qed.

Definition secret t : iProp :=
  (|==> public t) ∧
  (|==> □ (public t ↔ ▷ False)) ∧
  (public t -∗ ▷ False).

Lemma secret_alloc t γ :
  □ (public t ↔ ▷ shot γ 1) -∗ pending γ -∗ secret t.
Proof.
iIntros "#s_t pending"; do 2?iSplit.
- iMod (shot_alloc with "pending") as "#shot".
  by iSpecialize ("s_t" with "shot").
- iMod (shot_alloc _ 2 with "pending") as "#shot".
  iIntros "!> !>". iSplit.
  + iIntros "#p_t".
    iPoseProof ("s_t" with "p_t") as ">#shot'".
    by iPoseProof (shot_agree with "shot shot'") as "%".
  + iIntros "#contra".
    iApply "s_t". by iDestruct "contra" as ">[]".
- iIntros "#p_t".
  iPoseProof ("s_t" with "p_t") as ">#shot".
  by iPoseProof (pending_shot with "[$] [//]") as "[]".
Qed.

Lemma secret_not_public t : secret t -∗ public t -∗ ▷ False.
Proof. by iIntros "(_ & _ & contra)". Qed.

Lemma secret_public t : secret t ==∗ public t.
Proof. by iIntros "(? & _)". Qed.

Lemma freeze_secret t : secret t ==∗ □ (public t ↔ ▷ False).
Proof. by iIntros "(_ & ? & _)". Qed.

Lemma public_aencIS (sk : aenc_key) N Φ t :
  aenc_pred N Φ -∗
  minted sk -∗
  minted t -∗
  □ Φ sk t -∗
  □ (public sk → public t) -∗
  public (TSeal (Spec.pkey sk) (Spec.tag (Tag N) t)).
Proof.
rewrite [term_of_aenc_key]unlock; case: sk => seed /=.
rewrite minted_TKey. iIntros "#? #m_k #m_t #inv #p_t".
iApply public_TSealIS => //.
- iModIntro. iExists (AEncKey _). rewrite [term_of_aenc_key]unlock. by eauto.
- by rewrite minted_TKey.
Qed.

Lemma public_sencIS (k : senc_key) N Φ t :
  senc_pred N Φ -∗
  minted k -∗
  minted t -∗
  □ Φ k t -∗
  □ (public k → public t) -∗
  public (TSeal k (Spec.tag (Tag N) t)).
Proof.
rewrite [term_of_senc_key]unlock; case: k => seed /=.
iIntros "#? #m_k #m_t #inv #p_t".
iApply public_TSealIS => //.
iModIntro. iExists (SEncKey _). rewrite [term_of_senc_key]unlock. by eauto.
Qed.

Lemma public_signIS (sk : sign_key) N Φ t :
  sign_pred N Φ -∗
  minted sk -∗
  public t -∗
  □ Φ sk t -∗
  public (TSeal sk (Spec.tag (Tag N) t)).
Proof.
rewrite [term_of_sign_key]unlock; case: sk => seed /=.
rewrite minted_TKey.
iIntros "#? #m_k #p_t #inv".
iApply public_TSealIS => //.
- iModIntro. iExists (SignKey _). rewrite [term_of_sign_key]unlock; by eauto.
- by rewrite minted_TKey.
- by iApply public_minted.
- by iIntros "!> _".
Qed.

Lemma public_aencE (sk : aenc_key) N Φ t :
  public (TSeal (Spec.pkey sk) (Spec.tag (Tag N) t)) -∗
  aenc_pred N Φ -∗
  minted t ∧ (public t ∨ □ ▷ Φ sk t ∧ □ (public sk → public t)).
Proof.
rewrite [term_of_aenc_key]unlock; case: sk => seed /=.
iIntros "#p_t #?". iSplit => //.
{ iPoseProof (public_minted with "p_t") as "#m_t".
  rewrite minted_TSeal minted_tag. by iDestruct "m_t" as "[_ ?]". }
iPoseProof (public_TSealE with "p_t [//] [//]") as "[[_ comp]|inv]"; eauto.
rewrite /=. iDestruct "inv" as "[#inv #?]". iRight. iSplit => //.
iIntros "!> !>". iDestruct "inv" as "(%k' & %e & inv)".
rewrite [term_of_aenc_key]unlock in e. by case: k' e => seed' // [<-].
Qed.

Lemma public_signE (sk : sign_key) N Φ t :
  public (TSeal sk (Spec.tag (Tag N) t)) -∗
  sign_pred N Φ -∗
  public t ∧ (public sk ∨ □ ▷ Φ sk t).
Proof.
rewrite [term_of_sign_key]unlock; case: sk => seed /=.
iIntros "#p_t #?". iPoseProof (public_minted with "p_t") as "m_t".
rewrite minted_TSeal minted_TKey. iDestruct "m_t" as "[? _]".
iPoseProof (public_TSealE with "p_t [//] [//]") as "[[??]|inv]"; eauto.
iDestruct "inv" as "{p_t} (#inv & #p_t)". iSplit => //.
- iApply "p_t". iApply public_TKey. iRight. by iSplit => //.
- iRight. iIntros "!> !>". iDestruct "inv" as "(%k' & %e & inv)".
  rewrite [term_of_sign_key]unlock in e; by case: k' e => seed' // [<-].
Qed.

Lemma public_sencE (k : senc_key) N Φ t :
  public (TSeal k (Spec.tag (Tag N) t)) -∗
  senc_pred N Φ -∗
  minted t ∧ (public k ∨ □ ▷ Φ k t) ∧ □ (public k → public t).
Proof.
rewrite [term_of_senc_key]unlock; case: k => seed /=.
iIntros "#p_t #?". iSplit => //.
{ iPoseProof (public_minted with "p_t") as "#m_t".
  rewrite minted_TSeal minted_tag. by iDestruct "m_t" as "[_ ?]". }
iPoseProof (public_TSealE with "p_t [//] [//]") as "[[??]|[#inv #p_t']]";
eauto. iSplit => //. iRight.
iIntros "!> !>". iDestruct "inv" as "(%k' & %e & inv)".
rewrite [term_of_senc_key]unlock in e; by case: k' e => seed' // [<-].
Qed.
End Public.

Arguments public_aenc_name {Σ _}.
Arguments public_sign_name {Σ _}.
Arguments public_senc_name {Σ _}.
Arguments seal_pred {Σ _} F N Φ.
Arguments seal_pred_set {Σ _} F {_} N Φ.
Arguments seal_pred_token_difference {Σ _} F E1 E2.
Arguments public_hash_name {Σ _}.
Arguments hash_pred {Σ _} N P.
Arguments hash_pred_set {Σ _ _} N P.
Arguments hash_pred_token_difference {Σ _} E1 E2.

Lemma publicGS_alloc `{!heapGS Σ} E :
  publicGpreS Σ →
  ⊢ |={E}=> ∃ (H : publicGS Σ),
             seal_pred_token AENC ⊤ ∗
             seal_pred_token SIGN ⊤ ∗
             seal_pred_token SENC ⊤ ∗
             hash_pred_token ⊤.
Proof.
move=> ?; iStartProof.
iMod gmeta_token_alloc as (γ_aenc) "own_aenc".
iMod gmeta_token_alloc as (γ_sign) "own_sign".
iMod gmeta_token_alloc as (γ_senc) "own_senc".
iMod gmeta_token_alloc as (γ_hash) "own_hash".
pose (H := PublicGS _ γ_aenc γ_sign γ_senc γ_hash).
iExists H. by iFrame.
Qed.
