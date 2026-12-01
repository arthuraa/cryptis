From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From iris.algebra Require Import agree auth csum gset gmap excl frac.
From iris.algebra Require Import reservation_map.
From iris.heap_lang Require Import notation proofmode.
From cryptis Require Import lib term cryptis primitives tactics.
From cryptis Require Import role.
From cryptis.lib Require Import dh hmqv.
From cryptis.examples.hmqv Require Import impl.
From cryptis.examples.hmqv.proofs Require Import base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Verif.

Context `{!heapGS Σ, !cryptisGS Σ, !hmqvGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types (rl : role) (t : term).
Implicit Types (p_a p_b x_a x_b : nonce).
Implicit Types (si : sess_info).
Implicit Types (N : namespace).

Ltac protocol_failure :=
  by intros; wp_pures; iApply ("Hpost" $! None); iLeft;
     iDestruct "hook" as "[$ _]".

(* The hook runs only if the session succeeds, so a caller that lends it [R]
   gets [R] back otherwise. *)
Lemma wp_initiator c p_a P_b N φ ρ ψ R :
  channel c ∗
  cryptis_ctx ∗
  hmqv_ctx ∗
  hmqv_pred N φ ρ ∗
  hmqv_key p_a ∗
  public P_b -∗
  {{{ R ∧
      ∀ x_a X_b,
        let si := init_si p_a x_a P_b X_b in
        term_token (si_init_share si) (⊤ ∖ ↑hmqvN) ={⊤}=∗
        φ si Resp ∗ ψ si }}}
    initiator c p_a (TExp g p_a) P_b (Tag N)
  {{{ r, RET (repr r);
      ⌜r = None⌝ ∗ R ∨ ∃ x_a X_b,
        let si := init_si p_a x_a P_b X_b in
        ⌜r = Some (si_key si)⌝ ∗
        session ρ Init si ∗ ψ si ∗
        (compromised Init si ∨ φ si Init)
  }}}.
Proof.
rewrite /initiator.
iIntros "(#chan_c & #ctx & #(Hm2 & Hm3 & Hkey) & #N_φ & #key_a & #p_Pb)".
iIntros "!> %Ψ hook Hpost".
iPoseProof "key_a" as "[#m_pa _]".
iPoseProof (hmqv_key_public with "key_a") as "#p_Pa".
wp_pures. wp_apply (wp_mk_ephemeral p_a with "ctx m_pa").
iIntros "%x_a %nxa #eph_xa #p_Xa tok_ready _ tok_comp tok_Xa".
iPoseProof "eph_xa" as "[#key_xa #s_xa]".
iPoseProof "key_xa" as "[#m_xa _]".
set X_a := TExp g x_a.
wp_pures. wp_apply wp_texp. rewrite -/X_a. wp_pures.
wp_list. wp_term_of_list.
wp_apply wp_send => //.
{ rewrite public_of_list /=. by do !iSplit => //. }
wp_pures. wp_apply wp_recv => //.
iIntros "%m2 #p_m2".
wp_list_of_term m2; last by protocol_failure.
wp_pures. wp_list_match => [X_b A_b -> {m2}|]; last by protocol_failure.
rewrite public_of_list /=. iDestruct "p_m2" as "(#p_Xb & #p_Ab & _)".
iMod (public_den_ephemeral x_a g X_b with "eph_xa p_Xb") as %den_a.
have ap_a : apart p_a x_a X_b by split.
wp_pures. wp_apply wp_hmqv_ke. wp_pures.
pose si := init_si p_a x_a P_b X_b.
set σ := hmqv_K hmqvN "init" "resp" p_a x_a (TExp g p_a) X_a P_b X_b.
wp_list. wp_apply wp_H.
wp_eq_term e'; last by protocol_failure.
subst A_b.
(* If σ is the identity, it is public, and so is the authenticator. *)
iAssert (public (Spec.of_list [σ; Tag N])
         ∨ ⌜σ ≠ TGOne⌝ ∗ ▷ □ m2_pred (Spec.of_list [σ; Tag N]))%I as "#auth".
{ case: (decide (σ = TGOne)) => [eσ1|nσ].
  - iLeft. rewrite public_of_list /= eσ1 public_Tag.
    iSplit; first by iApply public_TGOne. by iSplit.
  - iDestruct (public_THashE with "Hm2 p_Ab") as "[#p | [_ #m]]".
    + by iLeft.
    + iRight. by iSplit. }
wp_pures.
iAssert (minted σ) as "#m_σ".
{ iApply minted_hmqv_K => //; by iApply public_minted. }
iAssert (minted (si_key si)) as "#m_k"; first by iApply minted_si_key.
(* A valid [A_b] was either forged, so the key is public, or produced by an
   honest responder, which vouches for its keys and hands over the escrowed
   resources. *)
iAssert (|={⊤}=>
           session ρ Init si ∗ (compromised Init si ∨ ▷ φ si Init))%I
  with "[tok_ready tok_comp]" as ">[#sess res]".
{ iDestruct "auth" as "[#p_t | (%nσ & #auth)]".
  - iEval (rewrite public_of_list /=) in "p_t".
    iDestruct "p_t" as "[#p_σ _]".
    iMod (term_meta_set (hmqvN.@"compromised") true with "tok_comp")
      as "#comp"; first done.
    iAssert (public (si_key si)) as "#p_k"; first by iApply public_si_key.
    iModIntro. iSplit; last by iLeft.
    iSplit; first done. iSplit; first by iIntros "!> _".
    iLeft. iSplit; first done. iSplit; first done.
    iIntros "!> %p_b %e #key_b". rewrite /si /= in e. subst P_b.
    iDestruct (@public_hmqv_K_forged _ _ _ hmqvN g "init" "resp" p_a x_a p_b
                 (TExp g p_a) X_a X_b gD tags
                 with "key_a key_xa key_b p_σ") as "[#p|[_ #x]]".
    + by iModIntro.
    + by iDestruct ("s_xa" with "x") as ">[]".
  - iDestruct "auth" as "(%P_a' & %X_a' & %p_b & %x_b & %N' & %e' &
                          %ap_b & #key_b & #eph_xb & #use & #ready)".
    move: e' => /Spec.of_list_inj [] eσ /Tag_inj eN.
    subst N'.
    case: (decide (P_b ≠ TGOne ∧ P_a' ≠ TGOne)) => [[nP nPa']|bad]; last first.
    (* One of the claimed keys is the identity: then [P_b] is not vetted,
       and the key is public. *)
    { have nv : ¬ vetted P_b.
        move=> [p eP]; subst P_b.
        have ePa : P_a' = TGOne.
          case: (decide (P_a' = TGOne)) => // nPa'; case: bad; split => //.
          exact: TExp_g_neq_one.
        subst P_a'; case: ap_b => nxb den_b.
        exact: (hmqv_K_neq_vetted_unit gD tags nxb den_b) eσ.
      iAssert (public (si_key si)) as "#p_k".
      { iApply (public_unvetted Init with "Hkey m_k"); iPureIntro.
        by exists p_a, x_a, P_b, X_b. }
      iMod (term_meta_set (hmqvN.@"compromised") true with "tok_comp")
        as "#comp"; first done.
      iModIntro. iSplit; last by iLeft.
      iSplit; first done. iSplit; first by iIntros "!> _".
      iLeft. iSplit; first done. iSplit; first done.
      iIntros "!> %p %e"; iExFalso; iPureIntro.
      by apply: nv; exists p. }
    have [ePb [eXb [ePa eXa]]] := hmqv_K_inj' gD tags nP nPa' nσ eσ.
    subst P_a' X_a' P_b X_b.
    have e_si : resp_si (TExp g p_a) (TExp g x_a) p_b x_b = si.
      by rewrite /si init_resp_si.
    iMod (term_meta_set (hmqvN.@"compromised") false with "tok_comp")
      as "#ncomp"; first done.
    iMod ("ready" with "N_φ tok_ready") as "res".
    iEval (rewrite e_si) in "res".
    iPoseProof (honest_session N φ ρ p_a p_b x_a x_b
                  with "Hkey N_φ key_a key_b eph_xa eph_xb use [m_k]")
      as "[#rel #ok]".
      by rewrite e_si.
    iEval (rewrite e_si) in "rel ok".
    iModIntro. iSplit; last by iRight.
    iSplit; first done. iSplit; first done.
    iRight. iSplit; last done.
    iIntros "!> #c".
    by iDestruct (term_meta_agree with "c ncomp") as %?. }
iDestruct "hook" as "[_ hook]".
iMod ("hook" $! x_a X_b with "tok_Xa") as "[gift ψ]".
iMod (hmqv_ready_alloc N si Resp with "N_φ gift") as "#ready_b".
wp_list. wp_apply wp_H.
wp_apply wp_send => //.
{ iApply (public_THashIS with "Hm3 [] []").
  - iApply minted_of_list => /=. do !iSplit => //. by iApply minted_Tag.
  - iNext; iModIntro. iExists p_a, x_a, P_b, X_b, N. by do !iSplit => //. }
wp_pures. wp_apply wp_session_key. wp_pures.
iApply ("Hpost" $! (Some (si_key si))).
iRight. iExists x_a, X_b. iFrame. iModIntro. by iSplit.
Qed.
End Verif.
