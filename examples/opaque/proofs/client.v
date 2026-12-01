From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From iris.heap_lang Require Import notation proofmode.
From iris.heap_lang.lib Require Import par.
From cryptis Require Import lib term cryptis primitives tactics role.
From cryptis.lib Require Import dh.
From cryptis.examples.hmqv.proofs Require Import key.

From cryptis.examples Require Import alist.
From cryptis.examples.opaque Require Import impl.
From cryptis.examples.opaque.proofs Require Import base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Opaque.

Context `{!cryptisGS Σ, !heapGS Σ, !opaqueGS Σ}.
Abbreviation iProp := (iProp Σ).

(* The hook runs only if the session succeeds, so a caller that lends it [R]
   gets [R] back otherwise. *)
Lemma wp_client_session (uid pw : term) (c : val) φ ρ ψ R :
  {{{
    cryptis_ctx
    ∗ opaque_ctx
    ∗ opaque_pred φ ρ
    ∗ channel c
    ∗ public uid
    ∗ minted pw
    ∗ (R ∧ ∀ si, term_token (si_blind si) (⊤ ∖ ↑opN) ={⊤}=∗ φ si Resp ∗ ψ si)
  }}} Client.session uid c pw
  {{{ r, RET (repr r);
      ⌜r = None⌝ ∗ R ∨ ∃ si,
        ⌜r = Some (si_result si)⌝ ∗
        opaque_session_for uid si ∗
        session pw ρ Init si ∗ ψ si ∗
        (compromised Init si ∨ φ si Init) }}}.
Proof.
iIntros "%ϕ (#Cryptis & (#HpredH & #HpredA_s & #HpredA_u & #SpredAuth)
  & #N_φ & #Hc & #pubuid & #mintedpw & hook) Hhl".
iAssert (minted uid) as "#minteduid"; first by iApply public_minted.
wp_lam; wp_pures.
(* The ephemeral stays a [secret] until the envelope checks out: a forged
   envelope makes the client publish it. *)
iMod pending_alloc as (γ) "pend".
wp_apply (wp_mk_nonce_freshN ∅ (λ _, shot γ 1)%I dh_key_share
            (fun t => {[TExp g t]})) => //.
  by iIntros "% %contra".
  iIntros "%t"; rewrite big_sepS_singleton; iModIntro; iSplit.
  - iIntros "#?"; by iApply all_minted_TExp; iSplit => //; iApply minted_TInt.
  - rewrite (minted_TExp (t2 := t)) //; last by apply: atom_frac_neq0.
    by iIntros "[_ ?]".
iIntros "%x_u _ #Hmintedx_u #Hprivatex_u #Hexpx_u #Hexpx_uV _".
iAssert (□ (public x_u ↔ ▷ shot γ 1))%I as "#s_xu'".
{ iModIntro; iSplit.
  - iIntros "#p". iDestruct ("Hprivatex_u" with "p") as "#s". iNext.
    by iDestruct "s" as "#s".
  - iIntros "#s". iApply "Hprivatex_u". iNext. by iModIntro. }
iPoseProof (secret_alloc with "s_xu' pend") as "s_xu".
iAssert (hmqv_key x_u) as "#key_xu"; first by iSplit.
wp_pures.
(* The blind [α] is the client's share: the server keys the resource escrow
   on its token, so it is minted together with [r]; the part outside [↑opN]
   goes to the caller's hook. *)
wp_apply (wp_mk_nonce_freshN ∅ (fun _ => False)%I (fun _ => True)%I
            (client_fresh_set pw)) => //.
- by iIntros "% %contra".
- by iApply client_fresh_set_minted.
iIntros "%r _ #Hmintedr #Hprivater #Hexpr #HexprV tok_α".
rewrite /client_fresh_set big_sepS_singleton.
iAssert (minted (TExp (hash_result "H" pw) r)) as "#mintedα".
  by iApply all_minted_TExp; iSplit => //; iApply minted_hash_result.
set α := TExp (hash_result "H" pw) r.
wp_pures.
iDestruct (term_token_difference α (↑opN.@"ready") with "tok_α")
  as "[tok_ready tok_α]"; first solve_ndisj.
iDestruct (term_token_difference α (↑opN.@"compromised") with "tok_α")
  as "[tok_comp tok_α]"; first solve_ndisj.
iDestruct (term_token_drop (⊤ ∖ ↑opN) with "tok_α") as "tok_α";
  first solve_ndisj.
iAssert (public α) as "#pubα".
{ iApply public_TExp_iff => //.
  do !iSplit => //.
  - by rewrite minted_THash minted_tag.
  - iRight.
    by iApply "Hexpr".
  - iModIntro; iIntros "#p".
    iApply (public_THashIS with "HpredH mintedpw").
    iDestruct ("Hprivater" with "p") as "f". iNext.
    by iDestruct "f" as "#[]". }
iAssert (public (TExp g x_u)) as "#pubX_u".
{ iApply public_TExp_iff => //.
  do !iSplit => //.
  - by iApply minted_TInt.
  - iRight.
    iApply "Hexpx_u"; iPureIntro.
    by exists g, (TNonce x_u).
  - by rewrite public_TInt; auto. }
iAssert (minted (TExp g x_u)) as "#mintedX_u"; first by iApply public_minted.
wp_apply wp_H'; wp_apply wp_texp; wp_pures.
wp_apply wp_texp; wp_list; wp_term_of_list; wp_pures.
set m1 := Spec.of_list _.
wp_apply wp_send => //.
  iApply public_of_list => /=.
  by do !iSplit => //.
wp_pures.
wp_apply wp_recv => //.
iIntros "%m2 #pubm2".
iAssert (minted m2) as "minm2". by iApply public_minted.
wp_list_of_term m2; wp_pures => //.
  1: wp_list_match => [β X_s envelope A_s -> | _].
  1, 2: wp_pures.
  2, 3: by iApply ("Hhl" $! None); iModIntro; iLeft; iSplit; first done;
    iDestruct "hook" as "[$ _]".
wp_apply wp_tinv => //.
wp_apply wp_texp; wp_list; wp_apply wp_H.
wp_apply wp_derive_senc_key; set k := SEncKey _.
wp_pures; wp_lam; wp_pures.
rewrite minted_of_list public_of_list => /=.
iDestruct "minm2" as "(_ & minX_s & minenv & _)".
iDestruct "pubm2" as "(_ & #pubX_s & #pubenv & #pubA_s & _)".
wp_apply wp_sdec => //; iSplit; last first.
  by wp_pures; iApply ("Hhl" $! None); iModIntro; iLeft; iSplit; first done;
    iDestruct "hook" as "[$ _]".
iIntros "%clear #minclear #decr #keyclear".
(* Either the envelope key is public -- then so is the password, or the
   attacker got the key from the oracle -- or the envelope is the honest
   registration. *)
iAssert (▷ (public pw ∨ impersonable pw) ∗ public clear
         ∨ ∃ (p_u p_s : nonce),
             ⌜clear = Spec.of_list [TNonce p_u; TExp g p_u; TExp g p_s]⌝ ∗
             opaque_keys pw p_u p_s)%I as "#env".
{ iDestruct "decr" as "[#pubkey | #envpred]".
  - iLeft; iSplit; last by iApply "keyclear".
    iEval (rewrite /k public_senc_key) in "pubkey".
    iDestruct (public_THashE with "HpredH pubkey") as "[p_l | [_ #pred]]".
    + iEval (rewrite public_of_list /=) in "p_l".
      iDestruct "p_l" as "[#? _]". iNext. by iLeft.
    + iNext. iRight. iRight. by iApply H_pred_oracle_used.
  - iDestruct "envpred" as "(%pw' & %β' & %p_u & %p_s & %ek & %eclear & #keys)".
    move: ek; rewrite /k; case=> /Spec.tag_inj [] _ /Spec.of_list_inj [] epw _.
    subst pw'.
    iRight. iExists p_u, p_s. by do !iSplit => //. }
iClear "decr keyclear".
wp_pures.
wp_list_of_term_eq clear_l Hclear; last first.
  by wp_pures; iApply ("Hhl" $! None); iModIntro; iLeft; iSplit; first done;
    iDestruct "hook" as "[$ _]".
wp_pures.
wp_list_match => [p_u' P_u' P_s' e_l | _]; last first.
  by wp_pures; iApply ("Hhl" $! None); iModIntro; iLeft; iSplit; first done;
    iDestruct "hook" as "[$ _]".
have eclear : clear = Spec.of_list [p_u'; P_u'; P_s'].
  by rewrite Hclear; congruence.
iEval (rewrite eclear minted_of_list /=) in "minclear".
iDestruct "minclear" as "(minp_u & minP_u & minP_s & _)".
iAssert (▷ (public pw ∨ impersonable pw) ∗
         public p_u' ∗ public P_u' ∗ public P_s'
         ∨ ∃ (p_u p_s : nonce),
             ⌜p_u' = TNonce p_u⌝ ∗ ⌜P_u' = TExp g p_u⌝ ∗ ⌜P_s' = TExp g p_s⌝ ∗
             opaque_keys pw p_u p_s)%I as "#env'".
{ iDestruct "env" as "[[#p_pw #p_clear] | (%p_u & %p_s & %e & #keys)]".
  - iLeft. iEval (rewrite eclear public_of_list /=) in "p_clear".
    iDestruct "p_clear" as "(#? & #? & #? & _)". by do !iSplit => //.
  - move: e; rewrite eclear => /Spec.of_list_inj [] -> -> ->.
    iRight. iExists p_u, p_s. by do !iSplit => //. }
iClear "env".
wp_pures.
wp_apply wp_hmqv_ke => /=.
wp_list.
wp_apply wp_H => /=.
wp_list.
wp_apply wp_H => /=.
wp_list.
wp_apply wp_prf => /=.
wp_list.
wp_apply wp_prf.
set hK := hmqv_K opN "d" "e" p_u' x_u P_u' (TExp g x_u) P_s' X_s.
set K := hash_result "H" (Spec.of_list [hK]).
set ssid' := hash_result "H" (Spec.of_list [uid; α]).
set SK := hash_result "SK" (Spec.of_list [K; ssid']).
iAssert (minted K) as "#mintedK".
  iApply minted_hash_result; iApply minted_of_list => /=.
  iSplit => //=.
  by iApply minted_hmqv_K.
iAssert (minted ssid') as "#mintedssid".
  iApply minted_hash_result; iApply minted_of_list => /=.
  by do !iSplit => //.
iAssert (public ssid') as "#pubssid".
  iApply public_THash; iLeft; iApply public_tag.
  iApply public_of_list => /=.
  by do !iSplit => //.
iAssert (minted SK) as "#mintedSK".
  iApply minted_hash_result; iApply minted_of_list => /=.
  by do !iSplit => //.
wp_eq_term eq_A_s => //=; last first.
  by wp_pures; iApply ("Hhl" $! None); iModIntro; iLeft; iSplit; first done;
    iDestruct "hook" as "[$ _]".
subst A_s.
(* A valid [A_s] was either forged -- then the key is public, and with it, one
   way or another, the password -- or produced by the honest server, which
   vouches for its ephemeral. *)
iAssert (public (Spec.of_list [K; ssid'])
         ∨ ▷ □ A_s_pred (Spec.of_list [K; ssid']))%I as "#auth".
  by iDestruct (public_THashE with "HpredA_s pubA_s") as "[? | [_ ?]]"; eauto.
wp_pure _ credit:"cr". wp_pures; wp_list.
wp_apply wp_prf.
wp_pures.
have tags_c : "d"%string ≠ "e"%string by [].
iAssert (|={⊤}=> ∃ si, ⌜si_key si = SK⌝ ∗ ⌜uid = si_uid si⌝ ∗ ⌜α = si_blind si⌝ ∗
           public (si_ckey si) ∗ public (si_skey si) ∗
           session pw ρ Init si ∗ ψ si ∗
           (compromised Init si ∨ ▷ φ si Init) ∗
           (public (Spec.of_list [K; ssid'])
            ∨ ▷ □ A_u_pred (Spec.of_list [K; ssid'])))%I
  with "[tok_ready tok_comp tok_α s_xu hook cr]"
  as ">(%si & %eSK & %euid & %eα & #pubck & #pubsk & #sess & ψ & res
        & #authu)".
{ iDestruct "hook" as "[_ hook]".
  iDestruct "auth" as "[#p_t | #auth]".
  - (* Forged: the key is public. *)
    iAssert (public SK) as "#p_SK".
    { iApply public_THash; iLeft. by iApply public_tag. }
    iAssert (public K) as "#p_K".
    { iEval (rewrite public_of_list /=) in "p_t". by iDestruct "p_t" as "[#? _]". }
    iAssert (▷ (public pw ∨ impersonable pw) ∗ public P_u' ∗ public P_s')%I
      as "#(p_pw & pubP_u' & pubP_s')".
    { iDestruct "env'"
        as "[(#p & _ & #? & #?) | (%p_u & %p_s & %ep & %eP & %eP_s & #keys)]".
      { iSplit; last by iSplit. done. }
      iPoseProof "keys" as "(#key_p_u & #key_p_s & #priv_p_u & #priv_p_s)".
      subst p_u' P_u' P_s'.
      iSplit; last by iSplit; iApply hmqv_key_public.
      (* The static-static factor is a group factor of the key, and its two
         exponents are the long-term keys. *)
      iDestruct (public_THashE with "HpredH p_K") as "[p_t' | [_ contra]]";
        last by iNext; iDestruct (H_pred_single with "contra") as "[]".
      iEval (rewrite public_of_list /=) in "p_t'".
      iDestruct "p_t'" as "(p_K' & _)".
      iDestruct (@public_hmqv_K_static _ _ _ opN g "d" "e" p_u x_u p_s
                   (TExp g p_u) (TExp g x_u) X_s I tags_c
                   with "key_p_u key_p_s p_K'") as "[p|p]".
      - iDestruct ("priv_p_u" with "p") as "#p'". iNext. by iLeft.
      - iDestruct ("priv_p_s" with "p") as "#p'". iNext. iRight.
        by iLeft. }
    iMod (lc_fupd_elim_later with "cr p_pw") as "#p_pw'".
    set si := client_si uid P_u' P_s' α x_u X_s p_u'.
    iMod (term_meta_set (opN.@"compromised") true with "tok_comp")
      as "#comp"; first done.
    iMod ("hook" $! si with "tok_α") as "[_ ψ]".
    iModIntro. iExists si. iFrame "ψ".
    do 5!(iSplit; first done).
    iSplit.
    { iSplit; first done. iSplit; first by iIntros "!> _".
      iLeft. iSplit; first done. iSplit; first done.
      iDestruct "p_pw'" as "[?|?]"; [by iLeft|by iRight; iSplit]. }
    iSplitL ""; first by iLeft.
    by iLeft.
  - (* Honest server. *)
    iDestruct "auth" as "(%uid_s & %α_s & %X_u_s & %p_u_s & %p_s_s & %x_s
                          & %e_si & #eph_xs & #pubck & #pubsk & #ready)".
    set si_s := server_si uid_s α_s X_u_s (TExp g p_u_s) p_s_s x_s.
    have eSK : si_key si_s = SK by rewrite /si_key /SK e_si.
    move: (e_si) => /Spec.of_list_inj /(f_equal (λ l, nth 0 l (TInt 0))) /= eK.
    move: eK; rewrite /K /si_K => /hash_result_inj [] _ /Spec.of_list_inj.
    move=> /(f_equal (λ l, nth 0 l (TInt 0))) /= eKK.
    move: (e_si) => /Spec.of_list_inj /(f_equal (λ l, nth 1 l (TInt 0))) /= essid.
    move: essid; rewrite /ssid' /si_ssid => /hash_result_inj [] _ /Spec.of_list_inj.
    move=> [] euid eα.
    iDestruct "env'" as "[(#p_pw & #pubp_u' & #pubP_u' & #pubP_s')
                          | (%p_u & %p_s & %ep & %eP & %eP_s & #keys)]".
    + (* Forged envelope: the password is public, or the server
         impersonable, so make the ephemeral public
         too, and with it the key: a forged envelope may carry an inconsistent
         key pair, which the agreement argument cannot handle. *)
      iMod (secret_public with "s_xu") as "#p_x_u".
      iMod (lc_fupd_elim_later with "cr p_pw") as "#p_pw'".
      iAssert (public hK) as "#p_hK"; first by iApply public_hmqv_K.
      iAssert (public K) as "#p_K".
      { iApply public_THash; iLeft; iApply public_tag.
        iApply public_of_list => /=. by do !iSplit => //. }
      iAssert (public SK) as "#p_SK".
      { iApply public_THash; iLeft; iApply public_tag.
        iApply public_of_list => /=. by do !iSplit => //. }
      iMod (term_meta_set (opN.@"compromised") true with "tok_comp")
        as "#comp"; first done.
      iEval (rewrite eα) in "tok_α comp".
      iMod ("hook" $! si_s with "tok_α") as "[_ ψ]".
      iModIntro. iExists si_s. iFrame "ψ".
      do 5!(iSplit; first done).
      iSplit.
      { iSplit; first by rewrite eSK.
        iSplit; first by iIntros "!> _"; rewrite eSK.
        iLeft. iSplit; first done. iSplit; first by rewrite eSK.
        iDestruct "p_pw'" as "[?|?]"; [by iLeft|by iRight; iSplit]. }
      iSplitL ""; first by iLeft.
      iLeft. iApply public_of_list => /=. by do !iSplit => //.
    + (* Honest envelope: both ephemerals are honest, so the key stays secret
         unless it is released. *)
      subst p_u' P_u' P_s'.
      iPoseProof "keys" as "(#key_p_u & #key_p_s & #priv_p_u & #priv_p_s)".
      have nP (p : nonce) : TExp g p ≠ TGOne.
        exact: TExp_neq_unit (Ndh_neq_unit (t := g) I)
          (atom_frac_neq0 (t := TNonce p) I).
      have [epb [eXs [/TExp_g_inj epa eXu]]] :=
        hmqv_K_inj' (g := g) I tags_c (or_introl (nP _)) eKK.
      subst p_u_s p_s_s uid_s α_s X_u_s.
      iEval (rewrite -eSK) in "mintedSK".
      iMod (freeze_secret with "s_xu") as "#s_xu".
      iAssert (ephemeral x_u) as "#eph_xu"; first by iSplit.
      iPoseProof (honest_session uid α p_u p_s x_u x_s φ ρ
                    with "N_φ HpredH pubuid pubα key_p_u key_p_s eph_xu
                          eph_xs mintedSK") as "#ok".
      iMod (term_meta_set (opN.@"compromised") false with "tok_comp")
        as "#ncomp"; first done.
      iMod ("ready" with "N_φ tok_ready") as "res".
      iMod ("hook" $! si_s with "tok_α") as "[gift ψ]".
      iMod (opaque_ready_alloc si_s Resp with "N_φ gift") as "#ready_u".
      iModIntro. iExists si_s. iFrame "ψ".
      do 5!(iSplit; first done).
      iSplit.
      { iSplit; first done.
        iSplit; first by iIntros "!> #r"; iApply "ok".
        iRight. iSplit.
        - iIntros "!> #c".
          by iDestruct (term_meta_agree with "c ncomp") as %?.
        - iSplit; last by iPureIntro; exists uid, α, x_u, p_u, p_s, x_s.
          iIntros "!> #p". by iApply "ok". }
      iSplitL "res"; first by iRight.
      iRight. iNext; iModIntro. iExists si_s, x_u.
      iSplit; first by [].
      iSplit; first by iPureIntro; exists uid, α, (TExp g x_u), p_u, p_s, x_s.
      iSplit; first by [].
      by iSplit. }
wp_apply wp_send => //.
  iDestruct "authu" as "[#p_t | #authu]".
  - iApply public_THash; iLeft. by iApply public_tag.
  - iApply (public_THashIS with "HpredA_u [] authu").
    rewrite !minted_of_list /=. by do !iSplit => //.
wp_pures; wp_list; wp_term_of_list; wp_pures.
have -> : Spec.of_list [uid; SK] = si_result si.
  by rewrite /si_result eSK -euid.
iApply ("Hhl" $! (Some (si_result si))).
iModIntro; iRight; iExists si.
iFrame "ψ res sess".
iSplit; first by [].
by rewrite /opaque_session_for -euid eSK; do !iSplit => //.
Qed.


End Opaque.
