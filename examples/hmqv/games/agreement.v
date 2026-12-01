From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From iris.algebra Require Import auth gset.
From iris.algebra.lib Require Import frac_auth.
From iris.heap_lang Require Import notation proofmode adequacy.
From iris.heap_lang.lib Require Import par assert.
From cryptis Require Import lib cryptis primitives tactics role adequacy.
From cryptis.examples Require Import hmqv agreement_lib.
From cryptis.examples.hmqv.proofs Require Import key.
From cryptis.primitives Require Import attacker.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * HMQV: injective agreement

    Alice, the initiator, and Bob, the responder, run sessions in parallel
    until the attacker tells each of them to stop.  Each talks to whatever
    peer the attacker picks -- Alice connects to the identity that the
    attacker names, Bob answers the identity that the first message claims --
    and records the key of each session along with its peer; Bob records his
    key as soon as he has answered, noting whether the peer confirmed it.
    Once all sessions are over, every key that Bob saw confirmed by Alice must
    be one of Alice's keys with Bob, each of Alice's keys with Bob must be one
    that Bob recorded with Alice, and neither may repeat a key among its
    completed sessions with the other.  So each session that Bob completes
    with Alice matches one of hers, no two of his match the same one, and the
    keys that Alice has but Bob did not see confirmed come from sessions that
    Bob did run with her, but whose last message never reached him.  Nothing
    is checked of the sessions with other peers.

*)

Section Game.

Context `{!cryptisGS Σ, !heapGS Σ, !spawnG Σ, !hmqvGS Σ, !commitG Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types (p_a p_b : nonce) (rl : role) (si : sess_info).
Implicit Types (k P : term) (ks db : list term) (q : Qp).

Definition gameN := nroot.@"game".

(** The values of the records whose peer satisfies [f]. *)
Definition select : val := λ: "f" "rs",
  map_list (λ: "r", Snd "r") (filter_list (λ: "r", "f" (Fst "r")) "rs").

Definition selected {B} (f : term → bool) (rs : list (term * B)) : list B :=
  map snd (List.filter (λ r, f r.1) rs).

Lemma wp_select {B} `{!Repr B} (f : term → bool) (fimpl : val)
    (rs : list (term * B)) :
  (∀ P, {{{ True }}} fimpl P {{{ RET #(f P); True }}}) →
  {{{ True }}} select fimpl (repr rs) {{{ RET (repr (selected f rs)); True }}}.
Proof.
move=> fP. iIntros "%Φ _ post". wp_lam. wp_pures.
wp_apply (wp_filter_list (λ r : term * B, f r.1)) => //.
{ move=> - [P x]. iIntros "%Ψ _ post". wp_pures. by wp_apply fP. }
iIntros "_". wp_pures. iApply twp_wp.
iApply (twp_map_list snd with "[//]"); last by iIntros "_"; iApply "post".
apply/Forall_forall => - [P x] _. iIntros "%Ψ _ post". wp_pures.
by iApply "post".
Qed.

Lemma selected_app {B} f (rs1 rs2 : list (term * B)) :
  selected f (rs1 ++ rs2) = selected f rs1 ++ selected f rs2.
Proof.
rewrite /selected; elim: rs1 => [|r rs1 IH] //=.
by case: (f r.1) => //=; rewrite IH.
Qed.

Lemma big_sepL_selected {B} (φ : term → Prop) `{!∀ P, Decision (φ P)}
    (Ψ : B → iProp) (rs : list (term * B)) :
  ([∗ list] r ∈ rs, ⌜φ r.1⌝ → Ψ r.2) -∗
  [∗ list] x ∈ selected (λ P, bool_decide (φ P)) rs, Ψ x.
Proof.
rewrite /selected; elim: rs => [|[P x] rs IH] /=; first by iIntros.
iIntros "[h hs]". case: (bool_decide_reflect (φ P)) => [e|_] /=.
- iSplitL "h"; [by iApply "h"|by iApply IH].
- by iApply IH.
Qed.

(* What a party receives from its peer: the peer's commitment to the key.  Each
   party only commits in the sessions that it runs with the other. *)
Definition agree_pred γaw γbw P_a P_b si rl : iProp :=
  (if rl is Resp then ⌜si_resp si = P_b⌝ → committed γaw (si_key si)
   else ⌜si_init si = P_a⌝ → committed γbw (si_key si))%I.

(* A key of a session of role [rl] with vetted keys, owned through the
   session's share. *)
Definition owned rl k : iProp := ∃ si,
  ⌜k = si_key si⌝ ∗ ⌜vetted_si si⌝ ∗ term_token (si_share_of rl si) (↑gameN).

Lemma owned_excl rl k : owned rl k -∗ owned rl k -∗ False.
Proof.
iIntros "(%si1 & -> & %v1 & tok1) (%si2 & %e & %v2 & tok2)".
move/term_of_senc_key_inj: e => e.
have ss1 : resp_session si1.
  case: v1 => [p_a [x_a [p_b [x_b ->]]]].
  by exists p_a, (TExp g x_a), p_b, x_b.
have esi := resp_session_key_inj ss1 v2 e; subst si2.
iDestruct (term_token_disj with "tok1 tok2") as %dis.
pose proof (nclose_non_empty gameN). set_solver.
Qed.

Lemma owned_NoDup rl ks : ([∗ list] k ∈ ks, owned rl k) -∗ ⌜NoDup ks⌝.
Proof. iApply excl_NoDup. iIntros "!> %k". iApply owned_excl. Qed.


(** Alice contacts whatever identity the attacker names, and records the peer
    and the key of each session. *)
Definition alice_session : val := λ: "c" "p_a" "P_a",
  let: "P" := recv "c" in
  bind: "k" := initiator "c" "p_a" "P_a" "P" (Tag gameN) in
  SOME ("P", "k").

Lemma wp_alice_session c γa γaw γbw p_a p_b q :
  channel c -∗
  cryptis_ctx -∗
  hmqv_ctx -∗
  hmqv_pred gameN (agree_pred γaw γbw (TExp g p_a) (TExp g p_b))
    (λ _, False)%I -∗
  hmqv_key p_a -∗
  hmqv_key p_b -∗
  □ (public p_a ↔ ▷ False) -∗
  □ (public p_b ↔ ▷ False) -∗
  ledger (gameN.@"alice") γa γaw -∗
  commits γa q ∅ -∗
  WP alice_session c p_a (TExp g p_a)
    {{ session_res
         (λ ras : list (term * term), commits γa q
                   (list_to_set (selected (λ P, bool_decide (P = TExp g p_b))
                                   ras)))
         (λ r : term * term,
            ⌜r.1 = TExp g p_b⌝ → committed γbw r.2 ∗ owned Init r.2)
    }}.
Proof.
iIntros "#? #? #? #? #key_a #key_b #s_pa #s_pb #led frag". wp_lam. wp_pures.
wp_apply wp_recv => //. iIntros "%P #p_P".
wp_pures. iApply wp_fupd.
wp_apply (wp_initiator _ _ _ _ _ _
            (λ si, commits γa q (if bool_decide (P = TExp g p_b)
                                 then {[si_key si : term]} else ∅) ∗
                   term_token (si_init_share si) (⊤ ∖ ↑hmqvN))%I
            (commits γa q ∅) with "[] [frag]")
  as "%r [[-> frag]|(%x_a & %X_b & -> & #sess & [frag tok] & gift)]".
- by iFrame "#".
- iSplit; first iExact "frag".
  iIntros "%x_a %X_b tok".
  case: (bool_decide_reflect (P = TExp g p_b)) => [eP|nP].
  + iMod (commit _ _ _ _ (si_key (init_si p_a x_a P X_b)) with "led frag")
      as "[frag #w]".
    iModIntro. iFrame "frag tok". by iIntros "_".
  + iModIntro. iFrame "frag tok". iIntros "%eP". by case: nP.
- wp_pures. iModIntro. iExists None. by iFrame.
- set si := init_si p_a x_a P X_b.
  iAssert (◇ (⌜P = TExp g p_b⌝ →
              committed γbw (si_key si) ∗ owned Init (si_key si)))%I
    with "[gift tok]" as ">rec".
  { case: (decide (P = TExp g p_b)) => [eP|nP]; last first.
      by iIntros "!> %eP"; case: nP.
    have eP' : si_static (swap_role Init) si = TExp g p_b by rewrite /si /=.
    iAssert (compromised Init si -∗ ◇ False)%I as "nc".
    { iIntros "#comp".
      iDestruct (session_compromised with "sess comp") as "[_ #l]".
      iMod ("l" $! p_b with "[//] key_b") as "#p".
      iAssert (▷ False)%I as ">[]". by iApply "s_pb". }
    iDestruct (session_vetted with "sess") as "[#comp|%vs]".
      by iMod ("nc" with "comp") as "[]".
    iDestruct "gift" as "[#comp|w]".
      by iMod ("nc" with "comp") as "[]".
    iIntros "!> _". iSplitR "tok"; first by iApply "w".
    iExists si. do 2!iSplit => //.
    iApply (term_token_drop with "tok"). solve_ndisj. }
  wp_pures. iModIntro. iExists (Some (P, si_key si : term)). iSplit => //=.
  iFrame "rec". rewrite /selected /=.
  case: (bool_decide (P = TExp g p_b)) => /=;
    rewrite ?union_empty_r_L; iExact "frag".
Qed.

(** Bob answers any identity, and records the peer and the key of each session,
    along with whether the peer confirmed it. *)
Definition bob_session : val := λ: "c" "p_b" "P_b",
  let: "m1" := responder_listen "c" in
  let: "X" := Fst "m1" in
  let: "P" := Snd "m1" in
  let: "σ" := responder_accept "c" "p_b" "P_b" "X" "P" (Tag gameN) in
  let: "k" := session_key "σ" in
  let: "r" := responder_finish "c" "σ" (Tag gameN) in
  SOME ("P", ("k", match: "r" with NONE => #false | SOME <> => #true end)).

Lemma wp_bob_session c γb γaw γbw p_a p_b q :
  channel c -∗
  cryptis_ctx -∗
  hmqv_ctx -∗
  hmqv_pred gameN (agree_pred γaw γbw (TExp g p_a) (TExp g p_b))
    (λ _, False)%I -∗
  hmqv_key p_a -∗
  hmqv_key p_b -∗
  □ (public p_a ↔ ▷ False) -∗
  □ (public p_b ↔ ▷ False) -∗
  ledger (gameN.@"bob") γb γbw -∗
  commits γb q ∅ -∗
  WP bob_session c p_b (TExp g p_b)
    {{ session_res
         (λ rbs : list (term * (term * bool)), commits γb q
                   (list_to_set (map fst
                      (selected (λ P, bool_decide (P = TExp g p_a)) rbs))))
         (λ r : term * (term * bool), ⌜r.1 = TExp g p_a⌝ →
               if r.2.2 then committed γaw r.2.1 ∗ owned Resp r.2.1
               else True) }}.
Proof.
iIntros "#? #? #? #? #key_a #key_b #s_pa #s_pb #led frag". wp_lam. wp_pures.
wp_apply wp_responder_listen; first by iSplit.
iIntros "%X %P [#p_X #p_P]". wp_pures.
wp_apply (wp_responder_accept _ P X p_b _ _ _
            (λ si, commits γb q (if bool_decide (P = TExp g p_a)
                                 then {[si_key si : term]} else ∅) ∗
                   term_token (si_resp_share si) (⊤ ∖ ↑hmqvN))%I
            with "[frag]").
{ iFrame "#". iIntros "%x_b tok".
  case: (bool_decide_reflect (P = TExp g p_a)) => [eP|nP].
  - iMod (commit _ _ _ _ (si_key (resp_si P X p_b x_b)) with "led frag")
      as "[frag #w]".
    iModIntro. iFrame "frag tok". by iIntros "_".
  - iModIntro. iFrame "frag tok". iIntros "%eP". by case: nP. }
iIntros "%x_b (state & frag & tok)".
set si := resp_si P X p_b x_b.
wp_pures. wp_apply wp_session_key. wp_pures.
wp_apply (wp_responder_finish with "[$state]"); first by iFrame "#".
iIntros "%r [->|(-> & #sess & gift)]".
- wp_pures. iModIntro. iExists (Some (P, (si_key si : term, false))).
  iSplit => //=. iSplitL "frag"; last by iIntros "_".
  rewrite /selected /=. case: (bool_decide (P = TExp g p_a)) => /=;
    rewrite ?union_empty_r_L; iExact "frag".
- iAssert (◇ (⌜P = TExp g p_a⌝ →
              committed γaw (si_key si) ∗ owned Resp (si_key si)))%I
    with "[gift tok]" as ">rec".
  { case: (decide (P = TExp g p_a)) => [eP|nP]; last first.
      by iIntros "!> %eP"; case: nP.
    have eP' : si_static (swap_role Resp) si = TExp g p_a by rewrite /si /=.
    iAssert (compromised Resp si -∗ ◇ False)%I as "nc".
    { iIntros "#comp".
      iDestruct (session_compromised with "sess comp") as "[_ #l]".
      iMod ("l" $! p_a with "[//] key_a") as "#p".
      iAssert (▷ False)%I as ">[]". by iApply "s_pa". }
    iDestruct (session_vetted with "sess") as "[#comp|%vs]".
      by iMod ("nc" with "comp") as "[]".
    iDestruct "gift" as "[#comp|w]".
      by iMod ("nc" with "comp") as "[]".
    iIntros "!> _". iSplitR "tok"; first by iApply "w".
    iExists si. do 2!iSplit => //.
    iApply (term_token_drop with "tok"). solve_ndisj. }
  wp_pures. iModIntro. iExists (Some (P, (si_key si : term, true))).
  iSplit => //=. iFrame "rec".
  rewrite /selected /=. case: (bool_decide (P = TExp g p_a)) => /=;
    rewrite ?union_empty_r_L; iExact "frag".
Qed.

Definition game : val := λ: "c",
  let: "k_a" := mk_lt_key #() in
  let: "k_b" := mk_lt_key #() in
  let: "p_a" := Fst "k_a" in
  let: "P_a" := Snd "k_a" in
  let: "p_b" := Fst "k_b" in
  let: "P_b" := Snd "k_b" in
  send "c" "P_a";;
  send "c" "P_b";;
  let: "res" :=
    sessions "c" (λ: <>, alice_session "c" "p_a" "P_a") |||
    sessions "c" (λ: <>, bob_session "c" "p_b" "P_b") in
  let: "ks_a" := select (λ: "P", eq_term "P" "P_b") (Fst "res") in
  let: "rs_b" := select (λ: "P", eq_term "P" "P_a") (Snd "res") in
  let: "ans_b" := answered "rs_b" in
  let: "conf_b" := confirmed "rs_b" in
  assert: (all_in "conf_b" "ks_a" && all_in "ks_a" "ans_b" &&
           no_dups "ks_a" && no_dups "conf_b").

Lemma wp_game c :
  cryptis_ctx -∗
  channel c -∗
  hmqv_ctx -∗
  hmqv_token ⊤ -∗
  WP game c {{ _, True }}.
Proof.
iIntros "#ctx #chan #? tok"; rewrite /game; wp_pures.
wp_apply wp_mk_lt_key => //.
iIntros "%p_a (#key_a & s_pa & #p_Pa & _)". wp_pures.
wp_apply wp_mk_lt_key => //.
iIntros "%p_b (#key_b & s_pb & #p_Pb & _)". wp_pures.
iMod (freeze_secret with "s_pa") as "#s_pa".
iMod (freeze_secret with "s_pb") as "#s_pb".
iMod (ledger_alloc (gameN.@"alice")) as (γa γaw) "[#led_a frag_a]".
iMod (ledger_alloc (gameN.@"bob")) as (γb γbw) "[#led_b frag_b]".
iMod (hmqv_pred_set gameN (agree_pred γaw γbw (TExp g p_a) (TExp g p_b))
        (λ _, False)%I with "tok") as "[#? _]"; first solve_ndisj.
wp_apply wp_send => //. wp_pures.
wp_apply wp_send => //. wp_pures.
wp_apply (wp_par
  (λ v, ∃ ras : list (term * term), ⌜v = repr ras⌝ ∗
     commits γa 1
       (list_to_set (selected (λ P, bool_decide (P = TExp g p_b)) ras)) ∗
     [∗ list] r ∈ ras, ⌜r.1 = TExp g p_b⌝ →
                       committed γbw r.2 ∗ owned Init r.2)%I
  (λ v, ∃ rbs : list (term * (term * bool)), ⌜v = repr rbs⌝ ∗
     commits γb 1
       (list_to_set (map fst
          (selected (λ P, bool_decide (P = TExp g p_a)) rbs))) ∗
     [∗ list] r ∈ rbs, ⌜r.1 = TExp g p_a⌝ →
       if (r : term * (term * bool)).2.2 then
         committed γaw r.2.1 ∗ owned Resp r.2.1
       else True)%I
  with "[frag_a] [frag_b]").
- wp_pures.
  iApply (wp_sessions _ _
            (λ q (ras : list (term * term)), commits γa q
               (list_to_set (selected (λ P, bool_decide (P = TExp g p_b))
                               ras)))
            with "chan [] [] [] frag_a").
  + iIntros "!> %q frag". by iApply commits_split.
  + iIntros "!> %q %ras1 %ras2 f1 f2". rewrite selected_app list_to_set_app_L.
    by iApply (commits_join with "f1 f2").
  + iIntros "!> %q frag". wp_pures. by iApply wp_alice_session.
- wp_pures.
  iApply (wp_sessions _ _
            (λ q (rbs : list (term * (term * bool))), commits γb q
               (list_to_set (map fst
                  (selected (λ P, bool_decide (P = TExp g p_a)) rbs))))
            with "chan [] [] [] frag_b").
  + iIntros "!> %q frag". by iApply commits_split.
  + iIntros "!> %q %rbs1 %rbs2 f1 f2".
    rewrite selected_app map_app list_to_set_app_L.
    by iApply (commits_join with "f1 f2").
  + iIntros "!> %q frag". wp_pures. by iApply wp_bob_session.
- iIntros "%v1 %v2 [(%ras & -> & frag_a & recs_a)
                    (%rbs & -> & frag_b & recs_b)] !>".
  iDestruct (big_sepL_selected (φ := λ P, P = TExp g p_b)
               (λ k, committed γbw k ∗ owned Init k)%I
               with "recs_a") as "recs_a".
  iDestruct (big_sepL_selected (φ := λ P, P = TExp g p_a)
               (λ x : term * bool,
                  if x.2 then committed γaw x.1 ∗ owned Resp x.1 else True)%I
               with "recs_b") as "recs_b".
  iDestruct (big_sepL_confirmed (λ k, committed γaw k ∗ owned Resp k)%I
               with "recs_b") as "recs_b".
  rewrite !big_sepL_sep.
  iDestruct "recs_a" as "[ws_a owns_a]". iDestruct "recs_b" as "[ws_b owns_b]".
  iDestruct (owned_NoDup with "owns_a") as %nd_a.
  iDestruct (owned_NoDup with "owns_b") as %nd_b.
  iMod (commits_full with "led_a frag_a ws_b") as %sub_a.
  iMod (commits_full with "led_b frag_b ws_a") as %sub_b.
  wp_pures.
  wp_apply (wp_select (f := λ P, bool_decide (P = TExp g p_b))) => //.
  { move=> P. iIntros "%Ψ _ post". wp_pures. iApply wp_eq_term.
    by iApply "post". }
  iIntros "_". wp_pures.
  wp_apply (wp_select (f := λ P, bool_decide (P = TExp g p_a))) => //.
  { move=> P. iIntros "%Ψ _ post". wp_pures. iApply wp_eq_term.
    by iApply "post". }
  iIntros "_". wp_pures.
  wp_apply wp_answered => //. iIntros "_". wp_pures.
  wp_apply wp_confirmed => //. iIntros "_". wp_pures.
  wp_apply wp_assert.
  wp_apply wp_all_in => //.
  { apply: (Forall_impl _ _ _ sub_a) => k. by rewrite elem_of_list_to_set. }
  iIntros "_". wp_pures.
  wp_apply wp_all_in => //.
  { apply: (Forall_impl _ _ _ sub_b) => k. by rewrite elem_of_list_to_set. }
  iIntros "_". wp_pures.
  wp_apply wp_no_dups => //. iIntros "_". wp_pures.
  by wp_apply wp_no_dups.
Qed.

End Game.

Definition F : gFunctors :=
  #[heapΣ; spawnΣ; cryptisΣ; hmqvΣ; commitΣ].

Lemma hmqv_agreement σ₁ σ₂ (v : val) t₂ e₂ :
  rtc erased_step ([run_network game], σ₁) (t₂, σ₂) →
  e₂ ∈ t₂ →
  not_stuck e₂ σ₂.
Proof.
have ? : heapGpreS F by apply _.
apply (adequate_not_stuck NotStuck _ _ (λ v _, True)) => //.
apply: cryptis_adequacy.
iIntros (? ? c) "#ctx #chan (_ & _ & _ & hash)".
iMod (hmqvGS_alloc with "hash") as (?) "(#? & tok & _)"; eauto.
by iApply (wp_game with "ctx chan [//] tok").
Qed.
