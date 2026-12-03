From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From iris.algebra Require Import agree auth csum gset gmap excl frac.
From iris.algebra Require Import reservation_map.
From iris.heap_lang Require Import notation proofmode.
From cryptis Require Import lib.
From cryptis Require Import role cryptis primitives tactics.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(*

HMQV-C, the three-message variant of HMQV.  Each party [i] has a long-term
key pair [p_i, P_i = g^p_i]; the public keys stand in for the identities.

  A --> B: g^a; P_A
  B --> A: g^b; H(σ, N)
  A --> B: H'(σ, N)
  return derive_key (H''(σ))

where σ is the HMQV secret computed from the parties' long-term and ephemeral
keys by [hmqv_ke] (cf. [cryptis.examples.hmqv.proofs.key.hmqv_K]).  The
ephemeral private keys are deleted right away.  Checking the hashes H(σ, N) and
H'(σ, N) proves that the other party was also capable of computing σ, hence
that the key is authentic.  The namespace [N] is a _usage_ tag that allows us
to distinguish different uses of the protocol, as in ISO-DH.  As in the paper,
the parties validate none of the keys they receive: the authenticators bind the
keys of a session whose peer long-term key is honest, whatever long-term key
the other party used for its own peer
(cf. [cryptis.examples.hmqv.proofs.key.hmqv_K_apart_neq_1] and
[cryptis.examples.hmqv.proofs.key.hmqv_K_inj_cross]).

*)

Definition hmqvN := nroot.@"hmqv".

Definition H (c : string) : val := λ: "xs",
  hash (tag (Tag $ hmqvN.@c) (term_of_list "xs")).
Definition g := (TInt 0).

(* OPAQUE computes its key with it too. *)
Definition hmqv_ke N (t_a t_b : string) : val :=
  λ: "p_a" "x_a" "P_a" "X_a" "P_b" "X_b",
  let: "m_a" := hash (tag (Tag $ N.@t_a) (term_of_list ["X_a"; "P_b"])) in
  let: "m_b" := hash (tag (Tag $ N.@t_b) (term_of_list ["X_b"; "P_a"])) in
  let: "Y" := tgmul "X_b" (texp "P_b" "m_b") in
  texp "Y" (tadd "x_a" (tmul "m_a" "p_a")).

Definition mk_lt_key : val := λ: <>,
  let: "p" := mk_nonce #() in
  ("p", texp g "p").

Definition session_key : val := λ: "σ",
  derive_senc_key (H "key" ["σ"]).

Definition initiator : val := λ: "c" "p_a" "P_a" "P_b" "N",
  let: "x_a" := mk_nonce #() in
  let: "X_a" := texp g "x_a" in
  send "c" (term_of_list ["X_a"; "P_a"]);;
  bind: "m2" := list_of_term (recv "c") in
  list_match: ["X_b"; "A_b"] := "m2" in
  let: "σ" :=
    hmqv_ke hmqvN "init" "resp" "p_a" "x_a" "P_a" "X_a" "P_b" "X_b" in
  guard: eq_term "A_b" (H "m2" ["σ"; "N"]) in
  send "c" (H "m3" ["σ"; "N"]);;
  SOME (session_key "σ").

(* Nothing ties a claimed long-term key to its owner, so whether to confirm
   with the identity received here is the caller's decision. *)
Definition responder_listen : val := λ: "c",
  do_until (λ: <>,
    bind: "m1" := list_of_term (recv "c") in
    list_match: ["X_a"; "P_a"] := "m1" in
    SOME ("X_a", "P_a")).

(* The responder's key is fixed once it has answered, and the last message only
   confirms it, so a caller may use the key before [responder_finish]. *)
Definition responder_accept : val := λ: "c" "p_b" "P_b" "X_a" "P_a" "N",
  let: "x_b" := mk_nonce #() in
  let: "X_b" := texp g "x_b" in
  let: "σ" :=
    hmqv_ke hmqvN "resp" "init" "p_b" "x_b" "P_b" "X_b" "P_a" "X_a" in
  send "c" (term_of_list ["X_b"; H "m2" ["σ"; "N"]]);;
  "σ".

Definition responder_finish : val := λ: "c" "σ" "N",
  let: "A_a" := recv "c" in
  guard: eq_term "A_a" (H "m3" ["σ"; "N"]) in
  SOME (session_key "σ").

Definition responder_confirm : val := λ: "c" "p_b" "P_b" "X_a" "P_a" "N",
  let: "σ" := responder_accept "c" "p_b" "P_b" "X_a" "P_a" "N" in
  responder_finish "c" "σ" "N".

