From stdpp Require Import base gmap.
From mathcomp Require Import ssreflect.
From stdpp Require Import namespaces.
From iris.algebra Require Import agree auth csum gset gmap excl frac.
From iris.heap_lang Require Import notation proofmode.
From Stdlib Require Import ZArith Lia Field.
From cryptis Require Import lib term cryptis primitives tactics.
From cryptis.lib Require Import dh list_sort poly poly_gcd poly_restrict frac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * HMQV key exchange

    HQMV is an authenticated version of Diffie-Hellman key exchange.  Each party
    [i] holds a pair of long-term keys: a private key [p_i] and a public key
    [P_i = g^p_i], where [g] is a generator of the Diffie-Hellman group.  If [i]
    wants to exchange a key with [j], they proceed as follows:

             X_i, P_i
        i ----------------> j

             X_j, P_j
        i <---------------- j


    where each [X = g^x] is an _ephemeral_ public key generated from a fresh
    private key [x].  Each party can compute the shared key [K], where

        K   = (X_j P_j^m_j) ^ (x_i + m_i · p_i)
            = (X_i P_i^m_i) ^ (x_j + m_j · p_j)

        m_i = H(t_i, X_i, P_j)
        m_j = H(t_j, X_j, P_i),

    and [t_i] and [t_j] are a pair of fixed, distinct tags used to disambiguate
    the multipliers [m_i] and [m_j].  This key can only be computed by knowing
    the long-term and ephemeral private keys belonging to one of the parties, so
    any communication that uses this key is implicitly authenticated.

    This file establishes basic results about the HMQV key exchange formula.
    Exponents form a field, so the key raises [Y_j = X_j P_j^m_j] to the
    scalar [x_i + m_i ⋅ p_i] ([hmqv_s]), and the proofs compare the
    logarithms of keys ([log]) as fractions.


    [hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b] computes the key formula from the
    tags, a party's private keys [p_a] and [x_a], its own public keys [P_a] and
    [X_a] and the peer's public keys [P_b] and [X_b].  The multipliers are
    [hmqv_m t X P = H(t, X, P)].  We prove the following properties:

    - [hmqv_K_sym]: [hmqv_K] produces the same key for the two parties.  This
      property allows them to agree on a shared session key.

    - [hmqv_K_inj']: if a party's peer long-term key is vetted, its session
      key [K] and that of a party of the other role determine which long-term
      and ephemeral keys were used.  The other party may have accepted any
      long-term key for its peer, as long as that key is not the group
      identity or the other party's ephemeral private key is [apart]: it is
      not its long-term one and does not occur in a denominator of the
      logarithm of the share it received.  The latter holds for any public
      share while the ephemeral private key is secret
      ([public_den_ephemeral]).  If the agents' long-term keys represent their
      identity, this means that the key binds who participated in the key
      exchange, an authentication guarantee.

    - [hmqv_K_inj]: two keys of the same role, if neither they nor the claimed
      peer long-term keys are the group identity (as with a vetted long-term
      key, [hmqv_K_neq_unit]), have the same private keys and the same claimed
      peer long-term key, but not necessarily the same peer ephemeral: a rogue
      long-term key [(X_b ⋅ X_b'⁻¹)^(1/(m_b' - m_b))] makes two peer
      ephemerals give the same key for one ephemeral private key.  Thus, if
      ephemeral keys are used only once, the key determines the session.
      [hmqv_K_inj_vetted]: a vetted peer long-term key also binds the peer
      ephemeral.

    - [hmqv_K_unit]: if the session key is the group identity, then so is the
      base [hmqv_Y] that the party exponentiated, whatever (unvetted) peer keys
      it used.

    - [hmqv_K_inj_base]: for a fixed claimed long-term key [P_b], the key
      determines the base [hmqv_Y] the initiator exponentiated, whatever
      (unvetted) peer ephemeral it used.

    - [hmqv_K_inj_counterexample]: excluding a trivial key is not enough to
      bind an unvetted peer: two different peer-key pairs, one of them with
      [P_b = 1], yield the same key [≠ 1].

    - [public_hmqv_K_honest]: a forward secrecy guarantee. A key exchanged by
      two honest parties can only be compromised if one of the parties had both
      long-term and ephemeral secret keys compromised eventually.

    - [public_hmqv_K_forged]: suppose that an honest party [i] attempts to
      authenticate with another party [j], but ends up contacting a dishonest
      party pretending to be [j].  The exchanged session key will only be public
      if either [j]'s long-term secret key was compromised or if [i] had both
      long-term and ephemeral secret keys compromised.  This is a form of
      resistance against key compromise impersonation (KCI) attacks: knowledge
      of [i]'s long-term secret key is not enough for a malicious party to trick
      [i] into believing that they are talking to an honest party [j].

    Whether a private key is secret is up to its owner; the lemmas only assume
    the DH exponent predicate [hmqv_key] and conclude which keys are public.
    [ephemeral x] adds that [x] never leaks, as for an ephemeral private key
    deleted right away.

*)

(** ** Prime linear polynomials *)

Section LinPrime.

Context {T : Type} `{EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}.

Local Abbreviation poly := (Poly.poly T).

Add Ring lin_poly_ring : (Poly.poly_ring_theory (T := T)).

Implicit Types (x y : T) (p q s : poly).

#[local] Lemma var_vpow x : Poly.var x = Poly.mono (Poly.vpow x 1).
Proof.
rewrite Poly.varE; congr Poly.mono.
apply: MSet.count_inj => y; rewrite PolyGcd.count_vpow MSet.count_singleton.
by case: bool_decide.
Qed.

#[local] Lemma deg_var_ne y x : y ≠ x → Poly.deg y (Poly.var x) = 0.
Proof. by move=> ne; rewrite PolyGcd.deg_var bool_decide_eq_false_2. Qed.

(** A polynomial of degree at most one in [x], whose coefficient of [x] is one,
    is prime: if it divides a product but not one factor, it divides the
    other. *)
#[local] Lemma lin_dvd_mul x s a b :
  Poly.deg x s ≤ 1 → Poly.coeffx x 1 s = Poly.one →
  PolyGcd.dvd s (a * b)%P → ¬ PolyGcd.dvd s b → PolyGcd.dvd s a.
Proof.
move=> ds cs sab nsb.
have ns : s ≠ Poly.zero.
  by move=> es; apply: Poly.one_neq0; rewrite -cs es PolyGcd.coeffx_zero.
apply: (PolyGcd.euclid s b a); last by rewrite (comm Poly.mul b a).
move=> u [v Ev] ub.
have nu : u ≠ Poly.zero.
  by move=> eu; apply: ns; rewrite Ev eu (left_absorb Poly.zero Poly.mul).
have nv : v ≠ Poly.zero.
  by move=> ev; apply: ns; rewrite Ev ev (right_absorb Poly.zero Poly.mul).
have D : Poly.deg x u + Poly.deg x v ≤ 1 by rewrite -PolyGcd.deg_mul // -Ev.
have unit w : Poly.deg x w = 0 → PolyGcd.dvd w s → PolyGcd.dvd w Poly.one.
  by move=> dw ws; rewrite -cs; apply: PolyGcd.dvd_coeffx.
case: (Nat.eq_dec (Poly.deg x u) 0) => du; first by apply: unit => //; exists v.
have dv : Poly.deg x v = 0 by lia.
have vs : PolyGcd.dvd v s by exists u; rewrite Ev; ring.
case: (PolyGcd.unit_pm1 _ (unit v dv vs)) => ev.
- by case: nsb; rewrite Ev ev (right_id Poly.one Poly.mul).
- case: nsb; case: ub => w Ew; exists (- w)%P; rewrite Ev ev Ew; ring.
Qed.

#[local] Lemma ndvd_deg y s q :
  Poly.deg y s ≠ 0 → Poly.deg y q = 0 → q ≠ Poly.zero → ¬ PolyGcd.dvd s q.
Proof. by move=> ds dq nq /(PolyGcd.dvd_deg y _ _ nq); lia. Qed.

#[local] Lemma coeffx_lin0 m A C :
  Poly.deg m A = 0 → Poly.coeffx m 0 (A + C * Poly.var m)%P = A.
Proof.
move=> dA; rewrite PolyGcd.coeffx_add (PolyGcd.coeffx0_free _ _ dA).
rewrite var_vpow PolyGcd.coeffx_shift.
by rewrite bool_decide_eq_false_2 ?(right_id Poly.zero Poly.add) //; lia.
Qed.

#[local] Lemma coeffx_lin1 m A C :
  Poly.deg m A = 0 → Poly.deg m C = 0 →
  Poly.coeffx m 1 (A + C * Poly.var m)%P = C.
Proof.
move=> dA dC; rewrite PolyGcd.coeffx_add PolyGcd.coeffx_above; last by lia.
rewrite var_vpow PolyGcd.coeffx_shift bool_decide_eq_true_2 /=; last by lia.
by rewrite (left_id Poly.zero Poly.add) (PolyGcd.coeffx0_free _ _ dC).
Qed.

(** The exponent [a + b ⋅ c] of a key, in its atoms. *)
#[local] Lemma lin_free y a b c :
  y ≠ a → y ≠ b → y ≠ c →
  Poly.deg y (Poly.var a + Poly.var b * Poly.var c)%P = 0.
Proof.
move=> ya yb yc.
pose proof (PolyGcd.deg_add_le y (Poly.var a) (Poly.var b * Poly.var c)%P)
  as h; move: h.
by rewrite deg_var_ne // PolyGcd.deg_mul0 ?deg_var_ne //; lia.
Qed.

#[local] Lemma lin_head x b c :
  x ≠ b → x ≠ c →
  Poly.deg x (Poly.var x + Poly.var b * Poly.var c)%P ≤ 1 ∧
  Poly.coeffx x 1 (Poly.var x + Poly.var b * Poly.var c)%P = Poly.one.
Proof.
move=> xb xc; have d0 : Poly.deg x (Poly.var b * Poly.var c)%P = 0.
  by apply: PolyGcd.deg_mul0; apply: deg_var_ne.
split.
- pose proof (PolyGcd.deg_add_le x (Poly.var x) (Poly.var b * Poly.var c)%P)
    as h; move: h.
  rewrite d0 PolyGcd.deg_var bool_decide_eq_true_2 //; lia.
- rewrite PolyGcd.coeffx_add.
  rewrite (PolyGcd.coeffx_above x 1 (Poly.var b * Poly.var c)%P);
    last by rewrite d0; lia.
  rewrite var_vpow PolyGcd.coeffx_vpow bool_decide_eq_true_2 //.
  exact: (right_id Poly.zero Poly.add).
Qed.

#[local] Lemma lin_mid_neq0 x a c :
  x ≠ a → x ≠ c →
  Poly.deg x (Poly.var a + Poly.var x * Poly.var c)%P ≠ 0 ∧
  (Poly.var a + Poly.var x * Poly.var c)%P ≠ Poly.zero.
Proof.
move=> xa xc.
have e : Poly.coeffx x 1 (Poly.var a + Poly.var x * Poly.var c)%P =
         Poly.var c.
  rewrite (comm Poly.mul (Poly.var x) (Poly.var c)) coeffx_lin1 //;
    exact: deg_var_ne.
split.
- move=> d; apply: (PolyGcd.var_neq0 c); rewrite -e.
  apply: PolyGcd.coeffx_above; lia.
- move=> z; apply: (PolyGcd.var_neq0 c).
  by rewrite -e z PolyGcd.coeffx_zero.
Qed.

(** If [s2] is prime and [x] is absent from [D], the equation
    [(A / B + vb ⋅ m) ⋅ s1 = N / D ⋅ s2] between fractions in lowest terms is
    impossible when [m] is absent from [A / B], [vb] and [s2], and [s2] has an
    atom [w] that [s1] and [vb] lack. *)
#[local] Lemma lin_core (A B Nn D s1 s2 vb : poly) x w m :
  Poly.deg x s2 ≤ 1 → Poly.coeffx x 1 s2 = Poly.one →
  Poly.deg w s2 ≠ 0 → Poly.deg m s2 = 0 →
  Poly.deg x D = 0 → D ≠ Poly.zero →
  s1 ≠ Poly.zero → Poly.deg w s1 = 0 →
  vb ≠ Poly.zero → Poly.deg w vb = 0 → Poly.deg m vb = 0 →
  Poly.deg m A = 0 → Poly.deg m B = 0 →
  (∀ u, PolyGcd.dvd u A → PolyGcd.dvd u B → PolyGcd.dvd u Poly.one) →
  ((A + vb * B * Poly.var m) * s1 * D = Nn * s2 * B)%P → False.
Proof.
move=> dx cx dw dm dD nD ns1 ds1 nvb dvb dmvb dA dB cop E.
have ndx : Poly.deg x s2 ≠ 0.
  by move=> e; apply: Poly.one_neq0; rewrite -cx PolyGcd.coeffx_above //; lia.
have s2F : PolyGcd.dvd s2 (A + vb * B * Poly.var m)%P.
  have h : PolyGcd.dvd s2 ((A + vb * B * Poly.var m) * s1 * D)%P.
    by rewrite E; exists (Nn * B)%P; ring.
  have h1 := lin_dvd_mul dx cx h (ndvd_deg ndx dD nD).
  exact: lin_dvd_mul dx cx h1 (ndvd_deg dw ds1 ns1).
have dmC : Poly.deg m (vb * B)%P = 0 by apply: PolyGcd.deg_mul0.
have sA : PolyGcd.dvd s2 A.
  by have := PolyGcd.dvd_coeffx m 0 _ _ dm s2F; rewrite coeffx_lin0.
have sB : PolyGcd.dvd s2 B.
  have := PolyGcd.dvd_coeffx m 1 _ _ dm s2F; rewrite coeffx_lin1 // => h.
  apply: (lin_dvd_mul dx cx _ (ndvd_deg dw dvb nvb)).
  by rewrite (comm Poly.mul B vb).
exact: (ndvd_deg dw (PolyGcd.deg_one w) Poly.one_neq0) (cop _ sA sB).
Qed.

End LinPrime.

Section HMQV.

Variable N : namespace.
Variable g : term.

Add Field hmqv_field : (Frac.frac_field_theory (T := term)).

(** The multiplier of a party whose ephemeral public key is [X] and whose peer
    has long-term public key [P]. *)

Definition hmqv_m (t : string) (X P : term) : term :=
  THash (Spec.tag (Tag $ N.@t) (Spec.of_list [X; P])).

#[local] Lemma hmqv_m_inj t t' X X' P P' :
  hmqv_m t X P = hmqv_m t' X' P' → t = t' ∧ X = X' ∧ P = P'.
Proof.
rewrite /hmqv_m => - [] /Spec.tag_inj [] /Tag_inj c /Spec.of_list_inj [] -> ->.
by case: (ndot_inj _ _ _ _ c).
Qed.

#[local] Lemma tsize_hmqv_m_lt t X P : tsize X < tsize (hmqv_m t X P).
Proof.
rewrite /hmqv_m [Spec.tag]unlock.
have e : tsize (THash (TPair (Tag (N.@t)) (Spec.of_list [X; P])))
       = S (S (tsize (Tag (N.@t)) + tsize (Spec.of_list [X; P]))).
  by rewrite [tsize (THash _)]tsize_eq [tsize (TPair _ _)]tsize_eq.
rewrite e.
have X_in : X ∈ [X; P] by set_solver.
have := Spec.of_list_tsize X_in; lia.
Qed.

#[local] Lemma tsize_hmqv_m_lt2 t X P : tsize P < tsize (hmqv_m t X P).
Proof.
rewrite /hmqv_m [Spec.tag]unlock.
have e : tsize (THash (TPair (Tag (N.@t)) (Spec.of_list [X; P])))
       = S (S (tsize (Tag (N.@t)) + tsize (Spec.of_list [X; P]))).
  by rewrite [tsize (THash _)]tsize_eq [tsize (TPair _ _)]tsize_eq.
rewrite e.
have P_in : P ∈ [X; P] by set_solver.
have := Spec.of_list_tsize P_in; lia.
Qed.

#[local] Lemma hmqv_m_Nmod t X P : negb (is_mod (hmqv_m t X P)).
Proof. by rewrite /hmqv_m. Qed.

Definition hmqv_Y (t_b : string) (P_a P_b X_b : term) : term :=
  TGMul X_b (TExp P_b (hmqv_m t_b X_b P_a)).

(** The scalar [x + m⋅p]. *)
Definition hmqv_s (m p x : term) : term := TSum x (TMul m p).

Definition hmqv_K (t_a t_b : string) (p_a x_a P_a X_a P_b X_b : term) : term :=
  TExp (hmqv_Y t_b P_a P_b X_b) (hmqv_s (hmqv_m t_a X_a P_b) p_a x_a).

(** ** Fractions and atoms *)

#[local] Lemma free_nonce t X P (n : nonce) : hmqv_m t X P ∉ atoms (TNonce n).
Proof. exact: not_elem_of_atoms_atom. Qed.

#[local] Lemma free_hmqv_s t X P m (p x : nonce) :
  hmqv_m t X P ≠ m → negb (is_mod m) → hmqv_m t X P ∉ atoms (hmqv_s m p x).
Proof.
move=> ne nm; apply: not_elem_of_atoms_TSum; first exact: free_nonce.
by apply: not_elem_of_atoms_TMul;
  [exact: not_elem_of_atoms_atom|exact: free_nonce].
Qed.

#[local] Lemma frac_hmqv_s m p x :
  to_frac (hmqv_s m p x) =
  Frac.add (to_frac x) (Frac.mul (to_frac m) (to_frac p)).
Proof.
by rewrite /hmqv_s to_frac_TSum to_frac_TMul.
Qed.

#[local] Lemma hmqv_s_neq0 t X P (p x : nonce) :
  to_frac (hmqv_s (hmqv_m t X P) p x) ≠ Frac.zero.
Proof.
set m := hmqv_m t X P; rewrite frac_hmqv_s => e.
have [ex _] : TNonce x = TZero ∧ TNonce p = TZero.
  apply: (frac_lin (h := m)); try exact: free_nonce; try
    exact: not_elem_of_atoms_TZero.
  - exact: hmqv_m_Nmod.
  - rewrite to_frac_TZero.
    transitivity (Frac.add (to_frac (TNonce x))
                    (Frac.mul (to_frac m) (to_frac (TNonce p)))); first ring.
    by rewrite e; ring.
by move/(f_equal to_frac): ex; rewrite to_frac_TZero;
  exact: (atom_frac_neq0 (t := TNonce _) I).
Qed.

(** ** The key formula *)

#[local] Lemma log_TExp_g e :
  negb (is_dh g) → log g (TExp g e) = e.
Proof. by move=> gD; rewrite log_TExp_atom // bool_decide_eq_true_2. Qed.

#[local] Lemma log_hmqv_Y b t_b P_a P_b X_b :
  log b (hmqv_Y t_b P_a P_b X_b) =
  TSum (log b X_b) (TMul (log b P_b) (hmqv_m t_b X_b P_a)).
Proof. by rewrite log_TGMul log_TExp. Qed.

#[local] Lemma log_hmqv_K b t_a t_b p_a x_a P_a X_a P_b X_b :
  log b (hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b) =
  TMul (log b (hmqv_Y t_b P_a P_b X_b)) (hmqv_s (hmqv_m t_a X_a P_b) p_a x_a).
Proof. exact: log_TExp. Qed.

#[local] Lemma free_log_hmqv_Y t X P b t_b P_a P_b X_b :
  hmqv_m t X P ∉ atoms (log b X_b) → hmqv_m t X P ∉ atoms (log b P_b) →
  hmqv_m t X P ≠ hmqv_m t_b X_b P_a →
  hmqv_m t X P ∉ atoms (log b (hmqv_Y t_b P_a P_b X_b)).
Proof.
move=> hX hP hm; rewrite log_hmqv_Y; apply: not_elem_of_atoms_TSum hX _.
by apply: not_elem_of_atoms_TMul hP _;
  apply: not_elem_of_atoms_atom; [exact: hmqv_m_Nmod|].
Qed.

#[local] Lemma free_log_hmqv_K t X P b t_a t_b (p_a x_a : nonce)
    P_a X_a P_b X_b :
  hmqv_m t X P ∉ atoms (log b X_b) → hmqv_m t X P ∉ atoms (log b P_b) →
  hmqv_m t X P ≠ hmqv_m t_b X_b P_a → hmqv_m t X P ≠ hmqv_m t_a X_a P_b →
  hmqv_m t X P ∉ atoms (log b (hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b)).
Proof.
move=> hX hP hB hA; rewrite log_hmqv_K.
apply: not_elem_of_atoms_TMul; first exact: free_log_hmqv_Y.
by apply: free_hmqv_s => //; exact: hmqv_m_Nmod.
Qed.

#[local] Lemma hmqv_Y_honest t_b P_a p_b x_b :
  hmqv_Y t_b P_a (TExp g p_b) (TExp g x_b)
  = TExp g (hmqv_s (hmqv_m t_b (TExp g x_b) P_a) p_b x_b).
Proof.
by rewrite /hmqv_Y TExpA /hmqv_s TExp_TSum (TMulC p_b).
Qed.

Lemma hmqv_K_sym t_a t_b p_a x_a p_b x_b :
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) (TExp g p_b) (TExp g x_b)
  = hmqv_K t_b t_a p_b x_b (TExp g p_b) (TExp g x_b) (TExp g p_a) (TExp g x_a).
Proof. by rewrite /hmqv_K !hmqv_Y_honest !TExpA TMulC. Qed.

(** If the shared secret [hmqv_K] degenerates to the group identity, then so
    does the base [hmqv_Y] the party exponentiates, whatever the (unvetted)
    peer keys [P_b] and [X_b] were. *)
Lemma hmqv_K_unit t_a t_b (p_a x_a : nonce) P_a X_a P_b X_b :
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b = TGOne →
  hmqv_Y t_b P_a P_b X_b = TGOne.
Proof.
move=> eK; apply: log_eq0 => b; apply: to_frac_eq0.
move/(f_equal (λ u, to_frac (log b u))): eK.
rewrite /= log_TGOne log_hmqv_K to_frac_TMul to_frac_TZero => e.
exact: Frac.mul_eq0_l _ _ e (@hmqv_s_neq0 _ _ _ _ _).
Qed.

(** If two peer ephemerals [X_b], [X_b'] yield the same session key against the
    same claimed [P_b], the initiator exponentiated the same base [hmqv_Y]: the
    key determines that base. *)
Lemma hmqv_K_inj_base t_a t_b (p_a x_a : nonce) P_a X_a P_b X_b X_b' :
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b
  = hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b' →
  hmqv_Y t_b P_a P_b X_b = hmqv_Y t_b P_a P_b X_b'.
Proof.
move=> eK; apply: log_inj => b; apply: to_frac_inj.
move/(f_equal (λ u, to_frac (log b u))): eK.
rewrite /= !log_hmqv_K !to_frac_TMul.
exact: Frac.mul_inj_r _ _ _ (@hmqv_s_neq0 _ _ _ _ _).
Qed.

Lemma hmqv_K_neq_unit t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) →
  hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b ≠ TGOne.
Proof.
move=> gD /hmqv_K_unit /(f_equal (log g)).
rewrite log_TGOne log_hmqv_Y log_TExp_g //.
set m := hmqv_m t_b X_b P_a => e.
have [_ ep] : log g X_b = TZero ∧ TNonce p_b = TZero.
  apply: (frac_lin (h := m)); try exact: not_elem_of_atoms_TZero.
  - exact: hmqv_m_Nmod.
  - exact: log_small (tsize_hmqv_m_lt _ _ _).
  - exact: free_nonce.
  - move/(f_equal to_frac): e.
    by rewrite to_frac_TSum to_frac_TMul !to_frac_TZero => ->; ring.
by move/(f_equal to_frac): ep; rewrite to_frac_TZero;
  exact: (atom_frac_neq0 (t := TNonce _) I).
Qed.

(** *** Comparing coefficients of a multiplier *)

(** A multiplier that the base and the other key avoid: its coefficient
    [y⋅p_a] vanishes, so the base is [1]. *)
#[local] Lemma hmqv_K_own t_a t_b (p_a x_a : nonce) P_a X_a P_b X_b K' :
  (∀ b, hmqv_m t_a X_a P_b ∉ atoms (log b (hmqv_Y t_b P_a P_b X_b))) →
  (∀ b, hmqv_m t_a X_a P_b ∉ atoms (log b K')) →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b = K' →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b = TGOne.
Proof.
move=> hY hK' eK.
set m := hmqv_m t_a X_a P_b in hY hK' eK *.
enough (E : hmqv_Y t_b P_a P_b X_b = TGOne).
  by rewrite /hmqv_K E TExp_TGOne.
apply: log_eq0 => b.
set y := log b (hmqv_Y t_b P_a P_b X_b) in hY *.
have [_ e] : TMul y (TNonce x_a) = log b K' ∧
             TMul y (TNonce p_a) = TZero.
  apply: (frac_lin (h := m)).
  - exact: hmqv_m_Nmod.
  - by apply: not_elem_of_atoms_TMul (hY b) _; exact: free_nonce.
  - by apply: not_elem_of_atoms_TMul (hY b) _; exact: free_nonce.
  - exact: hK'.
  - exact: not_elem_of_atoms_TZero.
  - move/(f_equal (λ u, to_frac (log b u))): eK.
    rewrite /= log_hmqv_K -/m -/y to_frac_TMul frac_hmqv_s => <-.
    by rewrite !to_frac_TMul to_frac_TZero; ring.
apply: to_frac_eq0; move/(f_equal to_frac): e.
rewrite to_frac_TMul to_frac_TZero => e.
exact: Frac.mul_eq0_l _ _ e (atom_frac_neq0 (t := TNonce _) I).
Qed.

(** An unmatched peer multiplier that the other key and the claimed peer key
    avoid: its coefficient [β⋅σ] vanishes, so the claimed key is [1]. *)
#[local] Lemma hmqv_K_peer t_a t_b (p_a x_a : nonce) P_a X_a P_b X_b K' :
  t_a ≠ t_b →
  (∀ b, hmqv_m t_b X_b P_a ∉ atoms (log b P_b)) →
  (∀ b, hmqv_m t_b X_b P_a ∉ atoms (log b K')) →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b = K' → P_b = TGOne.
Proof.
move=> tab hP hK' eK; apply: log_eq0 => b.
set m := hmqv_m t_b X_b P_a in hP hK' eK *.
set s := hmqv_s (hmqv_m t_a X_a P_b) p_a x_a.
have hs : m ∉ atoms s.
  apply: free_hmqv_s; last exact: hmqv_m_Nmod.
  by case/hmqv_m_inj => e _; apply: tab; rewrite e.
have hX : m ∉ atoms (log b X_b) by apply: log_small; exact: tsize_hmqv_m_lt.
have [_ e] : TMul (log b X_b) s = log b K' ∧
             TMul (log b P_b) s = TZero.
  apply: (frac_lin (h := m)).
  - exact: hmqv_m_Nmod.
  - exact: not_elem_of_atoms_TMul.
  - exact: not_elem_of_atoms_TMul (hP b) hs.
  - exact: hK'.
  - exact: not_elem_of_atoms_TZero.
  - move/(f_equal (λ u, to_frac (log b u))): eK.
    rewrite /= log_hmqv_K log_hmqv_Y -/m -/s => <-.
    by rewrite !to_frac_TMul to_frac_TSum ?to_frac_TMul ?to_frac_TZero; ring.
apply: to_frac_eq0; move/(f_equal to_frac): e.
rewrite to_frac_TMul to_frac_TZero => e.
exact: Frac.mul_eq0_l _ _ e (@hmqv_s_neq0 _ _ _ _ _).
Qed.


(** A non-trivial session key does NOT bind an *unvetted* peer long-term key.
    Take a degenerate [P_b = 1] on one side and, on the other, a reflected
    ephemeral [X_b' = g^x_a] with [P_b'] chosen so that both keys raise [g] to
    the same two scalars, in different orders.  Then two distinct peer-key
    pairs produce the same key, which is moreover [≠ 1].  So excluding a
    trivial key does not suffice to bind an unvetted peer; the collision uses
    [P_b = 1], and excluding that too gives the binding of [hmqv_K_inj]. *)
Lemma hmqv_K_inj_counterexample t_a t_b (p_a x_a : nonce) P_a X_a :
  negb (is_dh g) →
  let m_a  := hmqv_m t_a X_a TGOne in
  let X_b' := TExp g (TNonce x_a) in
  let m_b' := hmqv_m t_b X_b' P_a in
  let P_b' := TExp g (TMul (TMul m_a (TNonce p_a)) (TInv m_b')) in
  let m_a' := hmqv_m t_a X_a P_b' in
  let X_b  := TExp g (hmqv_s m_a' p_a x_a) in
  hmqv_K t_a t_b p_a x_a P_a X_a TGOne X_b
    = hmqv_K t_a t_b p_a x_a P_a X_a P_b' X_b'
  ∧ hmqv_K t_a t_b p_a x_a P_a X_a TGOne X_b ≠ TGOne.
Proof.
move=> gD m_a X_b' m_b' P_b' m_a' X_b.
have nb : to_frac m_b' ≠ Frac.zero.
  by apply: atom_frac_neq0; exact: hmqv_m_Nmod.
have HP : TExp P_b' m_b' = TExp g (TMul m_a (TNonce p_a)).
  rewrite /P_b' TExpA; congr TExp; apply: to_frac_inj.
  by rewrite !to_frac_TMul to_frac_TInv; field.
have HY1 : hmqv_Y t_b P_a TGOne X_b = X_b.
  by rewrite /hmqv_Y TExp_TGOne TGMul_unit_r.
have HY2 : hmqv_Y t_b P_a P_b' X_b' = TExp g (hmqv_s m_a p_a x_a).
  by rewrite /hmqv_Y -/m_b' HP /hmqv_s TExp_TSum.
split.
- by rewrite /hmqv_K -/m_a -/m_a' HY1 HY2 /X_b !TExpA TMulC.
- move=> /hmqv_K_unit; rewrite HY1 => /TExp_unit_inv E.
  exact: (Ndh_neq_unit gD) (E (@hmqv_s_neq0 _ _ _ _ _)).
Qed.

(** *** Binding the own multiplier

    Equal keys of the same role have the same own multiplier: otherwise
    the largest multiplier is unmatched, and every public input is smaller
    than the multiplier that hashes it. *)

#[local] Lemma hmqv_K_maxA t_a t_b (p_a x_a p_a' x_a' : nonce)
    P_a X_a P_b X_b P_a' X_a' P_b' X_b' :
  t_a ≠ t_b →
  hmqv_m t_a X_a P_b ≠ hmqv_m t_a X_a' P_b' →
  tsize (hmqv_m t_a X_a' P_b') ≤ tsize (hmqv_m t_a X_a P_b) →
  tsize (hmqv_m t_b X_b P_a) ≤ tsize (hmqv_m t_a X_a P_b) →
  tsize (hmqv_m t_b X_b' P_a') ≤ tsize (hmqv_m t_a X_a P_b) →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b
  = hmqv_K t_a t_b p_a' x_a' P_a' X_a' P_b' X_b' → False.
Proof.
move=> tab nA lA' lB lB' nK eK.
have tags X P X' P' : hmqv_m t_a X P ≠ hmqv_m t_b X' P' by case/hmqv_m_inj.
have := tsize_hmqv_m_lt t_b X_b P_a; have := tsize_hmqv_m_lt t_b X_b' P_a'.
have := tsize_hmqv_m_lt2 t_a X_a P_b; have := tsize_hmqv_m_lt2 t_a X_a' P_b'.
move=> lP' lP lX' lX.
apply: nK; apply: (hmqv_K_own _ _ eK) => b.
- by apply: free_log_hmqv_Y; [apply: log_small; lia|apply: log_small; lia|].
- apply: free_log_hmqv_K => //; by apply: log_small; lia.
Qed.

#[local] Lemma hmqv_K_maxB t_a t_b (p_a x_a p_a' x_a' : nonce)
    P_a X_a P_b X_b P_a' X_a' P_b' X_b' :
  t_a ≠ t_b → P_b ≠ TGOne → P_b' ≠ TGOne →
  hmqv_m t_a X_a P_b ≠ hmqv_m t_a X_a' P_b' →
  tsize (hmqv_m t_a X_a P_b) ≤ tsize (hmqv_m t_b X_b P_a) →
  tsize (hmqv_m t_a X_a' P_b') ≤ tsize (hmqv_m t_b X_b P_a) →
  tsize (hmqv_m t_b X_b' P_a') ≤ tsize (hmqv_m t_b X_b P_a) →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b
  = hmqv_K t_a t_b p_a' x_a' P_a' X_a' P_b' X_b' → False.
Proof.
move=> tab nP nP' nA lA lA' lB' eK.
have tags X P X' P' : hmqv_m t_a X P ≠ hmqv_m t_b X' P' by case/hmqv_m_inj.
have lX := tsize_hmqv_m_lt t_b X_b P_a.
have lX' := tsize_hmqv_m_lt t_b X_b' P_a'.
have lP := tsize_hmqv_m_lt2 t_a X_a P_b.
have lP' := tsize_hmqv_m_lt2 t_a X_a' P_b'.
case: (decide (hmqv_m t_b X_b P_a = hmqv_m t_b X_b' P_a')) => [eB|nB];
    last first.
  apply: nP; apply: (hmqv_K_peer tab _ _ eK) => b.
    by apply: log_small; lia.
  apply: free_log_hmqv_K.
  - by apply: log_small; lia.
  - by apply: log_small; lia.
  - exact: nB.
  - exact: not_eq_sym (tags _ _ _ _).
case/hmqv_m_inj: (eB) => _ [eXb ePa]; subst X_b' P_a'.
set B := hmqv_m t_b X_b P_a in eB lA lA' lB' lX *.
set s := hmqv_s (hmqv_m t_a X_a P_b) p_a x_a.
set s' := hmqv_s (hmqv_m t_a X_a' P_b') p_a' x_a'.
(* The linear coefficients in [B] agree. *)
have part b : TMul (log b P_b) s = TMul (log b P_b') s'.
  have hs : B ∉ atoms s.
    apply: free_hmqv_s; [exact: not_eq_sym (tags _ _ _ _)|exact: hmqv_m_Nmod].
  have hs' : B ∉ atoms s'.
    apply: free_hmqv_s; [exact: not_eq_sym (tags _ _ _ _)|exact: hmqv_m_Nmod].
  have hX : B ∉ atoms (log b X_b) by apply: log_small; lia.
  have [_ e] : TMul (log b X_b) s = TMul (log b X_b) s' ∧
               TMul (log b P_b) s = TMul (log b P_b') s'.
    apply: (frac_lin (h := B)).
    - exact: hmqv_m_Nmod.
    - exact: not_elem_of_atoms_TMul.
    - by apply: not_elem_of_atoms_TMul => //; apply: log_small; lia.
    - exact: not_elem_of_atoms_TMul.
    - by apply: not_elem_of_atoms_TMul => //; apply: log_small; lia.
    - move/(f_equal (λ u, to_frac (log b u))): eK.
      rewrite /= !log_hmqv_K !log_hmqv_Y !to_frac_TMul !to_frac_TSum.
      rewrite ?to_frac_TMul ?frac_hmqv_s => e; rewrite /B.
      by apply: (eq_trans _ (eq_trans e _)); ring.
  exact: e.
(* Comparing the linear coefficients in the larger own multiplier makes a
   claimed peer key [1]. *)
have key X P X' P' (p x p' x' : nonce) Q Q' :
    hmqv_m t_a X P ≠ hmqv_m t_a X' P' →
    tsize Q < tsize (hmqv_m t_a X P) → tsize Q' < tsize (hmqv_m t_a X P) →
    (∀ b, TMul (log b Q) (hmqv_s (hmqv_m t_a X P) p x)
          = TMul (log b Q') (hmqv_s (hmqv_m t_a X' P') p' x')) →
    Q = TGOne.
  move=> nA' lQ lQ' E; apply: log_eq0 => b.
  set A := hmqv_m t_a X P in nA' lQ lQ' E *.
  have [_ e] : TMul (log b Q) (TNonce x) =
               TMul (log b Q') (hmqv_s (hmqv_m t_a X' P') p' x') ∧
               TMul (log b Q) (TNonce p) = TZero.
    apply: (frac_lin (h := A)).
    - exact: hmqv_m_Nmod.
    - by apply: not_elem_of_atoms_TMul; [apply: log_small|exact: free_nonce].
    - by apply: not_elem_of_atoms_TMul; [apply: log_small|exact: free_nonce].
    - apply: not_elem_of_atoms_TMul; first by apply: log_small.
      by apply: free_hmqv_s; [|exact: hmqv_m_Nmod].
    - exact: not_elem_of_atoms_TZero.
    - move/(f_equal to_frac): (E b); rewrite !to_frac_TMul frac_hmqv_s => <-.
      by rewrite to_frac_TZero; ring.
  apply: to_frac_eq0; move/(f_equal to_frac): e.
  rewrite to_frac_TMul to_frac_TZero => e.
  exact: Frac.mul_eq0_l _ _ e (atom_frac_neq0 (t := TNonce _) I).
case: (Nat.le_ge_cases (tsize (hmqv_m t_a X_a' P_b'))
                       (tsize (hmqv_m t_a X_a P_b))) => le.
- apply: nP.
  by apply: (key _ _ _ _ p_a x_a p_a' x_a' P_b P_b' nA _ _ part); lia.
- apply: nP'.
  apply: (key _ _ _ _ p_a' x_a' p_a x_a P_b' P_b (not_eq_sym nA)); try lia.
  by move=> b; rewrite part.
Qed.

#[local] Lemma hmqv_K_own_match t_a t_b (p_a x_a p_a' x_a' : nonce)
    P_a X_a P_b X_b P_a' X_a' P_b' X_b' :
  t_a ≠ t_b → P_b ≠ TGOne → P_b' ≠ TGOne →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a P_a X_a P_b X_b
  = hmqv_K t_a t_b p_a' x_a' P_a' X_a' P_b' X_b' →
  hmqv_m t_a X_a P_b = hmqv_m t_a X_a' P_b'.
Proof.
move=> tab nP nP' nK eK.
case: (decide (hmqv_m t_a X_a P_b = hmqv_m t_a X_a' P_b')) => // nA.
exfalso.
have nK' : hmqv_K t_a t_b p_a' x_a' P_a' X_a' P_b' X_b' ≠ TGOne.
  by rewrite -eK.
set a  := tsize (hmqv_m t_a X_a P_b).
set a' := tsize (hmqv_m t_a X_a' P_b').
set b  := tsize (hmqv_m t_b X_b P_a).
set b' := tsize (hmqv_m t_b X_b' P_a').
have : (a' ≤ a ∧ b ≤ a ∧ b' ≤ a) ∨ (a ≤ a' ∧ b ≤ a' ∧ b' ≤ a') ∨
       (a ≤ b ∧ a' ≤ b ∧ b' ≤ b) ∨ (a ≤ b' ∧ a' ≤ b' ∧ b ≤ b') by lia.
case=> [[h1 [h2 h3]]|[[h1 [h2 h3]]|[[h1 [h2 h3]]|[h1 [h2 h3]]]]].
- exact: hmqv_K_maxA tab nA h1 h2 h3 nK eK.
- exact: hmqv_K_maxA tab (not_eq_sym nA) h1 h3 h2 nK' (eq_sym eK).
- exact: hmqv_K_maxB tab nP nP' nA h1 h2 h3 eK.
- exact: hmqv_K_maxB tab nP' nP (not_eq_sym nA) h2 h1 h3 (eq_sym eK).
Qed.

(** The key binds the private keys and the claimed peer long-term key of a
    party with well-formed keys, though not the peer's ephemeral: a rogue
    long-term key can make two peer ephemerals give the same key for the
    same ephemeral private key.  Fresh ephemerals, or a vetted peer key
    ([hmqv_K_inj_vetted]), bind the peer's ephemeral too. *)
Lemma hmqv_K_inj t_a t_b (p_a x_a p_a' x_a' : nonce) P_b X_b P_b' X_b' :
  negb (is_dh g) → t_a ≠ t_b →
  P_b ≠ TGOne → P_b' ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b
  = hmqv_K t_a t_b p_a' x_a' (TExp g p_a') (TExp g x_a') P_b' X_b' →
  p_a = p_a' ∧ x_a = x_a' ∧ P_b = P_b'.
Proof.
move=> gD tab nP nP' nK eK.
have gN1 := Ndh_neq_unit gD.
have [_ [eX eP]] := hmqv_m_inj (hmqv_K_own_match tab nP nP' nK eK).
move/(TExp_injr gN1): eX => - [] ex; subst x_a' P_b'.
split; last by [].
case: (decide (p_a = p_a')) => // np; exfalso.
have tags X P X' P' : hmqv_m t_a X P ≠ hmqv_m t_b X' P' by case/hmqv_m_inj.
have nB : hmqv_m t_b X_b (TExp g p_a) ≠ hmqv_m t_b X_b' (TExp g p_a').
  by case/hmqv_m_inj => _ [_ /(TExp_injr gN1) [] e]; apply: np.
have lX := tsize_hmqv_m_lt t_b X_b (TExp g p_a).
have lX' := tsize_hmqv_m_lt t_b X_b' (TExp g p_a').
have lP := tsize_hmqv_m_lt2 t_a (TExp g x_a) P_b.
have : (tsize (hmqv_m t_b X_b (TExp g p_a)) ≤
          tsize (hmqv_m t_a (TExp g x_a) P_b) ∧
        tsize (hmqv_m t_b X_b' (TExp g p_a')) ≤
          tsize (hmqv_m t_a (TExp g x_a) P_b)) ∨
       (tsize (hmqv_m t_a (TExp g x_a) P_b) ≤
          tsize (hmqv_m t_b X_b (TExp g p_a)) ∧
        tsize (hmqv_m t_b X_b' (TExp g p_a')) ≤
          tsize (hmqv_m t_b X_b (TExp g p_a))) ∨
       (tsize (hmqv_m t_a (TExp g x_a) P_b) ≤
          tsize (hmqv_m t_b X_b' (TExp g p_a')) ∧
        tsize (hmqv_m t_b X_b (TExp g p_a)) ≤
          tsize (hmqv_m t_b X_b' (TExp g p_a'))) by lia.
case=> [[h1 h2]|[[h1 h2]|[h1 h2]]].
- (* The own multiplier is the largest: comparing its coefficients cancels
     the base. *)
  apply: nK.
  enough (E : hmqv_Y t_b (TExp g p_a) P_b X_b = TGOne).
    by rewrite /hmqv_K E TExp_TGOne.
  apply: log_eq0 => b.
  have fy : hmqv_m t_a (TExp g x_a) P_b ∉
            atoms (log b (hmqv_Y t_b (TExp g p_a) P_b X_b)).
    apply: free_log_hmqv_Y; [apply: log_small; lia|exact: log_small|].
    exact: tags.
  have fy' : hmqv_m t_a (TExp g x_a) P_b ∉
             atoms (log b (hmqv_Y t_b (TExp g p_a') P_b X_b')).
    apply: free_log_hmqv_Y; [apply: log_small; lia|exact: log_small|].
    exact: tags.
  set A := hmqv_m t_a (TExp g x_a) P_b in fy fy' eK *.
  set y := log b (hmqv_Y t_b (TExp g p_a) P_b X_b) in fy *.
  set y' := log b (hmqv_Y t_b (TExp g p_a') P_b X_b') in fy' *.
  have [e0 e1] : TMul y (TNonce x_a) = TMul y' (TNonce x_a) ∧
                 TMul y (TNonce p_a) = TMul y' (TNonce p_a').
    apply: (frac_lin (h := A)).
    - exact: hmqv_m_Nmod.
    - by apply: not_elem_of_atoms_TMul => //; exact: free_nonce.
    - by apply: not_elem_of_atoms_TMul => //; exact: free_nonce.
    - by apply: not_elem_of_atoms_TMul => //; exact: free_nonce.
    - by apply: not_elem_of_atoms_TMul => //; exact: free_nonce.
    - move/(f_equal (λ u, to_frac (log b u))): eK.
      rewrite /= !log_hmqv_K -/A -/y -/y' !to_frac_TMul !frac_hmqv_s => e.
      by apply: (eq_trans _ (eq_trans e _)); ring.
  have eyy : to_frac y = to_frac y'.
    move/(f_equal to_frac): e0; rewrite !to_frac_TMul.
    exact: Frac.mul_inj_r _ _ _ (atom_frac_neq0 (t := TNonce _) I).
  apply: to_frac_eq0; move/(f_equal to_frac): e1;
    rewrite !to_frac_TMul -eyy => e1.
  case: (decide (to_frac y = Frac.zero)) => // ny.
  exfalso; apply: np.
  have : to_frac (TNonce p_a) = to_frac (TNonce p_a').
    rewrite (comm Frac.mul (to_frac y)) (comm Frac.mul (to_frac y)) in e1.
    exact: Frac.mul_inj_r _ _ _ ny e1.
  by move/to_frac_inj => - [].
- (* The peer multiplier of the first key is the largest and unmatched. *)
  apply: nP; apply: (hmqv_K_peer tab _ _ eK) => b.
    by apply: log_small; lia.
  apply: free_log_hmqv_K.
  + by apply: log_small; lia.
  + by apply: log_small; lia.
  + exact: nB.
  + exact: not_eq_sym (tags _ _ _ _).
- (* The peer multiplier of the second key is the largest and unmatched. *)
  apply: nP; apply: (hmqv_K_peer tab _ _ (eq_sym eK)) => b.
    by apply: log_small; lia.
  apply: free_log_hmqv_K.
  + by apply: log_small; lia.
  + by apply: log_small; lia.
  + exact: not_eq_sym nB.
  + exact: not_eq_sym (tags _ _ _ _).
Qed.

Lemma hmqv_K_inj_vetted t_a t_b (p_a x_a p_a' x_a' p_b p_b' : nonce) X_b X_b' :
  negb (is_dh g) → t_a ≠ t_b →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) (TExp g p_b) X_b
  = hmqv_K t_a t_b p_a' x_a' (TExp g p_a') (TExp g x_a') (TExp g p_b') X_b' →
  p_a = p_a' ∧ x_a = x_a' ∧ p_b = p_b' ∧ X_b = X_b'.
Proof.
move=> gD tab eK.
have gN1 := Ndh_neq_unit gD.
have nP (p : nonce) : TExp g p ≠ TGOne.
  exact: TExp_neq_unit (Ndh_neq_unit gD) (atom_frac_neq0 (t := TNonce p) I).
have [ep [ex eP]] :=
  hmqv_K_inj gD tab (nP _) (nP _) (hmqv_K_neq_unit gD) eK.
subst p_a' x_a'.
move/(TExp_injr gN1): (eP) => - [] epb; subst p_b'.
do 3!split=> //.
have eY := hmqv_K_inj_base eK.
set B := hmqv_m t_b X_b (TExp g p_a) in eY.
set B' := hmqv_m t_b X_b' (TExp g p_a) in eY.
case: (decide (B = B')) => [/hmqv_m_inj [_ [? _]] //|nB]; exfalso.
move/(f_equal (log g)): eY; rewrite !log_hmqv_Y !log_TExp_g // -/B -/B' => eY.
have lX := tsize_hmqv_m_lt t_b X_b (TExp g p_a).
have lX' := tsize_hmqv_m_lt t_b X_b' (TExp g p_a).
have key X X' (C C' : term) :
    C ≠ C' → negb (is_mod C) → negb (is_mod C') → tsize C' ≤ tsize C →
    tsize X < tsize C → tsize X' < tsize C' →
    (∀ (n : nonce), C ≠ TNonce n) → (∀ (n : nonce), C' ≠ TNonce n) →
    TSum (log g X) (TMul (TNonce p_b) C) =
    TSum (log g X') (TMul (TNonce p_b) C') → False.
  move=> nC mC mC' le lx lx' hC hC' E.
  have [_ e] : log g X = TSum (log g X') (TMul (TNonce p_b) C') ∧
               TNonce p_b = TZero.
    apply: (frac_lin (h := C)) => //.
    - by apply: log_small; lia.
    - by apply: not_elem_of_atoms_atom => //; exact: hC.
    - apply: not_elem_of_atoms_TSum; first by apply: log_small; lia.
      apply: not_elem_of_atoms_TMul;
        first by apply: not_elem_of_atoms_atom => //; exact: hC.
      exact: not_elem_of_atoms_atom.
    - exact: not_elem_of_atoms_TZero.
    - move/(f_equal to_frac): E.
      rewrite !to_frac_TSum ?to_frac_TMul ?to_frac_TZero => e.
      by apply: (eq_trans _ (eq_trans e _)); ring.
  by move/(f_equal to_frac): e; rewrite to_frac_TZero;
    exact: (atom_frac_neq0 (t := TNonce _) I).
case: (Nat.le_ge_cases (tsize B') (tsize B)) => le.
- by apply: (key X_b X_b' B B') => //; exact: hmqv_m_Nmod.
- by apply: (key X_b' X_b B' B (not_eq_sym nB)) => //; exact: hmqv_m_Nmod.
Qed.


(** ** Identity binding across roles *)

#[local] Lemma hmqv_K_cross_max t_a t_b (p_a x_a p_b x_b : nonce)
    P_b X_b Q_a Y_a h :
  negb (is_dh g) → t_a ≠ t_b → P_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b
  = hmqv_K t_b t_a p_b x_b (TExp g p_b) (TExp g x_b) Q_a Y_a →
  hmqv_m t_a (TExp g x_a) P_b = hmqv_m t_a Y_a (TExp g p_b) ∨
    tsize (hmqv_m t_a (TExp g x_a) P_b) ≤ tsize h ∧
    tsize (hmqv_m t_a Y_a (TExp g p_b)) ≤ tsize h →
  hmqv_m t_b X_b (TExp g p_a) = hmqv_m t_b (TExp g x_b) Q_a ∨
    tsize (hmqv_m t_b X_b (TExp g p_a)) ≤ tsize h ∧
    tsize (hmqv_m t_b (TExp g x_b) Q_a) ≤ tsize h →
  h = hmqv_m t_a (TExp g x_a) P_b ∧
    hmqv_m t_a (TExp g x_a) P_b ≠ hmqv_m t_a Y_a (TExp g p_b) ∨
  h = hmqv_m t_b X_b (TExp g p_a) ∧
    hmqv_m t_b X_b (TExp g p_a) ≠ hmqv_m t_b (TExp g x_b) Q_a →
  False.
Proof.
move=> gD tab nP nK eK hA hB hh.
have tags X X' Q Q' : hmqv_m t_a X Q ≠ hmqv_m t_b X' Q' by case/hmqv_m_inj.
have hN (n : nonce) : h ≠ TNonce n by case: hh => [[-> _]|[-> _]].
have honest b (n : nonce) : h ∉ atoms (log b (TExp g n)).
  rewrite log_TExp_atom //; case: bool_decide;
    last exact: not_elem_of_atoms_TZero.
  by apply: not_elem_of_atoms_atom => //; exact: hN.
have fX b : h ∉ atoms (log b X_b).
  case: (hB) => [/hmqv_m_inj [_ [-> _]]|[lB _]]; first exact: honest.
  by apply: log_small; have := tsize_hmqv_m_lt t_b X_b (TExp g p_a); lia.
have fP b : h ∉ atoms (log b P_b).
  case: (hA) => [/hmqv_m_inj [_ [_ ->]]|[lA _]]; first exact: honest.
  by apply: log_small; have := tsize_hmqv_m_lt2 t_a (TExp g x_a) P_b; lia.
have fY b : h ∉ atoms (log b Y_a).
  case: (hA) => [/hmqv_m_inj [_ [<- _]]|[_ lA']]; first exact: honest.
  by apply: log_small; have := tsize_hmqv_m_lt t_a Y_a (TExp g p_b); lia.
have fQ b : h ∉ atoms (log b Q_a).
  case: (hB) => [/hmqv_m_inj [_ [_ <-]]|[_ lB']]; first exact: honest.
  by apply: log_small; have := tsize_hmqv_m_lt2 t_b (TExp g x_b) Q_a; lia.
case: hh => [[eh nA]|[eh nB]]; subst h.
- case: nK; apply: (hmqv_K_own _ _ eK) => b.
  + by apply: free_log_hmqv_Y (fX b) (fP b) _; exact: tags.
  + apply: free_log_hmqv_K (fY b) (fQ b) nA _.
    exact: tags.
- case: nP; apply: (hmqv_K_peer tab fP _ eK) => b.
  apply: free_log_hmqv_K (fY b) (fQ b) _ nB.
  exact: not_eq_sym (tags _ _ _ _).
Qed.

(** The binding when neither the claimed long-term keys nor the key are the
    identity. *)
#[local] Lemma hmqv_K_inj_cross t_a t_b (p_a x_a p_b x_b : nonce)
    P_b X_b Q_a Y_a :
  negb (is_dh g) → t_a ≠ t_b →
  P_b ≠ TGOne → Q_a ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b ≠ TGOne →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) P_b X_b
  = hmqv_K t_b t_a p_b x_b (TExp g p_b) (TExp g x_b) Q_a Y_a →
  P_b = TExp g p_b ∧ X_b = TExp g x_b ∧ Q_a = TExp g p_a ∧ Y_a = TExp g x_a.
Proof.
move=> gD tab nP nQ nK eK.
have tba : t_b ≠ t_a by congruence.
have nK' : hmqv_K t_b t_a p_b x_b (TExp g p_b) (TExp g x_b) Q_a Y_a
             ≠ TGOne by rewrite -eK.
have L h := hmqv_K_cross_max (h := h) gD tab nP nK eK.
have R h := hmqv_K_cross_max (h := h) gD tba nQ nK' (eq_sym eK).
suff : hmqv_m t_a (TExp g x_a) P_b = hmqv_m t_a Y_a (TExp g p_b) ∧
       hmqv_m t_b X_b (TExp g p_a) = hmqv_m t_b (TExp g x_b) Q_a.
  by case=> /hmqv_m_inj [_ [<- ->]] /hmqv_m_inj [_ [-> <-]].
set m_a  := hmqv_m t_a (TExp g x_a) P_b in L R *.
set m_b  := hmqv_m t_b X_b (TExp g p_a) in L R *.
set m_a' := hmqv_m t_a Y_a (TExp g p_b) in L R *.
set m_b' := hmqv_m t_b (TExp g x_b) Q_a in L R *.
case: (decide (m_a = m_a')) => eA; case: (decide (m_b = m_b')) => eB.
- by [].
- exfalso; case: (Nat.le_ge_cases (tsize m_b') (tsize m_b)) => le.
  + by apply: (L m_b); [left|right; lia|right].
  + apply: (R m_b'); [right; lia|by left; rewrite eA|left].
    by split; last exact: not_eq_sym eB.
- exfalso; case: (Nat.le_ge_cases (tsize m_a') (tsize m_a)) => le.
  + by apply: (L m_a); [right; lia|left|left].
  + apply: (R m_a'); [by left; rewrite eB|right; lia|right].
    by split; last exact: not_eq_sym eA.
- exfalso.
  have : (tsize m_b ≤ tsize m_a ∧ tsize m_a' ≤ tsize m_a ∧
          tsize m_b' ≤ tsize m_a) ∨
         (tsize m_a ≤ tsize m_b ∧ tsize m_a' ≤ tsize m_b ∧
          tsize m_b' ≤ tsize m_b) ∨
         (tsize m_a ≤ tsize m_a' ∧ tsize m_b ≤ tsize m_a' ∧
          tsize m_b' ≤ tsize m_a') ∨
         (tsize m_a ≤ tsize m_b' ∧ tsize m_b ≤ tsize m_b' ∧
          tsize m_a' ≤ tsize m_b') by lia.
  case=> [?|[?|[?|?]]].
  + by apply: (L m_a); [right; lia|right; lia|left].
  + by apply: (L m_b); [right; lia|right; lia|right].
  + apply: (R m_a'); [right; lia|right; lia|right].
    by split; last exact: not_eq_sym eA.
  + apply: (R m_b'); [right; lia|right; lia|left].
    by split; last exact: not_eq_sym eB.
Qed.


(** The ephemeral private key [x] of a party with long-term private key [p]
    that received the share [X] is apart when it is not [p] and does not occur
    in a denominator of the logarithm of [X]. *)
Definition apart (p x : nonce) X : Prop :=
  x ≠ p ∧ TNonce x ∉ Poly.vars (Frac.den (to_frac (log g X))).

(** A party whose peer long-term key is vetted cannot share its key with a
    party of the other role that used the identity for its peer's long-term
    key, if the latter's ephemeral private key is apart: the identity leaves
    the latter's key [Y_a^(x_b' + m⋅p_b')], whose prime exponent the former's
    key cannot absorb. *)
#[local] Lemma hmqv_K_neq_vetted_unit t_a t_b (p_a x_a p_b p_b' x_b' : nonce)
    X_b Y_a :
  negb (is_dh g) → t_a ≠ t_b → apart p_b' x_b' Y_a →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) (TExp g p_b) X_b
  ≠ hmqv_K t_b t_a p_b' x_b' (TExp g p_b') (TExp g x_b') TGOne Y_a.
Proof.
move=> gD tab [nxp hY].
rewrite /hmqv_K /hmqv_Y /hmqv_s => eK.
move/(f_equal (λ u, to_frac (log g u))): eK.
rewrite !log_TExp !log_TGMul !log_TExp log_TGOne (log_atom g gD).
rewrite bool_decide_eq_true_2 //.
rewrite !(to_frac_TMul, to_frac_TSum) to_frac_TOne to_frac_TZero.
set lX := to_frac (log g X_b).
set lY := to_frac (log g Y_a) in hY *.
set M := hmqv_m t_b X_b (TExp g p_a).
set M1 := hmqv_m t_a (TExp g x_a) (TExp g p_b).
set M2 := hmqv_m t_b (TExp g x_b') TGOne.
set M' := hmqv_m t_a Y_a (TExp g p_b').
have NM t X P : negb (is_mod (hmqv_m t X P)) := hmqv_m_Nmod t X P.
rewrite !(to_frac_Nmod M) ?NM // !(to_frac_Nmod M1) ?NM //.
rewrite !(to_frac_Nmod M2) ?NM // !(to_frac_Nmod M') ?NM //.
rewrite !(to_frac_Nmod (TNonce _)) //.
move=> E0.
set A := Frac.num lX. set B := Frac.den lX.
set Nn := Frac.num lY. set D := Frac.den lY in hY.
have eX : lX = Frac.div A B by rewrite -Frac.make_div Frac.make_num_den.
have eY : lY = Frac.div Nn D by rewrite -Frac.make_div Frac.make_num_den.
have nB : Frac.of_poly B ≠ Frac.zero.
  move=> /(f_equal Frac.num); rewrite Frac.num_of_poly Frac.num_zero.
  exact: Frac.den_neq0.
have nD : Frac.of_poly D ≠ Frac.zero.
  move=> /(f_equal Frac.num); rewrite Frac.num_of_poly Frac.num_zero.
  exact: Frac.den_neq0.
have E : ((A + Poly.var (TNonce p_b) * B * Poly.var M) *
          (Poly.var (TNonce x_a) + Poly.var M1 * Poly.var (TNonce p_a)) * D =
          Nn * (Poly.var (TNonce x_b') + Poly.var M2 * Poly.var (TNonce p_b')) *
          B)%P.
  apply: Frac.of_poly_inj.
  rewrite !(Frac.of_poly_mul, Frac.of_poly_add) -!Frac.varE.
  rewrite eX eY in E0.
  have E1 := f_equal (λ f, Frac.mul (Frac.mul f (Frac.of_poly B))
                                    (Frac.of_poly D)) E0.
  simpl in E1.
  by apply: (eq_trans _ (eq_trans E1 _)); field.
have hNH (n : nonce) t X P : TNonce n ≠ hmqv_m t X P by rewrite /hmqv_m.
have hHN (n : nonce) t X P : hmqv_m t X P ≠ TNonce n by rewrite /hmqv_m.
have hMM2 : M ≠ M2.
  move=> /hmqv_m_inj [_ [_ e]].
  exact: TExp_neq_unit (Ndh_neq_unit gD) (atom_frac_neq0 (t := TNonce p_a) I) e.
have hM2M1 : M2 ≠ M1 by move=> /hmqv_m_inj [e _]; exact: tab (eq_sym e).
have hxp : TNonce x_b' ≠ TNonce p_b' by move=> [e]; exact: nxp e.
have [dx cx] := lin_head (hNH x_b' t_b (TExp g x_b') TGOne) hxp.
have [dw _] := lin_mid_neq0 (hHN x_b' t_b (TExp g x_b') TGOne)
                 (hHN p_b' t_b (TExp g x_b') TGOne).
pose proof (lin_free (hHN x_b' t_b X_b (TExp g p_a)) hMM2
             (hHN p_b' t_b X_b (TExp g p_a))) as dm.
have dD : Poly.deg (TNonce x_b') D = 0 := PolyGcd.over_vars D _ hY.
have [_ ns1] := lin_mid_neq0 (hHN x_a t_a (TExp g x_a) (TExp g p_b))
                  (hHN p_a t_a (TExp g x_a) (TExp g p_b)).
pose proof (lin_free (hHN x_a t_b (TExp g x_b') TGOne) hM2M1
              (hHN p_a t_b (TExp g x_b') TGOne)) as ds1.
pose proof (deg_var_ne (hHN p_b t_b (TExp g x_b') TGOne)) as dvb.
pose proof (deg_var_ne (hHN p_b t_b X_b (TExp g p_a))) as dmvb.
have hMX : M ∉ atoms (log g X_b).
  exact: log_small (tsize_hmqv_m_lt t_b X_b (TExp g p_a)).
have dA : Poly.deg M A = 0.
  apply: PolyGcd.over_vars => h; apply: hMX.
  by rewrite /atoms /Frac.vars elem_of_app; left.
have dB : Poly.deg M B = 0.
  apply: PolyGcd.over_vars => h; apply: hMX.
  by rewrite /atoms /Frac.vars elem_of_app; right.
exact: (lin_core dx cx dw dm dD (Frac.den_neq0 lY) ns1 ds1
          (PolyGcd.var_neq0 (TNonce p_b)) dvb dmvb dA dB
          (Frac.num_den_coprime lX) E).
Qed.

(** A party whose peer long-term key is vetted shares its key with a party of
    the other role only if all their keys match, whatever long-term key the
    latter accepted for its peer, if that key is not the identity or the
    latter's ephemeral private key is apart. *)
Lemma hmqv_K_inj' t_a t_b (p_a x_a p_b p_b' x_b' : nonce) X_b Q_a Y_a :
  negb (is_dh g) → t_a ≠ t_b →
  Q_a ≠ TGOne ∨ apart p_b' x_b' Y_a →
  hmqv_K t_a t_b p_a x_a (TExp g p_a) (TExp g x_a) (TExp g p_b) X_b
  = hmqv_K t_b t_a p_b' x_b' (TExp g p_b') (TExp g x_b') Q_a Y_a →
  p_b = p_b' ∧ X_b = TExp g x_b' ∧ Q_a = TExp g p_a ∧ Y_a = TExp g x_a.
Proof.
move=> gD tab hQ eK.
have gN1 := Ndh_neq_unit gD.
case: (decide (Q_a = TGOne)) => [eQ|nQ].
- subst Q_a; case: hQ => [nQ|ap]; first by case: nQ.
  by case: (hmqv_K_neq_vetted_unit gD tab ap eK).
- have nP : TExp g p_b ≠ TGOne.
    exact: TExp_neq_unit gN1 (atom_frac_neq0 (t := TNonce p_b) I).
  have [eP rest] := hmqv_K_inj_cross gD tab nP nQ (hmqv_K_neq_unit gD) eK.
  split; last exact: rest.
  by move/(TExp_injr gN1): eP => - [].
Qed.

(** ** Monomials of the key's logarithm

    The logarithm of the key at [g] is [(α + p_b⋅m_b)⋅σ] for a well-formed
    claimed long-term key [g^p_b], where [α] is that of the peer share and
    [σ = x_a + m_a⋅p_a].  With [D] its denominator, its numerator is the
    part [α⋅σ⋅D], free of [m_b], plus [m_b⋅p_b⋅σ⋅D].  A monomial of the second
    part with the most occurrences of [x_a] (or [p_a]) survives in the
    numerator, with [x_a] (or [p_a]) and [p_b] in it. *)

Add Ring kf_ring : (Frac.frac_ring_theory (T := term)).
Add Field kf_field : (Frac.frac_field_theory (T := term)).
Add Ring kf_pring : (Poly.poly_ring_theory (T := term)).

#[local] Lemma lin_parts (r A : tfrac) (Q S : Poly.poly term) y :
  Frac.all_vars (λ z, z ≠ y) A →
  (∀ m, m ∈ Poly.monos Q → y ∉ m) → (∀ m, m ∈ Poly.monos S → y ∉ m) →
  r = Frac.mul (Frac.add A (Frac.mul Q (Poly.var y))) S →
  (∀ m, m ∈ Poly.monos (Frac.den r) → y ∉ m) ∧
  (∀ ρ, ρ ∈ Poly.monos (Q * (S * Frac.den r))%P →
        ({[+ y +]} ⊎ ρ) ∈ Poly.monos (Frac.num r)) ∧
  ∃ P0, Frac.of_poly P0 = Frac.mul A (S * Frac.den r)%P ∧
        ∀ ρ, ρ ∈ Poly.monos P0 → ρ ∈ Poly.monos (Frac.num r).
Proof.
move=> hA hQ hS er.
set D := Frac.den r; set Nn := Frac.num r.
have nD : D ≠ Poly.zero := Frac.den_neq0 r.
have no1 p : y ∉ Poly.vars (Frac.den (Frac.of_poly p)).
  rewrite Frac.den_of_poly Poly.oneE => /Poly.elem_of_vars [n [+ yn]].
  rewrite Poly.elem_of_monos_mono => en; rewrite en in yn.
  by case: (MSet.not_elem_of_empty _ yn).
have Dfree : ∀ m, m ∈ Poly.monos D → y ∉ m.
  move=> m mD ym.
  have yD : y ∈ Poly.vars (Frac.den r) by apply/Poly.elem_of_vars; exists m.
  rewrite er in yD.
  case: (Frac.vars_den_mul _ _ _ yD) => [yAQ|yS]; last exact: no1 yS.
  case: (Frac.vars_den_add _ _ _ yAQ) => [yA|yQ].
  - have := proj1 (Frac.all_vars_iff _ _) hA y.
    by apply; rewrite // /Frac.vars; apply/elem_of_app; right.
  - by move: yQ; rewrite -Frac.of_poly_mul; apply: no1.
have poly_free p : (∀ m, m ∈ Poly.monos p → y ∉ m) →
    Frac.all_vars (λ z, z ≠ y) (Frac.of_poly p).
  move=> hp m x [mp|mp] xm ex; subst x.
  - by move: mp; rewrite Frac.num_of_poly => /hp.
  - move: mp; rewrite Frac.den_of_poly Poly.oneE Poly.elem_of_monos_mono.
    move=> em; rewrite em in xm.
    by case: (MSet.not_elem_of_empty _ xm).
have nD' : Frac.of_poly D ≠ Frac.zero.
  move=> e; apply: nD; move/(f_equal Frac.num): e.
  by rewrite Frac.num_of_poly Frac.num_zero.
have eN : Frac.of_poly Nn = Frac.mul r (Frac.of_poly D).
  rewrite -(Frac.make_num_den r) Frac.make_div -/Nn -/D Frac.divE.
  by field.
set P1 := (Q * (S * D))%P.
set P0 := (Nn + - (Poly.mono {[+ y +]} * P1))%P.
have eNP : Nn = (P0 + Poly.mono {[+ y +]} * P1)%P by rewrite /P0; ring.
have eP0 : Frac.of_poly P0 = Frac.mul A (Frac.of_poly (S * D)%P).
  rewrite /P0 /P1 Frac.of_poly_add Frac.of_poly_opp !Frac.of_poly_mul eN er.
  by rewrite -Poly.varE; ring.
have P0free : ∀ ρ, ρ ∈ Poly.monos P0 → y ∉ ρ.
  have : Frac.all_vars (λ z, z ≠ y) (Frac.of_poly P0).
    rewrite eP0; apply: Frac.all_vars_mul hA _.
    rewrite Frac.of_poly_mul; apply: Frac.all_vars_mul; exact: poly_free.
  move=> h ρ ρP yρ; apply: (h ρ y) => //; left; by rewrite Frac.num_of_poly.
split=> //; split.
  move=> ρ /Poly.elem_of_monos ρP1.
  apply/Poly.elem_of_monos/Poly.coeff_neq0_elem.
  rewrite eNP Poly.coeff_add Poly.coeff_mono_mul_in.
  have -> : Poly.coeff ({[+ y +]} ⊎ ρ) P0 = 0%Z.
    case: (decide (Poly.coeff ({[+ y +]} ⊎ ρ) P0 = 0%Z)) => //.
    move=> /Poly.coeff_neq0_elem /Poly.elem_of_monos /P0free [].
    apply/MSet.elem_of_disj_union.
    by left; apply/MSet.elem_of_singleton.
  by rewrite Z.add_0_l; apply/Poly.coeff_neq0_elem.
exists P0; split=> // ρ /Poly.elem_of_monos ρP.
apply/Poly.elem_of_monos/Poly.coeff_neq0_elem.
rewrite eNP Poly.coeff_add (Poly.coeff_mono_mul_out {[+ y +]} ρ _ y) ?Z.add_0_r.
- exact/Poly.coeff_neq0_elem.
- exact/MSet.elem_of_singleton.
- by apply: P0free; apply/Poly.elem_of_monos.
Qed.

#[local] Lemma monos_scalar (x m p : term) n :
  n ∈ Poly.monos (Poly.var x + Poly.var m * Poly.var p)%P →
  n = {[+ x +]} ∨ n = {[+ m +]} ⊎ {[+ p +]}.
Proof.
rewrite Poly.elem_of_monos Poly.car_add !Poly.varE Poly.mul_mono.
rewrite !Poly.car_mono.
by case/SMS.elem_of_disj_union => /SMS.elem_of_singleton; tauto.
Qed.

#[local] Lemma coeff_scalar (x m p : term) n :
  x ≠ m → (n = {[+ x +]} ∨ n = {[+ m +]} ⊎ {[+ p +]}) →
  Poly.coeff n (Poly.var x + Poly.var m * Poly.var p)%P ≠ 0%Z.
Proof.
move=> xm hn.
have ne : ({[+ x +]} : MSet.mset term) ≠ {[+ m +]} ⊎ {[+ p +]}.
  move/(f_equal (MSet.count m)); rewrite MSet.count_disj_union.
  rewrite !MSet.count_singleton bool_decide_eq_false_2 1?bool_decide_eq_true_2;
    [lia|done|exact: not_eq_sym].
rewrite Poly.coeff_add !Poly.varE Poly.mul_mono !Poly.coeff_mono.
case: hn => ->.
- by rewrite bool_decide_eq_true_2 // bool_decide_eq_false_2.
- rewrite bool_decide_eq_false_2; last exact: not_eq_sym.
  by rewrite bool_decide_eq_true_2.
Qed.

#[local] Lemma pair_subseteq (a b : term) (ν : MSet.mset term) :
  1 + (if bool_decide (a = b) then 1 else 0) ≤ MSet.count a ν →
  1 ≤ MSet.count b ν →
  {[+ a; b +]} ⊆ ν.
Proof.
move=> ca cb; apply/MSet.subseteq_count => z.
rewrite MSet.count_disj_union !MSet.count_singleton.
case: (decide (z = a)) => [ez|za].
  by subst z; rewrite bool_decide_eq_true_2.
rewrite bool_decide_eq_false_2 //.
case: (decide (z = b)) => [ez|zb]; first by subst z; rewrite
  bool_decide_eq_true_2 //; lia.
by rewrite bool_decide_eq_false_2 //; lia.
Qed.

#[local] Lemma hmqv_K_log_peer t_a t_b (p_a x_a p_b a : nonce) P_a X_a X_b :
  negb (is_dh g) → t_a ≠ t_b → a = x_a ∨ a = p_a →
  ∃ ν, ν ∈ Poly.monos (Frac.num (to_frac (log g
            (hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b)))) ∧
       {[+ TNonce a; TNonce p_b +]} ⊆ ν.
Proof.
move=> gD tab ha.
set K := hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b.
set mA := hmqv_m t_a X_a (TExp g p_b).
set mB := hmqv_m t_b X_b P_a.
set y := mB.
set ux := TNonce x_a; set up := TNonce p_a.
set ub := TNonce p_b; set ua := TNonce a.
set um := mA.
set sp := (Poly.var ux + Poly.var um * Poly.var up)%P.
set r := to_frac (log g K).
have hash_nonce (n : nonce) t X P : hmqv_m t X P ≠ TNonce n by [].
have yum : y ≠ um.
  by move/hmqv_m_inj => [] e _; apply: tab.
have er : r = Frac.mul (Frac.add (to_frac (log g X_b))
                         (Frac.mul (Frac.of_poly (Poly.var ub))
                                   (Frac.of_poly (Poly.var y))))
                       (Frac.of_poly sp).
  rewrite /r /K log_hmqv_K log_hmqv_Y log_TExp_g //.
  rewrite to_frac_TMul to_frac_TSum to_frac_TMul /hmqv_s to_frac_TSum
    to_frac_TMul.
  rewrite (to_frac_Nmod (TNonce p_b)) // (to_frac_Nmod mB);
    last exact: hmqv_m_Nmod.
  rewrite (to_frac_Nmod (TNonce x_a)) // (to_frac_Nmod (TNonce p_a)) //.
  rewrite (to_frac_Nmod mA); last exact: hmqv_m_Nmod.
  by rewrite !Frac.varE /sp Frac.of_poly_add Frac.of_poly_mul.
have hA : Frac.all_vars (λ z, z ≠ y) (to_frac (log g X_b)).
  by apply: not_elem_of_atoms_frac; apply: log_small;
    exact: tsize_hmqv_m_lt.
have hQ : ∀ m, m ∈ Poly.monos (Poly.var ub) → y ∉ m.
  move=> m; rewrite Poly.varE Poly.elem_of_monos_mono => ->.
  by move=> /MSet.elem_of_singleton; apply: hash_nonce.
have hS : ∀ m, m ∈ Poly.monos sp → y ∉ m.
  move=> m /monos_scalar [->|->].
  - by move=> /MSet.elem_of_singleton; apply: hash_nonce.
  - case/MSet.elem_of_disj_union => /MSet.elem_of_singleton e.
    + exact: yum e.
    + exact: hash_nonce e.
have [Dfree [Lin _]] := lin_parts hA hQ hS er.
set D := Frac.den r in Dfree Lin.
have nD : D ≠ Poly.zero := Frac.den_neq0 r.
have xm : ux ≠ um.
  by move=> e; exact: (hash_nonce x_a t_a X_a (TExp g p_b) (eq_sym e)).
have pm : up ≠ um.
  by move=> e; exact: (hash_nonce p_a t_a X_a (TExp g p_b) (eq_sym e)).
have nsp : sp ≠ Poly.zero.
  move=> e; apply: (@coeff_scalar ux um up {[+ ux +]} xm (or_introl eq_refl)).
  by rewrite -/sp e Poly.coeff_zero.
have nSD : (sp * D)%P ≠ Poly.zero := PolyGcd.mul_neq0 _ _ nsp nD.
(* A monomial of [sp⋅D] with the most occurrences of [a]. *)
have [ρ' [cρ' dρ']] := PolyGcd.deg_witness ua (sp * D)%P nSD.
have ρ'SD := proj1 (Poly.coeff_neq0_elem _ _) cρ'.
have dsp : 1 ≤ Poly.deg ua sp.
  case: ha => ea.
  - have := PolyGcd.count_le_deg ua {[+ ux +]} sp
              (@coeff_scalar ux um up _ xm (or_introl eq_refl)).
    by rewrite /ua ea MSet.count_singleton bool_decide_eq_true_2.
  - have := PolyGcd.count_le_deg ua ({[+ um +]} ⊎ {[+ up +]}) sp
              (@coeff_scalar ux um up _ xm (or_intror eq_refl)).
    rewrite /ua ea MSet.count_disj_union !MSet.count_singleton.
    by rewrite bool_decide_eq_false_2 ?bool_decide_eq_true_2.
set ν := {[+ y +]} ⊎ ({[+ ub +]} ⊎ ρ').
have νN : ν ∈ Poly.monos (Frac.num r).
  apply: Lin; rewrite Poly.elem_of_monos Poly.varE Poly.car_mul_mono.
  apply/SMS.elem_of_count.
  rewrite (SMS.count_map_inj (λ n, {[+ ub +]} ⊎ n)).
  - exact/SMS.elem_of_count.
  - move=> m1 m2 e; apply: MSet.count_inj => z.
    by move/(f_equal (MSet.count z)): e; rewrite !MSet.count_disj_union; lia.
exists ν; split; first exact: νN.
have cρ : 1 ≤ MSet.count ua ρ'.
  by have := PolyGcd.deg_mul ua _ _ nsp nD; lia.
have cy z : z ≠ y → MSet.count z ν = MSet.count z ({[+ ub +]} ⊎ ρ').
  move=> zy; rewrite /ν MSet.count_disj_union MSet.count_singleton.
  by rewrite bool_decide_eq_false_2.
have ya : ua ≠ y.
  by move=> e; exact: (hash_nonce a t_b X_b P_a (eq_sym e)).
have yb : ub ≠ y.
  by move=> e; exact: (hash_nonce p_b t_b X_b P_a (eq_sym e)).
apply: pair_subseteq.
- rewrite (cy _ ya) MSet.count_disj_union MSet.count_singleton.
  case: bool_decide => /=; lia.
- rewrite (cy _ yb) MSet.count_disj_union MSet.count_singleton.
  rewrite bool_decide_eq_true_2 //; lia.
Qed.

Lemma hmqv_K_log_mixed t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) → t_a ≠ t_b →
  ∃ ν, ν ∈ Poly.monos (Frac.num (to_frac (log g
            (hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b)))) ∧
       {[+ TNonce x_a; TNonce p_b +]} ⊆ ν.
Proof. by move=> gD tab; apply: hmqv_K_log_peer => //; left. Qed.

Lemma hmqv_K_log_static t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) → t_a ≠ t_b →
  ∃ ν, ν ∈ Poly.monos (Frac.num (to_frac (log g
            (hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b)))) ∧
       {[+ TNonce p_a; TNonce p_b +]} ⊆ ν.
Proof. by move=> gD tab; apply: hmqv_K_log_peer => //; right. Qed.

(** With honest shares, the logarithm of the key at [g] is a polynomial, and
    its monomial [x_b⋅x_a] survives. *)
Lemma hmqv_K_log_eph t_a t_b (p_a x_a p_b x_b : nonce) P_a X_a :
  negb (is_dh g) →
  ∃ ν, ν ∈ Poly.monos (Frac.num (to_frac (log g
            (hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) (TExp g x_b))))) ∧
       {[+ TNonce x_a; TNonce x_b +]} ⊆ ν.
Proof.
move=> gD.
set K := hmqv_K t_a t_b p_a x_a P_a X_a (TExp g p_b) (TExp g x_b).
set mA := hmqv_m t_a X_a (TExp g p_b).
set mB := hmqv_m t_b (TExp g x_b) P_a.
set y := mB.
set ux := TNonce x_a; set up := TNonce p_a.
set ub := TNonce p_b; set uxb := TNonce x_b.
set um := mA.
set sp := (Poly.var ux + Poly.var um * Poly.var up)%P.
set r := to_frac (log g K).
have hash_nonce (n : nonce) t X P : hmqv_m t X P ≠ TNonce n by [].
have er : r = Frac.of_poly
                ((Poly.var uxb + Poly.var ub * Poly.var y) * sp)%P.
  rewrite /r /K log_hmqv_K log_hmqv_Y !log_TExp_g //.
  rewrite to_frac_TMul to_frac_TSum to_frac_TMul /hmqv_s to_frac_TSum
    to_frac_TMul.
  rewrite (to_frac_Nmod (TNonce x_b)) // (to_frac_Nmod (TNonce p_b)) //.
  rewrite (to_frac_Nmod mB); last exact: hmqv_m_Nmod.
  rewrite (to_frac_Nmod (TNonce x_a)) // (to_frac_Nmod (TNonce p_a)) //.
  rewrite (to_frac_Nmod mA); last exact: hmqv_m_Nmod.
  by rewrite !Frac.varE /sp !Frac.of_poly_mul !Frac.of_poly_add
    !Frac.of_poly_mul.
pose (ν := ({[+ uxb +]} ⊎ {[+ ux +]} : MSet.mset term)).
have uxm : ux ≠ um.
  by move=> e; exact: (hash_nonce x_a t_a X_a (TExp g p_b) (eq_sym e)).
assert (νN : ν ∈ Poly.monos (Frac.num r)).
  rewrite er Frac.num_of_poly; apply/Poly.elem_of_monos/Poly.coeff_neq0_elem.
  have -> : ((Poly.var uxb + Poly.var ub * Poly.var y) * sp)%P =
            (Poly.mul (Poly.mono {[+ uxb +]}) sp +
             Poly.mul (Poly.mono ({[+ ub +]} ⊎ {[+ y +]})) sp)%P.
    by rewrite !Poly.varE -Poly.mul_mono; ring.
  rewrite Poly.coeff_add Poly.coeff_mono_mul_in
    (Poly.coeff_mono_mul_out _ ν _ y).
  - by rewrite Z.add_0_r; apply: coeff_scalar => //; left.
  - by apply/MSet.elem_of_disj_union; right; apply/MSet.elem_of_singleton.
  - case/MSet.elem_of_disj_union => /MSet.elem_of_singleton e.
    + exact: (hash_nonce x_b t_b (TExp g x_b) P_a e).
    + exact: (hash_nonce x_a t_b (TExp g x_b) P_a e).
exists ν; split; first exact: νN.
apply/MSet.subseteq_count => z; rewrite /ν !MSet.count_disj_union; lia.
Qed.

End HMQV.

Section HMQVIris.

Context `{!cryptisGS Σ, !heapGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types t : term.

#[local] Lemma minted_hmqv_m N (t : string) X P :
  minted X -∗ minted P -∗ minted (hmqv_m N t X P).
Proof.
iIntros "#mX #mP"; rewrite /hmqv_m.
iApply minted_THash; iApply minted_tag; iApply minted_of_list => /=.
by do !iSplit => //.
Qed.

#[local] Lemma public_hmqv_m N (t : string) X P :
  public X -∗ public P -∗ public (hmqv_m N t X P).
Proof.
iIntros "#pX #pP"; rewrite /hmqv_m.
iApply public_THash; iLeft; iApply public_tag; iApply public_of_list => /=.
by do !iSplit => //.
Qed.

Lemma minted_hmqv_K N t_a t_b p_a x_a P_a X_a P_b X_b :
  minted p_a -∗ minted x_a -∗ minted P_a -∗ minted X_a -∗
  minted P_b -∗ minted X_b -∗
  minted (hmqv_K N t_a t_b p_a x_a P_a X_a P_b X_b).
Proof.
iIntros "#mp #mx #mP #mX #mP' #mX'".
iAssert (minted (hmqv_m N t_a X_a P_b)) as "#mma".
  by iApply minted_hmqv_m.
iAssert (minted (hmqv_m N t_b X_b P_a)) as "#mmb".
  by iApply minted_hmqv_m.
iAssert (minted (hmqv_Y N t_b P_a P_b X_b)) as "#mY".
  rewrite /hmqv_Y; iApply all_minted_TGMul.
  by do !iSplit => //; iApply all_minted_TExp; iSplit.
rewrite /hmqv_K /hmqv_s; iApply all_minted_TExp; iSplit => //.
iApply all_minted_TSum; iSplit => //.
by iApply all_minted_TMul; iSplit.
Qed.

(** Whoever knows all the inputs of the key formula can compute the key. *)

Lemma public_hmqv_K N t_a t_b p_a x_a P_a X_a P_b X_b :
  public p_a -∗ public x_a -∗ public P_a -∗ public X_a -∗
  public P_b -∗ public X_b -∗
  public (hmqv_K N t_a t_b p_a x_a P_a X_a P_b X_b).
Proof.
iIntros "#pp #px #pP #pX #pP' #pX'".
iAssert (public (hmqv_m N t_a X_a P_b)) as "#pma".
  by iApply public_hmqv_m.
iAssert (public (hmqv_m N t_b X_b P_a)) as "#pmb".
  by iApply public_hmqv_m.
iAssert (public (hmqv_Y N t_b P_a P_b X_b)) as "#pY".
  rewrite /hmqv_Y; iApply public_TGMul => //.
  by iApply public_TExp.
rewrite /hmqv_K /hmqv_s; iApply public_TExp => //.
iApply public_TSum => //.
by iApply public_TMul.
Qed.

(** The persistent part of a Diffie-Hellman private key, long-term or
    ephemeral: its [exp_pred] lets it be used as a DH exponent.  Whether
    it stays secret is up to its owner. *)

Definition hmqv_key (x : nonce) : iProp :=
  minted x ∗ □ (∀ t, exp_pred x t ↔ ▷ □ dh_key_share t).

#[global] Instance hmqv_key_persistent (x : nonce) : Persistent (hmqv_key x).
Proof. apply _. Qed.

Definition ephemeral (x : nonce) : iProp :=
  hmqv_key x ∗ □ (public x ↔ ▷ False).

#[global] Instance ephemeral_persistent (x : nonce) :
  Persistent (ephemeral x).
Proof. apply _. Qed.

(** A public term cannot have an ephemeral private key in a denominator of its
    logarithms. *)
Lemma public_den_ephemeral (x : nonce) b Y :
  ephemeral x -∗ public Y -∗
  ◇ ⌜TNonce x ∉ Poly.vars (Frac.den (to_frac (log b Y)))⌝.
Proof.
iIntros "[_ #s_x] #p_Y".
case: (decide (TNonce x ∈ Poly.vars (Frac.den (to_frac (log b Y)))))
  => [xD|nxD]; last by iModIntro.
iDestruct (public_public_dh with "p_Y") as "[_ #dh]".
iDestruct ("dh" $! b) as "[den _]".
iPoseProof (big_sepL_elem_of with "den") as "p_x"; first exact: xD.
iDestruct ("s_x" with "p_x") as "f".
by iMod "f".
Qed.

(** With an honest peer share, the ephemeral-ephemeral factor binds the key to
    the two ephemeral private keys. *)

Lemma public_hmqv_K_eph N g t_a t_b (p_a x_a p_b x_b : nonce) P_a X_a :
  negb (is_dh g) →
  hmqv_key x_a -∗
  hmqv_key x_b -∗
  public (hmqv_K N t_a t_b p_a x_a P_a X_a (TExp g p_b) (TExp g x_b)) -∗
  public x_a ∨ public x_b.
Proof.
move=> gD; iIntros "#[_ e_a] #[_ e_b] #p_K".
have [ν [νK sub]] :=
  @hmqv_K_log_eph N g t_a t_b p_a x_a p_b x_b P_a X_a gD.
by iApply (public_dh_secret_gen2 νK sub with "e_a e_b p_K").
Qed.

(** A key exchanged between an arbitrary pair of parties with well-formed
    long-term keys is public only if one of the long-term keys was corrupted. *)

Lemma public_hmqv_K_static N g t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) →
  t_a ≠ t_b →
  hmqv_key p_a -∗
  hmqv_key p_b -∗
  public (hmqv_K N t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b) -∗
  public p_a ∨ public p_b.
Proof.
move=> gD tab.
have [ν [νK ab_ss]] :=
  @hmqv_K_log_static N g t_a t_b p_a x_a p_b P_a X_a X_b gD tab.
iIntros "#[_ pred_a] #[_ pred_b] #p_K".
by iApply (public_dh_secret_gen2 νK ab_ss with "pred_a pred_b p_K").
Qed.

(** Whatever the peer's share, the mixed factor binds the key to a party's
    ephemeral key and to its peer's long-term key. *)

Lemma public_hmqv_K_mixed N g t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) →
  t_a ≠ t_b →
  hmqv_key x_a -∗
  hmqv_key p_b -∗
  public (hmqv_K N t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b) -∗
  public x_a ∨ public p_b.
Proof.
move=> gD tab.
have [ν [νK ab_mixed]] :=
  @hmqv_K_log_mixed N g t_a t_b p_a x_a p_b P_a X_a X_b gD tab.
iIntros "#[_ pred_x] #[_ pred_p] #p_K".
by iApply (public_dh_secret_gen2 νK ab_mixed with "pred_x pred_p p_K").
Qed.

Lemma public_hmqv_K_forged N g t_a t_b (p_a x_a p_b : nonce) P_a X_a X_b :
  negb (is_dh g) →
  t_a ≠ t_b →
  hmqv_key p_a -∗
  hmqv_key x_a -∗
  hmqv_key p_b -∗
  public (hmqv_K N t_a t_b p_a x_a P_a X_a (TExp g p_b) X_b) -∗
  public p_b ∨ public p_a ∗ public x_a.
Proof.
move=> gD tab.
iIntros "#key_pa #key_xa #key_pb #p_K".
iDestruct (@public_hmqv_K_static N g t_a t_b p_a x_a p_b P_a X_a X_b
             gD tab with "key_pa key_pb p_K") as "[p_pa|p_pb]";
  last by iLeft.
iDestruct (@public_hmqv_K_mixed N g t_a t_b p_a x_a p_b P_a X_a X_b
             gD tab with "key_xa key_pb p_K") as "[p_xa|p_pb]";
  last by iLeft.
iRight. by iSplit.
Qed.

Lemma public_hmqv_K_honest N g t_a t_b (p_a x_a p_b x_b : nonce) :
  negb (is_dh g) →
  t_a ≠ t_b →
  hmqv_key p_a -∗
  hmqv_key x_a -∗
  hmqv_key p_b -∗
  hmqv_key x_b -∗
  public (hmqv_K N t_a t_b p_a x_a (TExp g p_a) (TExp g x_a)
                 (TExp g p_b) (TExp g x_b)) -∗
  public p_a ∗ public x_a ∨ public p_b ∗ public x_b.
Proof.
move=> gD tab.
have tba : t_b ≠ t_a by congruence.
iIntros "#key_pa #key_xa #key_pb #key_xb #p_K".
iDestruct (@public_hmqv_K_static N g t_a t_b p_a x_a p_b
             (TExp g p_a) (TExp g x_a) (TExp g x_b) gD tab
             with "key_pa key_pb p_K") as "#S".
iDestruct (@public_hmqv_K_eph N g t_a t_b p_a x_a p_b x_b
             (TExp g p_a) (TExp g x_a) gD
             with "key_xa key_xb p_K") as "#E".
iDestruct (@public_hmqv_K_mixed N g t_a t_b p_a x_a p_b
             (TExp g p_a) (TExp g x_a) (TExp g x_b) gD tab
             with "key_xa key_pb p_K") as "#M1".
iEval (rewrite hmqv_K_sym) in "p_K".
iDestruct (@public_hmqv_K_mixed N g t_b t_a p_b x_b p_a
             (TExp g p_b) (TExp g x_b) (TExp g x_a) gD tba
             with "key_xb key_pa p_K") as "#M2".
iDestruct "S" as "[?|?]".
- iDestruct "M1" as "[?|?]"; first by iLeft; iSplit.
  iDestruct "E" as "[?|?]"; [iLeft|iRight]; by iSplit.
- iDestruct "M2" as "[?|?]"; first by iRight; iSplit.
  iDestruct "E" as "[?|?]"; [iLeft|iRight]; by iSplit.
Qed.

Definition hmqv_ke N (t_a t_b : string) : val :=
  λ: "p_a" "x_a" "P_a" "X_a" "P_b" "X_b",
  let: "m_a" := hash (tag (Tag $ N.@t_a) (term_of_list ["X_a"; "P_b"])) in
  let: "m_b" := hash (tag (Tag $ N.@t_b) (term_of_list ["X_b"; "P_a"])) in
  let: "Y" := tgmul "X_b" (texp "P_b" "m_b") in
  texp "Y" (tadd "x_a" (tmul "m_a" "p_a")).

Lemma wp_hmqv_ke N t_a t_b (p_a x_a P_a X_a P_b X_b : term) Ψ :
  Ψ (repr (hmqv_K N t_a t_b p_a x_a P_a X_a P_b X_b)) ⊢
  WP hmqv_ke N t_a t_b p_a x_a P_a X_a P_b X_b {{ Ψ }}.
Proof.
rewrite /hmqv_K /hmqv_s; iIntros "post".
wp_lam; wp_pures.
wp_list; wp_apply wp_term_of_list; wp_apply wp_tag; wp_apply wp_hash; wp_pures.
wp_list; wp_apply wp_term_of_list; wp_apply wp_tag; wp_apply wp_hash; wp_pures.
wp_apply wp_texp.
wp_apply wp_tgmul.
wp_pures.
wp_apply wp_tmul.
wp_apply wp_tadd.
by wp_apply wp_texp.
Qed.

End HMQVIris.
