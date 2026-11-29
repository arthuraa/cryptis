From cryptis Require Import lib.
From elpi.apps Require Import locker.
From mathcomp Require Import ssreflect.
From Stdlib Require Import ZArith.ZArith Lia.
From stdpp Require Import sorting gmap.
From cryptis.lib Require Import list_sort mathcomp_compat fmap mset sms frac.
From iris.heap_lang Require locations.
From iris.heap_lang Require Import notation.
From iris.heap_lang Require Import primitive_laws.
From cryptis.core Require Export pre_term.
From cryptis.core.term Require Import base algebra tsize repr nonces.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Implicit Types (t k : term) (ts : list term).

(* The immediate subterms of an exponent are its atoms, and those of a DH term
   are its bases and the atoms of their logarithms.  On terms of other kinds
   these constructors only relate a term to itself.  [nonces_of_termP] links
   the relation to [nonces_of_term].  The atoms of a logarithm are subterms
   ([subterm_log]), so a logarithm avoids atoms too large to occur in its term
   or containing a subterm that it lacks ([log_small], [log_fresh]). *)

Inductive subterm (t : term) : term → Prop :=
| STRefl : subterm t t
| STPair1 t1 t2 of subterm t t1 : subterm t (TPair t1 t2)
| STPair2 t1 t2 of subterm t t2 : subterm t (TPair t1 t2)
| STKey kt t' of subterm t t' : subterm t (TKey kt t')
| STSeal1 k t' of subterm t k : subterm t (TSeal k t')
| STSeal2 k t' of subterm t t' : subterm t (TSeal k t')
| STHash t' of subterm t t' : subterm t (THash t')
| STAtom t' t'' of t'' ∈ atoms t' & subterm t t'' : subterm t t'
| STLogBase t' k of frac_of (log k t') ≠ Frac.zero & subterm t k : subterm t t'
| STLogAtom t' k t'' of t'' ∈ atoms (log k t') & subterm t t'' : subterm t t'.

#[global] Instance subterm_refl : Reflexive subterm.
Proof. exact: STRefl. Qed.
#[global] Hint Resolve STRefl : core.

#[global] Instance subterm_trans : Transitive subterm.
Proof.
move=> t1 t2 t3 sub12 sub23; elim: t3 / sub23; by eauto using subterm.
Qed.

Lemma subterm_atoms t b u : u ∈ atoms b → subterm t u → subterm t b.
Proof. exact: STAtom. Qed.

Lemma subterm_log x k t : x ∈ atoms (log k t) → subterm x t.
Proof. by move=> xl; apply: (@STLogAtom _ _ k x). Qed.

Lemma subterm_log_base k t : frac_of (log k t) ≠ Frac.zero → subterm k t.
Proof. by move=> nk; apply: (@STLogBase _ _ k). Qed.

#[local] Lemma atoms_log_neq0 x k t :
  x ∈ atoms (log k t) → frac_of (log k t) ≠ Frac.zero.
Proof.
by move=> /elem_of_atoms_frac xl e; move: xl; rewrite e => /(Frac.vars_zero x).
Qed.

Lemma subterm_nonces_of_term t1 t2 :
  subterm t1 t2 → nonces_of_term t1 ⊆ nonces_of_term t2.
Proof.
elim: t2 / => //;
  try by intros; rewrite [X in _ ⊆ X]nonces_of_termE; set_solver.
- move=> t' t'' t''_t' _ IH x /IH xt''.
  by rewrite nonces_of_term_atoms; exact: elem_of_union_list_nonces xt''.
- move=> t' k nk _ IH x /IH xk.
  by apply/elem_of_nonces_of_term_log; exists k; split => //; left.
- move=> t' k t'' t''_l _ IH x /IH xt''.
  apply/elem_of_nonces_of_term_log; exists k.
  by split; [exact: atoms_log_neq0 t''_l|right; exists t''].
Qed.

Lemma nonces_of_termP (a : nonce) t :
  subterm (TNonce a) t ↔ a ∈ nonces_of_term t.
Proof.
split.
  move=> /subterm_nonces_of_term; apply.
  by rewrite nonces_of_termE'; exact/elem_of_singleton.
elim/term_lt_ind: t => t IH.
case Em: (is_mod t).
  rewrite nonces_of_term_atoms => /elem_of_union_list.
  case=> X [/list_elem_of_fmap [y [-> yt]] ay].
  apply: (@STAtom _ _ y) => //; apply: IH ay.
  by apply: tsize_atoms_lt; rewrite ?Em.
case D: (is_dh t).
  have Dt : is_dh t by rewrite D.
  move=> /elem_of_nonces_of_term_log [k [nk [ak|[y [yl ay]]]]].
    have [Lk _] := tsize_log_lt k t Dt nk.
    by apply: (@STLogBase _ _ k) => //; apply: IH ak.
  have [_ La] := tsize_log_lt k t Dt nk.
  by apply: (@STLogAtom _ _ k y) => //; apply: IH ay; exact: La y yl.
have [Ex Eg] : is_exp t = false ∧ is_gmul t = false.
  by move: D; rewrite /is_dh; case: (is_exp t); case: (is_gmul t).
clear D.
case: t IH Em Ex Eg => [n|ta tb|a'|kt tt|kk tt|tt|pt wf nf] IH Em Ex Eg.
- by rewrite nonces_of_termE' /= => /elem_of_empty.
- rewrite nonces_of_termE' /= => /elem_of_union [H|H].
  + apply: STPair1; apply: (IH ta _ H).
    by rewrite [tsize (TPair ta tb)]tsize_eq; lia.
  + apply: STPair2; apply: (IH tb _ H).
    by rewrite [tsize (TPair ta tb)]tsize_eq; lia.
- by rewrite nonces_of_termE' /= => /elem_of_singleton ->.
- rewrite nonces_of_termE' /= => H.
  apply: STKey; apply: (IH tt _ H).
  by rewrite [tsize (TKey kt tt)]tsize_eq; lia.
- rewrite nonces_of_termE' /= => /elem_of_union [H|H].
  + apply: STSeal1; apply: (IH kk _ H).
    by rewrite [tsize (TSeal kk tt)]tsize_eq; lia.
  + apply: STSeal2; apply: (IH tt _ H).
    by rewrite [tsize (TSeal kk tt)]tsize_eq; lia.
- rewrite nonces_of_termE' /= => H.
  apply: STHash; apply: (IH tt _ H).
  by rewrite [tsize (THash tt)]tsize_eq; lia.
- have := nf; rewrite /is_non_free PreTerm.is_dh_exp_gmul.
  by move: Em Ex Eg; rewrite /is_mod /is_exp /is_gmul /= => -> -> ->.
Qed.

Lemma subterm_tsize t1 t2 : subterm t1 t2 → tsize t1 ≤ tsize t2.
Proof.
elim: t2 / => //.
- move=> t1' t2' _ IH; rewrite [tsize (TPair _ _)]tsize_eq; lia.
- move=> t1' t2' _ IH; rewrite [tsize (TPair _ _)]tsize_eq; lia.
- move=> kt t' _ IH; rewrite [tsize (TKey _ _)]tsize_eq; lia.
- move=> k t' _ IH; rewrite [tsize (TSeal _ _)]tsize_eq; lia.
- move=> k t' _ IH; rewrite [tsize (TSeal _ _)]tsize_eq; lia.
- move=> t' _ IH; rewrite [tsize (THash _)]tsize_eq; lia.
- move=> t' t'' t''_t' _ IH.
  case Em: (is_mod t').
    by have := @tsize_atoms_lt t'' t' ltac:(by rewrite Em) t''_t'; lia.
  by move: t''_t' IH; rewrite atoms_atom ?Em // => ->.
- move=> t' k nk _ IH; have [Lk _] := tsize_log_le k t' nk; lia.
- move=> t' k t'' t''_l _ IH.
  have [_ La] := tsize_log_le k t' (atoms_log_neq0 t''_l).
  by have := La t'' t''_l; lia.
Qed.

Lemma log_small h k t : tsize t < tsize h → h ∉ atoms (log k t).
Proof. by move=> lt /subterm_log /subterm_tsize; lia. Qed.

Lemma log_fresh n h k t : subterm n h → ¬ subterm n t → h ∉ atoms (log k t).
Proof. by move=> nh nt /subterm_log ht; apply: nt; transitivity h. Qed.
