(* HeapLang implementations of the finite-map operations of [cryptis.lib.ffun],
   parameterised as in [primitives/mset.v] by HeapLang closures on keys, an
   equality test [eq] and a test [le] for [MSet.le], and by an equality test
   [eqs] on values, which drops the bindings to the default.  The default is
   passed as a value.  A finite map is represented by its sorted list of
   bindings ([repr_ffun]), whose pairs use [repr_prod] from [primitives/sms.v].
   [ffun_merge] merges the two lists in one pass, and [ffun_insert] and
   [ffun_delete] are merges, as in [FFun].  [ffun_eq] and [ffun_le] compare
   finite maps themselves, given a test [les] for [MSet.le] on values, so that
   finite maps can be keys of other finite maps.  The specs are
   continuation-style, like those of [primitives/mset.v]. *)

From mathcomp Require Import ssreflect.
From stdpp Require Import list.
From iris.heap_lang Require Import notation proofmode.
From cryptis.lib Require Import repr list mset ffun.
From cryptis.primitives Require Import sms.

Unset Printing Implicit Defensive.

#[global] Instance repr_ffun {T S} `{!Repr T, !Repr S, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)} `{EqDecision S}
  {d : S} : Repr (FFun.ffun T S d) := λ m, repr (FFun.to_list m).

Lemma repr_ffunE {T S} `{!Repr T, !Repr S, Lexico T}
    `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)} `{EqDecision S}
    {d : S} (m : FFun.ffun T S d) :
  repr m = repr (FFun.to_list m).
Proof. done. Qed.

(** ** Implementations *)

Definition ffun_empty : val := NONEV.

Definition ffun_lookup : val := rec: "loop" "eq" "d" "k" "m" :=
  match: "m" with
    NONE => "d"
  | SOME "p" =>
    if: "eq" "k" (Fst (Fst "p")) then Snd (Fst "p")
    else "loop" "eq" "d" "k" (Snd "p")
  end.

Definition ffun_cons_nd : val := λ: "eq" "d" "k" "v" "l",
  if: "eq" "v" "d" then "l" else SOME (("k", "v"), "l").

Definition ffun_singleton : val := λ: "eq" "d" "k" "v",
  ffun_cons_nd "eq" "d" "k" "v" NONEV.

Definition ffun_eq : val := λ: "eq" "eqs" "m1" "m2",
  eq_list
    (λ: "p1" "p2", "eq" (Fst "p1") (Fst "p2") && "eqs" (Snd "p1") (Snd "p2"))
    "m1" "m2".

Definition ffun_le : val := λ: "eq" "le" "eqs" "les" "m1" "m2",
  leq_list
    (λ: "p1" "p2", "eq" (Fst "p1") (Fst "p2") && "eqs" (Snd "p1") (Snd "p2"))
    (λ: "p1" "p2",
       if: "eq" (Fst "p1") (Fst "p2") then "les" (Snd "p1") (Snd "p2")
       else "le" (Fst "p1") (Fst "p2"))
    "m1" "m2".

Definition ffun_merge_loop : val :=
  rec: "loop" "eq" "le" "cons" "f" "d1" "d2" "xs" "ys" :=
  match: "xs" with
    NONE =>
    match: "ys" with
      NONE => NONE
    | SOME "q" =>
      "cons" (Fst (Fst "q")) ("f" "d1" (Snd (Fst "q")))
        ("loop" "eq" "le" "cons" "f" "d1" "d2" NONE (Snd "q"))
    end
  | SOME "p" =>
    match: "ys" with
      NONE =>
      "cons" (Fst (Fst "p")) ("f" (Snd (Fst "p")) "d2")
        ("loop" "eq" "le" "cons" "f" "d1" "d2" (Snd "p") NONE)
    | SOME "q" =>
      let: "k1" := Fst (Fst "p") in
      let: "k2" := Fst (Fst "q") in
      if: "eq" "k1" "k2" then
        "cons" "k1" ("f" (Snd (Fst "p")) (Snd (Fst "q")))
          ("loop" "eq" "le" "cons" "f" "d1" "d2" (Snd "p") (Snd "q"))
      else if: "le" "k1" "k2" then
        "cons" "k1" ("f" (Snd (Fst "p")) "d2")
          ("loop" "eq" "le" "cons" "f" "d1" "d2" (Snd "p") "ys")
      else
        "cons" "k2" ("f" "d1" (Snd (Fst "q")))
          ("loop" "eq" "le" "cons" "f" "d1" "d2" "xs" (Snd "q"))
    end
  end.

Definition ffun_merge : val := λ: "eq" "le" "eqs" "f" "d1" "d2" "m1" "m2",
  let: "d" := "f" "d1" "d2" in
  let: "cons" := λ: "k" "v" "l", ffun_cons_nd "eqs" "d" "k" "v" "l" in
  ffun_merge_loop "eq" "le" "cons" "f" "d1" "d2" "m1" "m2".

Definition ffun_insert : val := λ: "eq" "le" "eqs" "d" "k" "v" "m",
  ffun_merge "eq" "le" "eqs"
    (λ: "a" "o", match: "o" with NONE => "a" | SOME "b" => "b" end)
    "d" NONEV "m" (SOME (("k", SOME "v"), NONEV)).

Definition ffun_delete : val := λ: "eq" "le" "eqs" "d" "k" "m",
  ffun_insert "eq" "le" "eqs" "d" "k" "d" "m".

Definition ffun_map_loop : val := rec: "loop" "cons" "f" "m" :=
  match: "m" with
    NONE => NONE
  | SOME "p" =>
    "cons" (Fst (Fst "p")) ("f" (Snd (Fst "p"))) ("loop" "cons" "f" (Snd "p"))
  end.

Definition ffun_map : val := λ: "eqs" "f" "d" "m",
  let: "d'" := "f" "d" in
  let: "cons" := λ: "k" "v" "l", ffun_cons_nd "eqs" "d'" "k" "v" "l" in
  ffun_map_loop "cons" "f" "m".

(** ** Specifications *)

Section Proofs.

Context `{!heapGS Σ}.
Context {T : Type} `{!Repr T, EqDecision T, Lexico T}
  `{!StrictOrder (@lexico T _), !TrichotomyT (@lexico T _)}.
Context (eqv lev : val).
Hypothesis eqvP : ∀ (x y : T) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqv (repr x) (repr y) @ E [{ Ψ }].
Hypothesis levP : ∀ (x y : T) E Ψ,
  Ψ #(bool_decide (MSet.le x y)) ⊢ WP lev (repr x) (repr y) @ E [{ Ψ }].

Section Values.

Context {S : Type} `{!Repr S, EqDecision S} (d : S) (eqsv : val).
Hypothesis eqsvP : ∀ (x y : S) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqsv (repr x) (repr y) @ E [{ Ψ }].

Implicit Types (k : T) (v : S) (l : list (T * S)) (m : FFun.ffun T S d).

Lemma repr_ffun_empty : repr (∅ : FFun.ffun T S d) = ffun_empty.
Proof. by rewrite repr_ffunE FFun.to_listE /= [@repr_list]unlock. Qed.

Lemma twp_ffun_empty E Ψ :
  Ψ (repr (∅ : FFun.ffun T S d)) ⊢ WP Val ffun_empty @ E [{ Ψ }].
Proof. by rewrite repr_ffun_empty; iIntros "HΨ"; wp_pures. Qed.

Lemma twp_ffun_lookup k m E Ψ :
  Ψ (repr (m !!! k)) ⊢
  WP ffun_lookup eqv (repr d) (repr k) (repr m) @ E [{ Ψ }].
Proof.
have -> : m !!! k = FFun.lookup_list d k (FFun.to_list m).
  by rewrite FFun.lookupE FFun.to_listE.
rewrite repr_ffunE [@repr_list]unlock.
elim: (FFun.to_list m) Ψ => [|[k' v] l IH] Ψ /=; iIntros "HΨ"; wp_rec; wp_pures.
  by iApply "HΨ".
wp_apply eqvP; case: bool_decide; wp_pures; first by iApply "HΨ".
by iApply IH.
Qed.

Lemma twp_ffun_cons_nd k v l E Ψ :
  Ψ (repr (FFun.cons_nd d k v l)) ⊢
  WP ffun_cons_nd eqsv (repr d) (repr k) (repr v) (repr l) @ E [{ Ψ }].
Proof.
rewrite /FFun.cons_nd; iIntros "HΨ"; wp_lam; wp_pures; wp_apply eqsvP.
case: bool_decide; wp_pures; first by iApply "HΨ".
by rewrite (repr_listE ((k, v) :: l)).
Qed.

Lemma twp_ffun_singleton k v E Ψ :
  Ψ (repr ({[k := v]} : FFun.ffun T S d)) ⊢
  WP ffun_singleton eqsv (repr d) (repr k) (repr v) @ E [{ Ψ }].
Proof.
have e : NONEV = repr ([] : list (T * S)) by rewrite repr_listE.
rewrite repr_ffunE FFun.to_listE FFun.car_singleton.
iIntros "HΨ"; wp_lam; wp_pures; rewrite e.
by wp_apply twp_ffun_cons_nd.
Qed.

Lemma twp_ffun_eq m1 m2 E Ψ :
  Ψ #(bool_decide (m1 = m2)) ⊢
  WP ffun_eq eqv eqsv (repr m1) (repr m2) @ E [{ Ψ }].
Proof.
have -> : bool_decide (m1 = m2) =
    bool_decide (FFun.to_list m1 = FFun.to_list m2).
  by apply: bool_decide_ext; rewrite !FFun.to_listE;
    split=> [->|/FFun.car_inj].
rewrite !repr_ffunE; iIntros "HΨ"; wp_lam; wp_pures.
iApply (twp_eq_list with "HΨ") => -[k1 v1] [k2 v2] Φ _.
iIntros "HΦ"; wp_pures; wp_apply eqvP.
case: (bool_decide_reflect (k1 = k2)) => [<-|nk]; wp_pures; last first.
  by rewrite bool_decide_false //; case.
wp_apply eqsvP; rewrite (bool_decide_ext _ (v1 = v2)) //.
by split=> [[]|->].
Qed.

End Values.

Section Merge.

Context {S1 S2 S3 : Type} `{!Repr S1, !Repr S2, !Repr S3}.
Context `{EqDecision S1, EqDecision S2, EqDecision S3}.
Context (d1 : S1) (d2 : S2) (eqsv : val).
Hypothesis eqsvP : ∀ (x y : S3) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqsv (repr x) (repr y) @ E [{ Ψ }].

#[local] Lemma merge_list_cons (f : S1 → S2 → S3) k1 a xs k2 b ys :
  FFun.merge_list d1 d2 f ((k1, a) :: xs) ((k2, b) :: ys) =
  if bool_decide (k1 = k2) then
    FFun.cons_nd (f d1 d2) k1 (f a b) (FFun.merge_list d1 d2 f xs ys)
  else if bool_decide (MSet.le k1 k2) then
    FFun.cons_nd (f d1 d2) k1 (f a d2)
      (FFun.merge_list d1 d2 f xs ((k2, b) :: ys))
  else
    FFun.cons_nd (f d1 d2) k2 (f d1 b)
      (FFun.merge_list d1 d2 f ((k1, a) :: xs) ys).
Proof.
rewrite /=; case: (trichotomyT lexico k1 k2) => [[k12|<-]|k21].
- have ne : k1 ≠ k2 by exact: FFun.lexico_neq k12.
  rewrite (bool_decide_false _ ne).
  by rewrite (bool_decide_true (MSet.le k1 k2) (or_intror k12)).
- by rewrite (bool_decide_true (k1 = k1) eq_refl).
- have ne : k1 ≠ k2 by move=> e; apply: FFun.lexico_neq k21 (eq_sym e).
  have nle : ¬ MSet.le k1 k2.
    case=> [//|k12]; exact: (irreflexivity lexico k1 (transitivity k12 k21)).
  by rewrite (bool_decide_false _ ne) (bool_decide_false _ nle).
Qed.

#[local] Lemma twp_ffun_merge_loop (f : S1 → S2 → S3) (fv consv : val)
    xs ys E Ψ :
  (∀ a b E Ψ, Ψ (repr (f a b)) ⊢ WP fv (repr a) (repr b) @ E [{ Ψ }]) →
  (∀ k v (l : list (T * S3)) E Ψ,
      Ψ (repr (FFun.cons_nd (f d1 d2) k v l)) ⊢
      WP consv (repr k) (repr v) (repr l) @ E [{ Ψ }]) →
  Ψ (repr (FFun.merge_list d1 d2 f xs ys)) ⊢
  WP ffun_merge_loop eqv lev consv fv (repr d1) (repr d2) (repr xs) (repr ys)
    @ E [{ Ψ }].
Proof.
move=> fvP consP; rewrite [@repr_list]unlock /repr_prod in consP *.
elim: xs ys E Ψ => [|[k1 a] xs IH1] ys E Ψ.
  elim: ys E Ψ => [|[k2 b] ys IH2] E Ψ /=; iIntros "HΨ"; wp_rec; wp_pures.
    by iApply "HΨ".
  wp_apply IH2; wp_pures; wp_apply fvP; wp_pures; by wp_apply consP.
elim: ys E Ψ => [|[k2 b] ys IH2] E Ψ.
  rewrite /=; iIntros "HΨ"; wp_rec; wp_pures.
  wp_apply (IH1 []); wp_pures; wp_apply fvP; wp_pures; by wp_apply consP.
rewrite merge_list_cons [repr ((k1, a) :: _)]/= [repr ((k2, b) :: _)]/=.
iIntros "HΨ"; wp_rec; wp_pures.
wp_apply eqvP; case: (bool_decide_reflect (k1 = k2)) => [<-|ne]; wp_pures.
  wp_apply (IH1 ys); wp_pures; wp_apply fvP; wp_pures; by wp_apply consP.
wp_apply levP; case: (bool_decide_reflect (MSet.le k1 k2)) => [le|nle].
  wp_pures; wp_apply (IH1 ((k2, b) :: ys)); wp_pures; wp_apply fvP; wp_pures.
  by wp_apply consP.
wp_pures; wp_apply IH2; wp_pures; wp_apply fvP; wp_pures; by wp_apply consP.
Qed.

Lemma twp_ffun_merge (f : S1 → S2 → S3) (fv : val)
    (m1 : FFun.ffun T S1 d1) (m2 : FFun.ffun T S2 d2) E Ψ :
  (∀ a b E Ψ, Ψ (repr (f a b)) ⊢ WP fv (repr a) (repr b) @ E [{ Ψ }]) →
  Ψ (repr (FFun.merge f m1 m2)) ⊢
  WP ffun_merge eqv lev eqsv fv (repr d1) (repr d2) (repr m1) (repr m2)
    @ E [{ Ψ }].
Proof.
move=> fvP; rewrite !repr_ffunE !FFun.to_listE [FFun.merge]unlock /=.
iIntros "HΨ"; wp_lam; wp_pures.
wp_apply fvP; wp_pures.
wp_apply (twp_ffun_merge_loop f fv); first exact: fvP.
  move=> k v l E' Φ; iIntros "HΦ"; wp_pures.
  by wp_apply (twp_ffun_cons_nd (f d1 d2) eqsv eqsvP).
by [].
Qed.

End Merge.

Section Insert.

Context {S : Type} `{!Repr S, EqDecision S} (d : S) (eqsv : val).
Hypothesis eqsvP : ∀ (x y : S) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqsv (repr x) (repr y) @ E [{ Ψ }].

Implicit Types (k : T) (v : S) (m : FFun.ffun T S d).

Lemma twp_ffun_insert k v m E Ψ :
  Ψ (repr (<[k:=v]> m)) ⊢
  WP ffun_insert eqv lev eqsv (repr d) (repr k) (repr v) (repr m) @ E [{ Ψ }].
Proof.
have e : (SOMEV ((repr k, SOMEV (repr v)), NONEV))%V =
    repr ({[k := Some v]} : FFun.ffun T (option S) None).
  rewrite repr_ffunE FFun.to_listE FFun.car_singleton /FFun.cons_nd.
  rewrite bool_decide_false //.
  by rewrite [@repr_list]unlock.
iIntros "HΨ"; wp_lam; wp_pures; rewrite e.
wp_apply (twp_ffun_merge d None eqsv eqsvP (λ a o, default a o)).
  by move=> a [b|] E' Φ; iIntros "HΦ"; wp_pures.
by [].
Qed.

Lemma twp_ffun_delete k m E Ψ :
  Ψ (repr (delete k m)) ⊢
  WP ffun_delete eqv lev eqsv (repr d) (repr k) (repr m) @ E [{ Ψ }].
Proof. iIntros "HΨ"; wp_lam; wp_pures; by wp_apply twp_ffun_insert. Qed.

End Insert.

Section Map.

Context {S1 S2 : Type} `{!Repr S1, !Repr S2, EqDecision S1, EqDecision S2}.
Context (d1 : S1) (eqsv : val).
Hypothesis eqsvP : ∀ (x y : S2) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqsv (repr x) (repr y) @ E [{ Ψ }].

#[local] Lemma twp_ffun_map_loop (f : S1 → S2) (fv consv : val) xs E Ψ :
  (∀ a E Ψ, Ψ (repr (f a)) ⊢ WP fv (repr a) @ E [{ Ψ }]) →
  (∀ k v (l : list (T * S2)) E Ψ,
      Ψ (repr (FFun.cons_nd (f d1) k v l)) ⊢
      WP consv (repr k) (repr v) (repr l) @ E [{ Ψ }]) →
  Ψ (repr (FFun.merge_list d1 tt (λ a _, f a) xs [])) ⊢
  WP ffun_map_loop consv fv (repr xs) @ E [{ Ψ }].
Proof.
move=> fvP consP; rewrite [@repr_list]unlock /repr_prod in consP *.
elim: xs E Ψ => [|[k a] xs IH] E Ψ /=; iIntros "HΨ"; wp_rec; wp_pures.
  by iApply "HΨ".
wp_apply IH; wp_pures; wp_apply fvP; wp_pures; by wp_apply consP.
Qed.

Lemma twp_ffun_map (f : S1 → S2) (fv : val) (m : FFun.ffun T S1 d1) E Ψ :
  (∀ a E Ψ, Ψ (repr (f a)) ⊢ WP fv (repr a) @ E [{ Ψ }]) →
  Ψ (repr (FFun.map f m)) ⊢ WP ffun_map eqsv fv (repr d1) (repr m) @ E [{ Ψ }].
Proof.
move=> fvP; rewrite !repr_ffunE !FFun.to_listE [FFun.map]unlock.
rewrite [FFun.merge]unlock /=; iIntros "HΨ"; wp_lam; wp_pures.
wp_apply fvP; wp_pures.
wp_apply (twp_ffun_map_loop f fv); first exact: fvP.
  move=> k v l E' Φ; iIntros "HΦ"; wp_pures.
  by wp_apply (twp_ffun_cons_nd (f d1) eqsv eqsvP).
by [].
Qed.

End Map.

Section Lexico.

Context {S : Type} `{!Repr S, EqDecision S, Lexico S}
  `{!StrictOrder (@lexico S _), !TrichotomyT (@lexico S _)}.
Context (d : S) (eqsv lesv : val).
Hypothesis eqsvP : ∀ (x y : S) E Ψ,
  Ψ #(bool_decide (x = y)) ⊢ WP eqsv (repr x) (repr y) @ E [{ Ψ }].
Hypothesis lesvP : ∀ (x y : S) E Ψ,
  Ψ #(bool_decide (MSet.le x y)) ⊢ WP lesv (repr x) (repr y) @ E [{ Ψ }].

Lemma twp_ffun_le (m1 m2 : FFun.ffun T S d) E Ψ :
  Ψ #(bool_decide (MSet.le m1 m2)) ⊢
  WP ffun_le eqv lev eqsv lesv (repr m1) (repr m2) @ E [{ Ψ }].
Proof.
have -> : bool_decide (MSet.le m1 m2) =
    bool_decide (FFun.to_list m1 = FFun.to_list m2 ∨
                 lexico (FFun.to_list m1) (FFun.to_list m2)).
  apply: bool_decide_ext; rewrite /MSet.le.
  split=> -[e|l]; [left; rewrite e|right|left|right] => //.
  by apply: FFun.car_inj; rewrite -!FFun.to_listE.
rewrite !repr_ffunE; iIntros "HΨ"; wp_lam; wp_pures.
wp_apply (twp_leq_list _ _ (FFun.to_list m1) (FFun.to_list m2)).
- move=> [k1 v1] [k2 v2] Φ; iIntros "_ HΦ"; wp_pures; wp_apply eqvP.
  case: (bool_decide_reflect (k1 = k2)) => [<-|ne]; wp_pures.
    wp_apply eqsvP.
    have -> : bool_decide (v1 = v2) = bool_decide ((k1, v1) = (k1, v2)).
      by apply: bool_decide_ext; split=> [->|[]].
    by iApply "HΦ".
  have nkv : (k1, v1) ≠ (k2, v2) by move=> [/ne].
  by rewrite (bool_decide_false _ nkv); iApply "HΦ".
- move=> [k1 v1] [k2 v2] _ Φ; iIntros "_ HΦ"; wp_pures; wp_apply eqvP.
  case: (bool_decide_reflect (k1 = k2)) => [<-|ne]; wp_pures.
    wp_apply lesvP.
    have -> : bool_decide (MSet.le v1 v2) =
        bool_decide ((k1, v1) = (k1, v2) ∨ lexico (k1, v1) (k1, v2)).
      apply: bool_decide_ext; rewrite /MSet.le; split.
      + by case=> [->|l]; [left|right; right].
      + case=> [[->]|[kk|[_ l]]]; [by left| |by right].
        by case: (irreflexivity lexico k1 kk).
    by iApply "HΦ".
  wp_apply levP.
  have -> : bool_decide (MSet.le k1 k2) =
      bool_decide ((k1, v1) = (k2, v2) ∨ lexico (k1, v1) (k2, v2)).
    apply: bool_decide_ext; rewrite /MSet.le; split.
    + by case=> [/ne|l]; [|right; left].
    + by case=> [[/ne]|[l|[/ne]]]; [|right|].
  by iApply "HΦ".
- done.
- by iIntros "_".
Qed.

End Lexico.

End Proofs.
