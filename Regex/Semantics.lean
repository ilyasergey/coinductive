/-
  Denotational and Operational Semantics of Regular Expressions (CoInd Version)

  This file provides an alternative development of the semantics using the
  explicit CoInd construction from Coinductive/CoInd.lean, via LangCoInd.lean.

  ## Key Advantage of the CoInd Version

  In the CoInd representation, we have the powerful theorem `eq_of_bisimilar`:
  two languages are equal if and only if they are bisimilar. This means:

  1. Coalgebra homomorphisms are **truly unique** (not just bisimilar)
  2. Operational and denotational semantics are **equal** (not just bisimilar)

  This is because CoInd represents the final coalgebra explicitly as the limit
  of finite approximations, and equal approximations imply equal values.

  Compare with Semantics.lean, where we only get bisimilarity results because
  the native inductive encoding doesn't automatically give us extensionality.
-/

import Regex.Expressions
import Regex.Languages

namespace Regex.Semantics

open Exp
open Regex.Languages
open Regex.Languages.Lang

/-! ## Coalgebra Homomorphism

A function f : Exp A → Lang A is a coalgebra homomorphism if:
1. It preserves eps: (f e).eps = Exp.eps e
2. It preserves delta: (f e).delta a = f (Exp.delta e a)

In the CoInd version, we can require **strict equality** for delta,
not just bisimilarity, because bisimilarity implies equality.
-/

/-- A coalgebra homomorphism preserves the B-coalgebra structure -/
structure IsCoalgebraHom [DecidableEq A] (f : Exp A → Lang A) : Prop where
  preserves_eps : ∀ e, (f e).eps = Exp.eps e
  preserves_delta : ∀ e a, Bisimilar ((f e).delta a) (f (Exp.delta e a))

/-- Strict version: delta is preserved with equality (stronger) -/
structure IsCoalgebraHomStrict [DecidableEq A] (f : Exp A → Lang A) : Prop where
  preserves_eps : ∀ e, (f e).eps = Exp.eps e
  preserves_delta : ∀ e a, (f e).delta a = f (Exp.delta e a)

/-- Strict implies non-strict -/
theorem IsCoalgebraHomStrict.toHom [DecidableEq A] {f : Exp A → Lang A}
    (h : IsCoalgebraHomStrict f) : IsCoalgebraHom f where
  preserves_eps := h.preserves_eps
  preserves_delta := fun e a => by rw [h.preserves_delta]; exact Bisimilar.refl _

/-! ## Uniqueness of Coalgebra Homomorphisms

This is the key lemma: any two coalgebra homomorphisms into Lang
(the final coalgebra) produce **equal** results.

This is stronger than Semantics.lean, which only proves bisimilarity.
-/

theorem uniqueCoalgebraHom_aux [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (k : Nat) (e : Exp A) :
    BisimilarN k (f e) (g e) := by
  induction k generalizing e with
  | zero => trivial
  | succ n ih =>
    constructor
    · calc (f e).eps = Exp.eps e := hf.preserves_eps e
        _ = (g e).eps := (hg.preserves_eps e).symm
    · intro a
      have hf_delta := hf.preserves_delta e a
      have hg_delta := hg.preserves_delta e a
      apply BisimilarN.trans (hf_delta.toN n)
      apply BisimilarN.trans (ih (Exp.delta e a))
      exact BisimilarN.symm (hg_delta.toN n)

theorem uniqueCoalgebraHom_bisim [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (e : Exp A) : Bisimilar (f e) (g e) :=
  fun k => uniqueCoalgebraHom_aux hf hg k e

/-- The key theorem: coalgebra homomorphisms are **equal**, not just bisimilar!
    This is the power of the CoInd representation. -/
theorem uniqueCoalgebraHom [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (e : Exp A) : f e = g e :=
  eq_of_bisimilar (uniqueCoalgebraHom_bisim hf hg e)

/-! ## Operational Semantics

A function has "operational structure" if:
- (f e).eps = Exp.eps e
- (f e).delta a = f (Exp.delta e a)  (strict equality!)

This immediately implies it's a coalgebra homomorphism.
-/

/-- A function has operational-style structure if it directly uses Exp's coalgebra -/
def HasOperationalStructure [DecidableEq A] (f : Exp A → Lang A) : Prop :=
  ∀ e, (f e).eps = Exp.eps e ∧ ∀ a, (f e).delta a = f (Exp.delta e a)

/-- Any function with operational structure is a strict coalgebra homomorphism -/
theorem operationalStructure_isCoalgebraHomStrict [DecidableEq A]
    {f : Exp A → Lang A} (h : HasOperationalStructure f) : IsCoalgebraHomStrict f where
  preserves_eps := fun e => (h e).1
  preserves_delta := fun e a => (h e).2 a

/-- Any function with operational structure is a coalgebra homomorphism -/
theorem operationalStructure_isCoalgebraHom [DecidableEq A]
    {f : Exp A → Lang A} (h : HasOperationalStructure f) : IsCoalgebraHom f :=
  (operationalStructure_isCoalgebraHomStrict h).toHom

/-- Operational is a coalgebra homomorphism -/
theorem OperationalIsCoalgebraHomomorphism [DecidableEq A]
    {op : Exp A → Lang A} (h : HasOperationalStructure op) : IsCoalgebraHom op :=
  operationalStructure_isCoalgebraHom h

/-! ## Specifications for Language Operations

We define indexed specifications for Zero, One, Singleton, Comp, and Star languages.
-/

/-- Indexed specification for Zero language -/
def IsZeroLangN (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = false ∧ ∀ a, IsZeroLangN n (L.delta a)

def IsZeroLang (L : Lang A) : Prop := ∀ k, IsZeroLangN k L

/-- Indexed specification for One language -/
def IsOneLangN (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = true ∧ ∀ a, IsZeroLangN n (L.delta a)

def IsOneLang (L : Lang A) : Prop := ∀ k, IsOneLangN k L

/-- Indexed specification for Singleton language -/
def IsSingletonLangN [DecidableEq A] (c : A) (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = false ∧ ∀ a, if c = a then IsOneLangN n (L.delta a) else IsZeroLangN n (L.delta a)

def IsSingletonLang [DecidableEq A] (c : A) (L : Lang A) : Prop := ∀ k, IsSingletonLangN c k L

/-! ## Helper lemmas for language specifications -/

theorem IsZeroLang.eps_false {L : Lang A} (h : IsZeroLang L) : L.eps = false :=
  (h 1).1

theorem IsZeroLang.delta {L : Lang A} (h : IsZeroLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a

theorem IsOneLang.eps_true {L : Lang A} (h : IsOneLang L) : L.eps = true :=
  (h 1).1

theorem IsOneLang.delta {L : Lang A} (h : IsOneLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a

theorem IsSingletonLang.eps_false [DecidableEq A] {c : A} {L : Lang A} (h : IsSingletonLang c L) :
    L.eps = false :=
  (h 1).1

/-! ## Bisimilarity for specification lemmas -/

theorem IsZeroLang.bisimN {L1 L2 : Lang A} (h1 : IsZeroLang L1) (h2 : IsZeroLang L2) (k : Nat) :
    BisimilarN k L1 L2 := by
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [h1.eps_false, h2.eps_false]
    · intro a
      exact ih (h1.delta a) (h2.delta a)

theorem IsZeroLang.bisim {L1 L2 : Lang A} (h1 : IsZeroLang L1) (h2 : IsZeroLang L2) :
    Bisimilar L1 L2 := fun k => IsZeroLang.bisimN h1 h2 k

theorem IsOneLang.bisimN {L1 L2 : Lang A} (h1 : IsOneLang L1) (h2 : IsOneLang L2) (k : Nat) :
    BisimilarN k L1 L2 := by
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [h1.eps_true, h2.eps_true]
    · intro a
      exact IsZeroLang.bisimN (h1.delta a) (h2.delta a) n

theorem IsOneLang.bisim {L1 L2 : Lang A} (h1 : IsOneLang L1) (h2 : IsOneLang L2) :
    Bisimilar L1 L2 := fun k => IsOneLang.bisimN h1 h2 k

/-! ## Comp and Star Specifications -/

/-- Specification for language composition function -/
structure IsCompFn (langZero langOne : Lang A) (comp : Lang A → Lang A → Lang A) : Prop where
  eps_eq : ∀ L1 L2, (comp L1 L2).eps = (L1.eps && L2.eps)
  delta_eq : ∀ L1 L2 a, (comp L1 L2).delta a =
    plus (comp (L1.delta a) L2) (comp (if L1.eps then langOne else langZero) (L2.delta a))

/-- Specification for language star function -/
structure IsStarFn (comp : Lang A → Lang A → Lang A) (star : Lang A → Lang A) : Prop where
  eps_eq : ∀ L, (star L).eps = true
  delta_eq : ∀ L a, (star L).delta a = comp (L.delta a) (star L)

/-! ## Congruence Lemmas for Bisimilarity -/

theorem Bisimilar.plus_congr {L1 L1' L2 L2' : Lang A}
    (h1 : Bisimilar L1 L1') (h2 : Bisimilar L2 L2') :
    Bisimilar (plus L1 L2) (plus L1' L2') := by
  intro k
  induction k generalizing L1 L1' L2 L2' with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [plus_eps, plus_eps, (h1 (n+1)).1, (h2 (n+1)).1]
    · intro a
      rw [plus_delta, plus_delta]
      exact ih (fun m => (h1 (m+1)).2 a) (fun m => (h2 (m+1)).2 a)

/-- BisimilarN version of plus_congr -/
theorem BisimilarN.plus_congr {L1 L1' L2 L2' : Lang A} {k : Nat}
    (h1 : BisimilarN k L1 L1') (h2 : BisimilarN k L2 L2') :
    BisimilarN k (plus L1 L2) (plus L1' L2') := by
  induction k generalizing L1 L1' L2 L2' with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [plus_eps, plus_eps, h1.1, h2.1]
    · intro a
      rw [plus_delta, plus_delta]
      exact ih (h1.2 a) (h2.2 a)

/-- Helper for comp congruence with explicit recursion -/
theorem compCongruenceHelper {langZero langOne : Lang A}
    (_hZero : IsZeroLang langZero) (_hOne : IsOneLang langOne)
    {comp : Lang A → Lang A → Lang A} (hComp : IsCompFn langZero langOne comp)
    {L1 L1' L2 L2' : Lang A} (k : Nat)
    (h1 : ∀ n, n ≤ k + 1 → BisimilarN n L1 L1')
    (h2 : ∀ n, n ≤ k + 1 → BisimilarN n L2 L2') :
    BisimilarN (k + 1) (comp L1 L2) (comp L1' L2') := by
  induction k generalizing L1 L1' L2 L2' with
  | zero =>
    constructor
    · rw [hComp.eps_eq, hComp.eps_eq]
      have h1' := h1 1 (Nat.le_refl 1)
      have h2' := h2 1 (Nat.le_refl 1)
      rw [h1'.1, h2'.1]
    · intro a; trivial
  | succ n ih =>
    constructor
    · rw [hComp.eps_eq, hComp.eps_eq]
      have h1' := h1 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))
      have h2' := h2 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))
      rw [h1'.1, h2'.1]
    · intro a
      rw [hComp.delta_eq, hComp.delta_eq]
      apply BisimilarN.plus_congr
      · -- comp (L1.delta a) L2 ≈_{n+1} comp (L1'.delta a) L2'
        apply ih
        · intro m hm
          have h1m := h1 (m + 1) (Nat.add_le_add_right hm 1)
          exact h1m.delta_bisim a
        · intro m hm
          exact h2 m (Nat.le_trans hm (Nat.le_succ (n + 1)))
      · -- comp (if L1.eps then langOne else langZero) (L2.delta a) ≈_{n+1} ...
        have heps : L1.eps = L1'.eps := (h1 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))).1
        cases hL1eps : L1.eps with
        | false =>
          have hL1'eps : L1'.eps = false := heps ▸ hL1eps
          simp only [hL1'eps]
          apply ih
          · intro m _; exact BisimilarN.refl m langZero
          · intro m hm
            have h2m := h2 (m + 1) (Nat.add_le_add_right hm 1)
            exact h2m.delta_bisim a
        | true =>
          have hL1'eps : L1'.eps = true := heps ▸ hL1eps
          simp only [hL1'eps]
          apply ih
          · intro m _; exact BisimilarN.refl m langOne
          · intro m hm
            have h2m := h2 (m + 1) (Nat.add_le_add_right hm 1)
            exact h2m.delta_bisim a

theorem Bisimilar.comp_congr {langZero langOne : Lang A}
    {comp : Lang A → Lang A → Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne) (hComp : IsCompFn langZero langOne comp)
    {L1 L1' L2 L2' : Lang A}
    (h1 : Bisimilar L1 L1') (h2 : Bisimilar L2 L2') :
    Bisimilar (comp L1 L2) (comp L1' L2') := by
  intro k
  cases k with
  | zero => trivial
  | succ n =>
    apply compCongruenceHelper hZero hOne hComp
    · intro m _; exact h1 m
    · intro m _; exact h2 m

/-! ## Denotational Semantics

The denotational semantics maps expression constructors to language constructors.
-/

/-- A function has denotational structure parameterized by lang operations -/
structure HasDenotationalStructure [DecidableEq A]
    (langZero langOne : Lang A)
    (langComp : Lang A → Lang A → Lang A)
    (langStar : Lang A → Lang A)
    (f : Exp A → Lang A) : Prop where
  zero_spec : IsZeroLang (f .zero)
  one_spec : IsOneLang (f .one)
  char_spec : ∀ c, IsSingletonLang c (f (.char c))
  plus_spec : ∀ e1 e2, (f (.plus e1 e2)).eps = ((f e1).eps || (f e2).eps) ∧
    ∀ a, Bisimilar ((f (.plus e1 e2)).delta a) (plus ((f e1).delta a) ((f e2).delta a))
  comp_spec : ∀ e1 e2, Bisimilar (f (.comp e1 e2)) (langComp (f e1) (f e2))
  star_spec : ∀ e, Bisimilar (f (.star e)) (langStar (f e))
  langZero_spec : IsZeroLang langZero
  langOne_spec : IsOneLang langOne
  langComp_spec : IsCompFn langZero langOne langComp
  langStar_spec : IsStarFn langComp langStar

/-! ## Denotational preserves eps -/

theorem denotational_preserves_eps [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {f : Exp A → Lang A}
    (hf : HasDenotationalStructure langZero langOne langComp langStar f)
    (e : Exp A) : (f e).eps = Exp.eps e := by
  induction e with
  | zero => exact hf.zero_spec.eps_false
  | one => exact hf.one_spec.eps_true
  | char c => exact (hf.char_spec c).eps_false
  | plus e1 e2 ih1 ih2 =>
    simp only [Exp.eps]
    rw [(hf.plus_spec e1 e2).1, ih1, ih2]
  | comp e1 e2 ih1 ih2 =>
    simp only [Exp.eps]
    have hbisim := hf.comp_spec e1 e2
    have heps : (langComp (f e1) (f e2)).eps = ((f e1).eps && (f e2).eps) :=
      hf.langComp_spec.eps_eq (f e1) (f e2)
    rw [← ih1, ← ih2, ← heps]
    exact (hbisim 1).eps_eq
  | star e1 _ =>
    simp only [Exp.eps]
    have hbisim := hf.star_spec e1
    have heps : (langStar (f e1)).eps = true := hf.langStar_spec.eps_eq (f e1)
    rw [← heps]
    exact (hbisim 1).eps_eq

/-! ## Denotational preserves delta (up to bisimilarity) -/

theorem denotational_preserves_delta [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {f : Exp A → Lang A}
    (hf : HasDenotationalStructure langZero langOne langComp langStar f)
    (e : Exp A) (a : A) : Bisimilar ((f e).delta a) (f (Exp.delta e a)) := by
  induction e with
  | zero =>
    simp only [Exp.delta]
    exact IsZeroLang.bisim (hf.zero_spec.delta a) hf.zero_spec
  | one =>
    simp only [Exp.delta]
    exact IsZeroLang.bisim (hf.one_spec.delta a) hf.zero_spec
  | char c =>
    simp only [Exp.delta]
    by_cases heq : a = c
    · subst heq
      simp only [↓reduceIte]
      have hspec := hf.char_spec a
      have hdelta_one : IsOneLang ((f (.char a)).delta a) := by
        intro k
        have hchar := hspec (k + 1)
        have h := hchar.2 a
        simp only [↓reduceIte] at h
        exact h
      exact IsOneLang.bisim hdelta_one hf.one_spec
    · simp only [if_neg heq]
      have hspec := hf.char_spec c
      have hne : c ≠ a := Ne.symm heq
      have hdelta_zero : IsZeroLang ((f (.char c)).delta a) := by
        intro k
        have hchar := hspec (k + 1)
        have h := hchar.2 a
        simp only [if_neg hne] at h
        exact h
      exact IsZeroLang.bisim hdelta_zero hf.zero_spec
  | plus e1 e2 ih1 ih2 =>
    simp only [Exp.delta]
    have hplus := (hf.plus_spec e1 e2).2 a
    apply Bisimilar.trans hplus
    apply Bisimilar.trans (Bisimilar.plus_congr ih1 ih2)
    have hplus'_eps := (hf.plus_spec (Exp.delta e1 a) (Exp.delta e2 a)).1
    have hplus'_delta := (hf.plus_spec (Exp.delta e1 a) (Exp.delta e2 a)).2
    intro k
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · simp only [plus_eps]
        rw [hplus'_eps]
      · intro b
        rw [plus_delta]
        exact Bisimilar.symm (hplus'_delta b) n
  | comp e1 e2 ih1 ih2 =>
    simp only [Exp.delta]
    have hcomp := hf.comp_spec e1 e2
    have hcomp_delta : ∀ b, Bisimilar ((f (.comp e1 e2)).delta b) ((langComp (f e1) (f e2)).delta b) := by
      intro b k
      exact (hcomp (k + 1)).delta_bisim b
    apply Bisimilar.trans (hcomp_delta a)
    have hdelta_eq := hf.langComp_spec.delta_eq (f e1) (f e2) a
    intro k
    rw [hdelta_eq]
    have hcomp1 : Bisimilar (langComp ((f e1).delta a) (f e2)) (f (.comp (Exp.delta e1 a) e2)) := by
      apply Bisimilar.trans _ (Bisimilar.symm (hf.comp_spec (Exp.delta e1 a) e2))
      apply Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec
      · exact ih1
      · exact Bisimilar.refl _
    have heps_eq : (f e1).eps = Exp.eps e1 := denotational_preserves_eps hf e1
    have hcomp2 : Bisimilar (langComp (if (f e1).eps then langOne else langZero) ((f e2).delta a))
                            (f (.comp (if Exp.eps e1 then .one else .zero) (Exp.delta e2 a))) := by
      apply Bisimilar.trans _ (Bisimilar.symm (hf.comp_spec (if Exp.eps e1 then .one else .zero) (Exp.delta e2 a)))
      apply Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec
      · rw [heps_eq]
        cases Exp.eps e1 with
        | false => exact Bisimilar.symm (IsZeroLang.bisim hf.zero_spec hf.langZero_spec)
        | true => exact Bisimilar.symm (IsOneLang.bisim hf.one_spec hf.langOne_spec)
      · exact ih2
    have hplus_congr := Bisimilar.plus_congr hcomp1 hcomp2
    apply BisimilarN.trans (hplus_congr k)
    have hplus_spec := hf.plus_spec (.comp (Exp.delta e1 a) e2) (.comp (if Exp.eps e1 then .one else .zero) (Exp.delta e2 a))
    apply BisimilarN.symm
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · rw [hplus_spec.1, plus_eps]
      · intro b
        rw [plus_delta]
        exact hplus_spec.2 b n
  | star e1 ih1 =>
    simp only [Exp.delta]
    have hstar := hf.star_spec e1
    have hstar_delta : ∀ b, Bisimilar ((f (.star e1)).delta b) ((langStar (f e1)).delta b) := by
      intro b k
      exact (hstar (k + 1)).delta_bisim b
    apply Bisimilar.trans (hstar_delta a)
    have hdelta_eq := hf.langStar_spec.delta_eq (f e1) a
    intro k
    rw [hdelta_eq]
    apply BisimilarN.symm
    apply BisimilarN.trans ((hf.comp_spec (Exp.delta e1 a) (.star e1)) k)
    exact (Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec (Bisimilar.symm ih1) hstar) k

/-- Denotational is a coalgebra homomorphism -/
theorem DenotationalIsCoalgebraHomomorphism [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {f : Exp A → Lang A}
    (hf : HasDenotationalStructure langZero langOne langComp langStar f) : IsCoalgebraHom f where
  preserves_eps := denotational_preserves_eps hf
  preserves_delta := denotational_preserves_delta hf

/-! ## Main Theorems: Operational and Denotational are Equal

The key difference from Semantics.lean: we get **equality**, not just bisimilarity!
-/

/-- Main theorem: any two coalgebra homomorphisms are **equal** -/
theorem semantics_equal [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (e : Exp A) : f e = g e :=
  uniqueCoalgebraHom hf hg e

/-- Operational and Denotational are **equal** (not just bisimilar!)

This is the main payoff of using the CoInd representation: bisimilarity
implies equality, so coalgebra homomorphism uniqueness gives us actual
equality of the semantics functions. -/
theorem OperationalAndDenotationalAreEqual [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {op den : Exp A → Lang A}
    (hop : HasOperationalStructure op)
    (hden : HasDenotationalStructure langZero langOne langComp langStar den)
    (e : Exp A) : op e = den e :=
  semantics_equal
    (OperationalIsCoalgebraHomomorphism hop)
    (DenotationalIsCoalgebraHomomorphism hden)
    e

/-! ## Summary

We have proven stronger results than in Semantics.lean:

1. `uniqueCoalgebraHom` - Any two coalgebra homomorphisms f, g : Exp → Lang
   are **equal** (not just bisimilar).

2. `OperationalAndDenotationalAreEqual` - The main theorem: operational
   and denotational semantics are **equal** (not just bisimilar).

The key insight is that by using the explicit CoInd construction where
languages are represented as limits of finite approximations, we get
the powerful `eq_of_bisimilar` theorem: bisimilar languages are equal.

This demonstrates the advantage of working with explicit final coalgebra
constructions: we can prove stronger equational properties.
-/

end Regex.Semantics
