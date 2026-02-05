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
    refine ⟨by rw [hf.preserves_eps, hg.preserves_eps], fun a => ?_⟩
    exact BisimilarN.trans ((hf.preserves_delta e a).toN n)
      (BisimilarN.trans (ih (Exp.delta e a)) (BisimilarN.symm ((hg.preserves_delta e a).toN n)))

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

/-! ## Singleton Language Specification -/

/-- Indexed specification for Singleton language -/
def IsSingletonLangN [DecidableEq A] (c : A) (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = false ∧ ∀ a, if c = a then Lang.IsOneLangN n (L.delta a) else Lang.IsZeroLangN n (L.delta a)

def IsSingletonLang [DecidableEq A] (c : A) (L : Lang A) : Prop := ∀ k, IsSingletonLangN c k L

theorem IsSingletonLang.eps_false [DecidableEq A] {c : A} {L : Lang A} (h : IsSingletonLang c L) :
    L.eps = false :=
  (h 1).1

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
  | plus e1 e2 ih1 ih2 => simp only [Exp.eps, (hf.plus_spec e1 e2).1, ih1, ih2]
  | comp e1 e2 ih1 ih2 =>
    simp only [Exp.eps, ← ih1, ← ih2, ← hf.langComp_spec.eps_eq (f e1) (f e2)]
    exact (hf.comp_spec e1 e2 1).eps_eq
  | star e1 _ =>
    simp only [Exp.eps, ← hf.langStar_spec.eps_eq (f e1)]
    exact (hf.star_spec e1 1).eps_eq

/-! ## Denotational preserves delta (up to bisimilarity) -/

theorem denotational_preserves_delta [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {f : Exp A → Lang A}
    (hf : HasDenotationalStructure langZero langOne langComp langStar f)
    (e : Exp A) (a : A) : Bisimilar ((f e).delta a) (f (Exp.delta e a)) := by
  induction e with
  | zero => simp only [Exp.delta]; exact IsZeroLang.bisim (hf.zero_spec.delta a) hf.zero_spec
  | one => simp only [Exp.delta]; exact IsZeroLang.bisim (hf.one_spec.delta a) hf.zero_spec
  | char c =>
    simp only [Exp.delta]; by_cases heq : a = c
    · subst heq; simp only [↓reduceIte]
      have hdelta_one : IsOneLang ((f (.char a)).delta a) := fun k => by
        have h := (hf.char_spec a (k+1)).2 a; simp only [↓reduceIte] at h; exact h
      exact IsOneLang.bisim hdelta_one hf.one_spec
    · simp only [if_neg heq]
      have hdelta_zero : IsZeroLang ((f (.char c)).delta a) := fun k => by
        have h := (hf.char_spec c (k+1)).2 a; simp only [if_neg (Ne.symm heq)] at h; exact h
      exact IsZeroLang.bisim hdelta_zero hf.zero_spec
  | plus e1 e2 ih1 ih2 =>
    simp only [Exp.delta]
    apply Bisimilar.trans ((hf.plus_spec e1 e2).2 a)
    apply Bisimilar.trans (Bisimilar.plus_congr ih1 ih2)
    intro k; cases k with
    | zero => trivial
    | succ n => exact ⟨by simp only [plus_eps, (hf.plus_spec _ _).1], fun b => by rw [plus_delta]; exact Bisimilar.symm ((hf.plus_spec _ _).2 b) n⟩
  | comp e1 e2 ih1 ih2 =>
    simp only [Exp.delta]
    apply Bisimilar.trans (fun k => (hf.comp_spec e1 e2 (k+1)).delta_bisim a)
    have heps_eq : (f e1).eps = Exp.eps e1 := denotational_preserves_eps hf e1
    have hcomp1 : Bisimilar (langComp ((f e1).delta a) (f e2)) (f (.comp (Exp.delta e1 a) e2)) :=
      Bisimilar.trans (Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec ih1 (Bisimilar.refl _))
        (Bisimilar.symm (hf.comp_spec _ _))
    have hcomp2 : Bisimilar (langComp (if (f e1).eps then langOne else langZero) ((f e2).delta a))
                            (f (.comp (if Exp.eps e1 then .one else .zero) (Exp.delta e2 a))) := by
      apply Bisimilar.trans _ (Bisimilar.symm (hf.comp_spec _ _))
      apply Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec _ ih2
      rw [heps_eq]; cases Exp.eps e1 with
      | false => exact Bisimilar.symm (IsZeroLang.bisim hf.zero_spec hf.langZero_spec)
      | true => exact Bisimilar.symm (IsOneLang.bisim hf.one_spec hf.langOne_spec)
    intro k; rw [hf.langComp_spec.delta_eq]
    apply BisimilarN.trans ((Bisimilar.plus_congr hcomp1 hcomp2) k)
    apply BisimilarN.symm; cases k with
    | zero => trivial
    | succ n => exact ⟨by rw [(hf.plus_spec _ _).1, plus_eps], fun b => by rw [plus_delta]; exact (hf.plus_spec _ _).2 b n⟩
  | star e1 ih1 =>
    simp only [Exp.delta]
    apply Bisimilar.trans (fun k => (hf.star_spec e1 (k+1)).delta_bisim a)
    intro k; rw [hf.langStar_spec.delta_eq]
    exact BisimilarN.symm (BisimilarN.trans ((hf.comp_spec _ _) k)
      ((Bisimilar.comp_congr hf.langZero_spec hf.langOne_spec hf.langComp_spec (Bisimilar.symm ih1) (hf.star_spec e1)) k))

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
