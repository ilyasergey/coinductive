/-
  Denotational and Operational Semantics of Regular Expressions

  This file corresponds to Semantics.dfy from the paper
  "Well-Behaved (Co)algebraic Semantics of Regular Expressions in Dafny"

  The main theorem proves that the denotational and operational semantics
  are bisimilar - they are "well-behaved" in the sense that they agree
  up to coinductive equality.
-/

import Regex.Expressions
import Regex.Languages

namespace HITrees.Regex

open Exp Lang

/-! ## Coalgebra Homomorphism

A function f : Exp A → Lang A is a coalgebra homomorphism if:
1. It preserves eps: (f e).eps = Exp.eps e
2. It preserves delta: (f e).delta a ≈ f (Exp.delta e a)

The key theorem is that any two coalgebra homomorphisms are bisimilar.
-/

/-- A coalgebra homomorphism preserves the B-coalgebra structure -/
structure IsCoalgebraHom [DecidableEq A] (f : Exp A → Lang A) : Prop where
  preserves_eps : ∀ e, (f e).eps = Exp.eps e
  preserves_delta : ∀ e a, Bisimilar ((f e).delta a) (f (Exp.delta e a))

/-! ## Uniqueness of Coalgebra Homomorphisms

This is the key lemma: any two coalgebra homomorphisms into Lang
(the final coalgebra) are bisimilar.

This corresponds to `UniqueCoalgebraHomomorphism` in Semantics.dfy.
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

theorem uniqueCoalgebraHom [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (e : Exp A) : Bisimilar (f e) (g e) :=
  fun k => uniqueCoalgebraHom_aux hf hg k e

/-! ## Operational Semantics

The operational semantics is defined by the identity on the coalgebra structure:
```
function Operational<A(==)>(e: Exp): Lang {
  Alpha(Eps(e), (a: A) => Operational(Delta(e)(a)))
}
```

A function has "operational structure" if:
- (f e).eps = Exp.eps e
- (f e).delta a = f (Exp.delta e a)  (strict equality!)

This immediately implies it's a coalgebra homomorphism.
-/

/-- A function has operational-style structure if it directly uses Exp's coalgebra -/
def HasOperationalStructure [DecidableEq A] (f : Exp A → Lang A) : Prop :=
  ∀ e, (f e).eps = Exp.eps e ∧ ∀ a, (f e).delta a = f (Exp.delta e a)

/-- Any function with operational structure is a coalgebra homomorphism -/
theorem operationalStructure_isCoalgebraHom [DecidableEq A]
    {f : Exp A → Lang A} (h : HasOperationalStructure f) : IsCoalgebraHom f where
  preserves_eps := fun e => (h e).1
  preserves_delta := fun e a => by rw [(h e).2 a]; exact Bisimilar.refl _

/-- Operational is a coalgebra homomorphism (corresponds to OperationalIsCoalgebraHomomorphism) -/
theorem OperationalIsCoalgebraHomomorphism [DecidableEq A]
    {op : Exp A → Lang A} (h : HasOperationalStructure op) : IsCoalgebraHom op :=
  operationalStructure_isCoalgebraHom h

/-! ## Denotational Semantics

The denotational semantics maps expression constructors to language constructors.
We parameterize by Zero and One languages and lang operations comp/star.
-/

/-- Indexed specification for Singleton language -/
def IsSingletonLangN [DecidableEq A] (c : A) (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = false ∧ ∀ a, if c = a then IsOneLangN n (L.delta a) else IsZeroLangN n (L.delta a)

def IsSingletonLang [DecidableEq A] (c : A) (L : Lang A) : Prop := ∀ k, IsSingletonLangN c k L

/-- A function has denotational structure parameterized by lang operations -/
structure HasDenotationalStructure [DecidableEq A]
    (langZero langOne : Lang A)
    (langComp : Lang A → Lang A → Lang A)
    (langStar : Lang A → Lang A)
    (f : Exp A → Lang A) : Prop where
  /-- Zero maps to Zero language -/
  zero_spec : IsZeroLang (f .zero)
  /-- One maps to One language -/
  one_spec : IsOneLang (f .one)
  /-- Char maps to Singleton language -/
  char_spec : ∀ c, IsSingletonLang c (f (.char c))
  /-- Plus uses language Plus -/
  plus_spec : ∀ e1 e2, (f (.plus e1 e2)).eps = ((f e1).eps || (f e2).eps) ∧
    ∀ a, Bisimilar ((f (.plus e1 e2)).delta a) (Lang.plus ((f e1).delta a) ((f e2).delta a))
  /-- Comp uses language Comp -/
  comp_spec : ∀ e1 e2, Bisimilar (f (.comp e1 e2)) (langComp (f e1) (f e2))
  /-- Star uses language Star -/
  star_spec : ∀ e, Bisimilar (f (.star e)) (langStar (f e))
  /-- langZero satisfies IsZeroLang -/
  langZero_spec : IsZeroLang langZero
  /-- langOne satisfies IsOneLang -/
  langOne_spec : IsOneLang langOne
  /-- langComp satisfies the Comp spec -/
  langComp_spec : IsCompFn langZero langOne langComp
  /-- langStar satisfies the Star spec -/
  langStar_spec : IsStarFn langComp langStar

/-! ## Helper lemmas -/

theorem IsSingletonLang.eps_false [DecidableEq A] {c : A} {L : Lang A} (h : IsSingletonLang c L) :
    L.eps = false :=
  (h 1).1

/-! ## Denotational preserves eps

The first coalgebra homomorphism property: (Denotational e).eps = Exp.eps e
-/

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

/-! ## Denotational preserves delta (up to bisimilarity)

The second coalgebra homomorphism property.
-/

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
    -- Need: Plus(f(delta e1 a), f(delta e2 a)) ≈ f(Plus(delta e1 a, delta e2 a))
    have hplus'_eps := (hf.plus_spec (Exp.delta e1 a) (Exp.delta e2 a)).1
    have hplus'_delta := (hf.plus_spec (Exp.delta e1 a) (Exp.delta e2 a)).2
    intro k
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · match hL1 : f (Exp.delta e1 a), hL2 : f (Exp.delta e2 a) with
        | .mk e1' d1', .mk e2' d2' =>
          simp only [Lang.plus, Lang.eps_mk]
          rw [hplus'_eps]
          simp only [hL1, hL2, Lang.eps_mk]
      · intro b
        match hL1 : f (Exp.delta e1 a), hL2 : f (Exp.delta e2 a) with
        | .mk e1' d1', .mk e2' d2' =>
          simp only [Lang.plus, Lang.delta_mk]
          have h := hplus'_delta b
          simp only [hL1, hL2, Lang.delta_mk] at h
          exact Bisimilar.symm h n
  | comp e1 e2 ih1 ih2 =>
    simp only [Exp.delta]
    -- Goal: f(comp e1 e2).delta a ≈ f(plus (comp (delta e1 a) e2) (comp (if eps e1 then one else zero) (delta e2 a)))
    -- Strategy:
    -- 1. f(comp e1 e2).delta a ≈ (langComp (f e1) (f e2)).delta a (by comp_spec)
    -- 2. (langComp (f e1) (f e2)).delta a = plus(langComp(...), langComp(...)) (by langComp_spec)
    -- 3. plus(langComp(...), langComp(...)) ≈ plus(f(comp...), f(comp...)) (by comp_congr twice)
    -- 4. plus(f(comp...), f(comp...)) ≈ f(plus(comp..., comp...)) (by plus_spec)
    have hcomp := hf.comp_spec e1 e2
    have hcomp_delta : ∀ b, Bisimilar ((f (.comp e1 e2)).delta b) ((langComp (f e1) (f e2)).delta b) := by
      intro b k
      exact (hcomp (k + 1)).delta_bisim b
    apply Bisimilar.trans (hcomp_delta a)
    -- Now goal: (langComp (f e1) (f e2)).delta a ≈ f(plus ...)
    have hdelta_eq := hf.langComp_spec.delta_eq (f e1) (f e2) a
    -- Step 2: rewrite LHS
    intro k
    rw [hdelta_eq]
    -- Goal: plus(langComp((f e1).delta a, f e2), langComp(if..., (f e2).delta a)) ≈N f(plus(comp..., comp...))
    -- Step 3: Show langComp terms ≈ f(comp ...) terms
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
    -- plus(langComp..., langComp...) ≈ plus(f(comp...), f(comp...))
    have hplus_congr := Bisimilar.plus_congr hcomp1 hcomp2
    apply BisimilarN.trans (hplus_congr k)
    -- Goal: plus(f(comp...), f(comp...)) ≈N f(plus(comp..., comp...))
    -- Use plus_spec in reverse
    have hplus_spec := hf.plus_spec (.comp (Exp.delta e1 a) e2) (.comp (if Exp.eps e1 then .one else .zero) (Exp.delta e2 a))
    -- hplus_spec says: f(plus ...).eps = ... and f(plus ...).delta b ≈ plus((f e1).delta b, (f e2).delta b)
    apply BisimilarN.symm
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · -- eps equality: (f(plus...)).eps = (f(comp1)).eps || (f(comp2)).eps
        -- And plus(f(comp1), f(comp2)).eps = (f(comp1)).eps || (f(comp2)).eps
        rw [hplus_spec.1, plus_eps]
      · -- delta bisimilarity
        intro b
        -- Goal: (f(plus...)).delta b ≈N (f(comp1).plus f(comp2)).delta b
        -- hplus_spec.2 b : (f(plus...)).delta b ≈ plus((f(comp1)).delta b, (f(comp2)).delta b)
        -- And (f(comp1).plus f(comp2)).delta b = (f(comp1)).delta b).plus ((f(comp2)).delta b)
        rw [plus_delta]
        exact hplus_spec.2 b n
  | star e1 ih1 =>
    simp only [Exp.delta]
    -- f(star e1).delta a ≈ f(comp (delta e1 a) (star e1))
    have hstar := hf.star_spec e1
    have hstar_delta : ∀ b, Bisimilar ((f (.star e1)).delta b) ((langStar (f e1)).delta b) := by
      intro b k
      exact (hstar (k + 1)).delta_bisim b
    apply Bisimilar.trans (hstar_delta a)
    -- (langStar (f e1)).delta a = langComp ((f e1).delta a) (langStar (f e1))
    have hdelta_eq := hf.langStar_spec.delta_eq (f e1) a
    -- Rewrite using equality
    intro k
    rw [hdelta_eq]
    -- Now relate to f(comp (delta e1 a) (star e1))
    apply BisimilarN.symm
    apply BisimilarN.trans ((hf.comp_spec (Exp.delta e1 a) (.star e1)) k)
    -- langComp (f (delta e1 a)) (f (star e1)) ≈N langComp ((f e1).delta a) (langStar (f e1))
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

/-! ## Main Theorem: Operational and Denotational are Bisimilar -/

/-- The main theorem: any two coalgebra homomorphisms are bisimilar -/
theorem semantics_bisimilar [DecidableEq A]
    {f g : Exp A → Lang A}
    (hf : IsCoalgebraHom f) (hg : IsCoalgebraHom g)
    (e : Exp A) : Bisimilar (f e) (g e) :=
  uniqueCoalgebraHom hf hg e

/-- Operational and Denotational are bisimilar -/
theorem OperationalAndDenotationalAreBisimilar [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {op den : Exp A → Lang A}
    (hop : HasOperationalStructure op)
    (hden : HasDenotationalStructure langZero langOne langComp langStar den)
    (e : Exp A) : Bisimilar (op e) (den e) :=
  semantics_bisimilar
    (OperationalIsCoalgebraHomomorphism hop)
    (DenotationalIsCoalgebraHomomorphism hden)
    e

/-! ## Summary

We have proven the key results from the Dafny development:

1. `uniqueCoalgebraHom` - Any two coalgebra homomorphisms f, g : Exp → Lang
   are bisimilar (equal up to coinductive equality).

2. `OperationalIsCoalgebraHomomorphism` - Any function with operational
   structure (using Exp.eps and Exp.delta directly) is a coalgebra homomorphism.

3. `DenotationalIsCoalgebraHomomorphism` - Any function with denotational
   structure (mapping Exp constructors to Lang constructors via langComp/langStar)
   is a coalgebra homomorphism.

4. `OperationalAndDenotationalAreBisimilar` - The main theorem: operational
   and denotational semantics are bisimilar.

The key insight is that we don't need to define the actual Denotational and
Operational functions (which would require `partial` in Lean). Instead, we
characterize what properties they must satisfy and prove that ANY functions
satisfying these properties are bisimilar.
-/

end HITrees.Regex
