/-
  Formal Languages as Coinductive Types via CoInd

  This file provides an alternative definition of formal languages using the
  general coinductive construction from `Coinductive/CoInd.lean`.

  ## Background: Coinductive Types via Approximations

  The `CoInd` construction represents coinductive types as the limit of finite
  approximations. For a functor F, a value of type `CoInd F` consists of:
  - `approx n : F^n(⊤)` — the n-th approximation (F applied n times to Unit)
  - `is_coherent` — a proof that approximations are consistent

  This is equivalent to the standard categorical definition of final coalgebras.

  ## Languages as a Final Coalgebra

  A formal language over alphabet A can be viewed as a coalgebra for the functor:

      F(X) = Bool × (A → X)

  where:
  - The Bool component (`eps`) indicates if the language accepts the empty string
  - The function component (`delta`) gives the Brzozowski derivative for each character

  The type `Lang A = CoInd (LangF A)` is the *final* F-coalgebra, meaning:
  1. It carries a canonical F-coalgebra structure (via `unfold`)
  2. Any other F-coalgebra has a unique homomorphism into it (via `cofix`)

  ## Bisimilarity = Equality

  The key theorem `eq_of_bisimilar` shows that two languages are equal iff they
  are bisimilar (agree on `eps` and have bisimilar derivatives). This is the
  coinduction principle: to prove equality, establish a bisimulation relation.

  In `CoInd`, this follows from the fact that bisimilar values have equal
  approximations at all levels, and `CoInd.ext` gives equality from equal
  approximations.

  ## Comparison with Languages.lean

  The `Regex.Lang` type in `Languages.lean` uses Lean's native inductive types
  with a recursive continuation. Both representations are isomorphic — they
  are both final coalgebras of the same functor. The explicit `CoInd` version
  makes the approximation structure visible, while the inductive version is
  more convenient for direct computation.

  Note: We work at Type (universe 0) to avoid universe level complications
  with the polynomial functor representation.
-/

import Coinductive.CoInd

namespace Regex.Languages

open Coinductive

/-! ## The Language Functor

A formal language is determined by two observations:
- `eps : Bool` — does it accept the empty string?
- `delta : A → Lang` — what is its derivative for each character?

This observation structure defines the functor F(X) = Bool × (A → X).
The type of languages is the final coalgebra (greatest fixpoint) of F.
-/

variable (A : Type)

/-- The language functor: F(X) = Bool × (A → X) -/
def LangF (X : Type) : Type := Bool × (A → X)

/-- The polynomial functor underlying LangF -/
def LangPF : PFunctor where
  In := Bool
  Out := fun _ => A

/-- LangF is a QPF (Quotient of Polynomial Functor) -/
instance instQPF : QPF (LangF A) where
  PF := LangPF A
  unpack := fun (b, f) => .obj b f
  pack := fun | .obj b f => (b, f) | .obj_dummy e => e.elim
  unpack_pack := fun _ => rfl
  pack_unpack := fun | .obj _ _ => rfl | .obj_dummy e => e.elim

/-! ## Languages as CoInd -/

/-- A formal language over alphabet A, defined as the final coalgebra of LangF -/
def Lang : Type := CoInd (LangF A)

namespace Lang

variable {A : Type}

/-- Does the language contain the empty string? -/
def eps (L : Lang A) : Bool :=
  (CoInd.unfold (LangF A) L).1

/-- The derivative of the language with respect to character a -/
def delta (L : Lang A) (a : A) : Lang A :=
  (CoInd.unfold (LangF A) L).2 a

/-- Constructor for languages -/
def mk (e : Bool) (d : A → Lang A) : Lang A :=
  CoInd.fold (LangF A) (e, d)

/-- Destructor returns a pair -/
def destruct (L : Lang A) : Bool × (A → Lang A) :=
  CoInd.unfold (LangF A) L

theorem destruct_mk (e : Bool) (d : A → Lang A) : destruct (mk e d) = (e, d) := by
  simp [destruct, mk]

theorem mk_destruct (L : Lang A) : mk (destruct L).1 (destruct L).2 = L := by
  simp only [destruct, mk]
  exact unfold_fold (LangF A) L

@[simp]
theorem eps_mk (e : Bool) (d : A → Lang A) : (mk e d).eps = e := by
  simp [eps, mk]

@[simp]
theorem delta_mk (e : Bool) (d : A → Lang A) (a : A) : (mk e d).delta a = d a := by
  simp [delta, mk]

/-- Eta rule: a language equals its reconstruction -/
@[simp]
theorem eta (L : Lang A) : mk L.eps L.delta = L := by
  simp only [eps, mk]
  exact unfold_fold (LangF A) L

/-! ## Basic Language Constructions via cofix -/

/-- State type for zero language -/
inductive ZeroState where | z

/-- The empty language (accepts nothing) -/
def zero : Lang A :=
  cofix (LangF A) (fun _ : ZeroState => (false, fun _ => ZeroState.z)) ZeroState.z

theorem zero_eps : (zero (A := A)).eps = false := by
  simp [zero, eps]
  rw [cofix_eq]
  simp [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]

theorem zero_delta (a : A) : (zero (A := A)).delta a = zero := by
  apply CoInd.ext
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zero, delta]
    rw [cofix_eq]
    simp only [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]
    rfl

/-- State type for one language: either in the "one" state or "zero" state -/
inductive OneState where | one | zero

/-- The language containing only the empty string -/
def one : Lang A :=
  cofix (LangF A) (fun s : OneState =>
    match s with
    | .one => (true, fun _ => OneState.zero)
    | .zero => (false, fun _ => OneState.zero)
  ) OneState.one

theorem one_eps : (one (A := A)).eps = true := by
  simp [one, eps]
  rw [cofix_eq]
  simp [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]

/-- State type for singleton language -/
inductive SingletonState where | init | one | zero

/-- Singleton language: accepts only the single character c -/
def singleton [DecidableEq A] (c : A) : Lang A :=
  cofix (LangF A) (fun s : SingletonState =>
    match s with
    | .init => (false, fun a => if c = a then SingletonState.one else SingletonState.zero)
    | .one => (true, fun _ => SingletonState.zero)
    | .zero => (false, fun _ => SingletonState.zero)
  ) SingletonState.init

theorem singleton_eps [DecidableEq A] (c : A) : (singleton c).eps = false := by
  simp [singleton, eps]
  rw [cofix_eq]
  simp [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]

/-- Union of two languages -/
def plus (L1 L2 : Lang A) : Lang A :=
  cofix (LangF A) (fun (p : Lang A × Lang A) =>
    (p.1.eps || p.2.eps, fun a => (p.1.delta a, p.2.delta a))
  ) (L1, L2)

theorem plus_eps (L1 L2 : Lang A) : (plus L1 L2).eps = (L1.eps || L2.eps) := by
  simp [plus, eps]
  rw [cofix_eq]
  simp [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]

theorem plus_delta (L1 L2 : Lang A) (a : A) :
    (plus L1 L2).delta a = plus (L1.delta a) (L2.delta a) := by
  simp [plus, delta]
  rw [cofix_eq]
  simp [CoInd.fold, CoInd.unfold, LangF, LangPF, instQPF, QPF.map]

/-! ## Word Acceptance -/

/-- Word acceptance for languages: does L accept the word w? -/
def acceptsWord (L : Lang A) (w : List A) : Bool :=
  match w with
  | [] => L.eps
  | a :: rest => (L.delta a).acceptsWord rest

/-! ## Equality and Bisimilarity

In CoInd, two values are equal iff they agree at all approximation levels.
We show this is equivalent to coinductive bisimilarity.
-/

/-- Bisimilarity up to depth k -/
def BisimilarN (k : Nat) (L1 L2 : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L1.eps = L2.eps ∧ ∀ a, BisimilarN n (L1.delta a) (L2.delta a)

/-- Full bisimilarity: bisimilar at all depths -/
def Bisimilar (L1 L2 : Lang A) : Prop :=
  ∀ k, BisimilarN k L1 L2

theorem BisimilarN.eps_eq {k : Nat} {L1 L2 : Lang A} (h : BisimilarN (k + 1) L1 L2) :
    L1.eps = L2.eps := h.1

theorem BisimilarN.delta {k : Nat} {L1 L2 : Lang A} (h : BisimilarN (k + 1) L1 L2) (a : A) :
    BisimilarN k (L1.delta a) (L2.delta a) := h.2 a

/-- Alias for delta, named to match Languages.lean -/
theorem BisimilarN.delta_bisim {k : Nat} {L1 L2 : Lang A} (h : BisimilarN (k + 1) L1 L2) (a : A) :
    BisimilarN k (L1.delta a) (L2.delta a) := h.2 a

/-- BisimilarN is reflexive -/
theorem BisimilarN.refl (k : Nat) (L : Lang A) : BisimilarN k L L := by
  induction k generalizing L with
  | zero => trivial
  | succ n ih => exact ⟨rfl, fun a => ih (L.delta a)⟩

/-- BisimilarN is symmetric -/
theorem BisimilarN.symm {k : Nat} {L1 L2 : Lang A} (h : BisimilarN k L1 L2) :
    BisimilarN k L2 L1 := by
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact h.1.symm
    · intro a
      exact ih (h.2 a)

/-- BisimilarN is transitive -/
theorem BisimilarN.trans {k : Nat} {L1 L2 L3 : Lang A}
    (h12 : BisimilarN k L1 L2) (h23 : BisimilarN k L2 L3) : BisimilarN k L1 L3 := by
  induction k generalizing L1 L2 L3 with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact h12.1.trans h23.1
    · intro a
      exact ih (h12.2 a) (h23.2 a)

/-- Convert Bisimilar to BisimilarN -/
theorem Bisimilar.toN {L1 L2 : Lang A} (h : Bisimilar L1 L2) (k : Nat) : BisimilarN k L1 L2 :=
  h k

/-- Bisimilarity is reflexive -/
theorem Bisimilar.refl (L : Lang A) : Bisimilar L L := by
  intro k
  induction k generalizing L with
  | zero => trivial
  | succ n ih => exact ⟨rfl, fun a => ih (L.delta a)⟩

/-- Bisimilarity is symmetric -/
theorem Bisimilar.symm {L1 L2 : Lang A} (h : Bisimilar L1 L2) : Bisimilar L2 L1 := by
  intro k
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact (h (n+1)).1.symm
    · intro a
      apply ih
      intro m
      exact (h (m+1)).2 a

/-- Bisimilarity is transitive -/
theorem Bisimilar.trans {L1 L2 L3 : Lang A}
    (h12 : Bisimilar L1 L2) (h23 : Bisimilar L2 L3) : Bisimilar L1 L3 := by
  intro k
  induction k generalizing L1 L2 L3 with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact (h12 (n+1)).1.trans (h23 (n+1)).1
    · intro a
      apply ih
      · intro m; exact (h12 (m+1)).2 a
      · intro m; exact (h23 (m+1)).2 a

/-! ## Congruence Lemmas -/

/-- plus preserves bisimilarity -/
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

/-! ## Indexed Zero and One Language Specifications -/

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

/-! ## Helper lemmas for language specifications -/

theorem IsZeroLang.eps_false {L : Lang A} (h : IsZeroLang L) : L.eps = false :=
  (h 1).1

theorem IsZeroLang.delta {L : Lang A} (h : IsZeroLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a

theorem IsOneLang.eps_true {L : Lang A} (h : IsOneLang L) : L.eps = true :=
  (h 1).1

theorem IsOneLang.delta {L : Lang A} (h : IsOneLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a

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

/-! ## Comp Congruence -/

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

/-! ## Star Congruence -/

/-- Star preserves bisimilarity -/
theorem Bisimilar.star_congr {langZero langOne : Lang A}
    {comp : Lang A → Lang A → Lang A} {star : Lang A → Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne)
    (hComp : IsCompFn langZero langOne comp) (hStar : IsStarFn comp star)
    {L1 L2 : Lang A} (h : Bisimilar L1 L2) :
    Bisimilar (star L1) (star L2) := by
  -- We prove BisimilarN k (star L1) (star L2) for all k by strong induction
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · simp only [hStar.eps_eq]
      · intro a
        simp only [hStar.delta_eq]
        -- Goal: BisimilarN n (comp (L1.delta a) (star L1)) (comp (L2.delta a) (star L2))
        cases n with
        | zero => trivial
        | succ m =>
          apply compCongruenceHelper hZero hOne hComp
          · -- ∀ p ≤ m+1, BisimilarN p (L1.delta a) (L2.delta a)
            intro p _hp
            exact (h (p + 1)).delta_bisim a
          · -- ∀ p ≤ m+1, BisimilarN p (star L1) (star L2)
            intro p hp
            -- Need: p < m + 2 (i.e., p < succ (succ m))
            -- Have: p ≤ m + 1
            exact ih p (Nat.lt_succ_of_le hp)

/-! ## Key Theorem: Bisimilar languages are equal in CoInd

This is the coinduction principle: to show two languages are equal,
it suffices to show they are bisimilar.
-/

/-- Helper: relate BisimilarN to coherent on approximations -/
theorem bisimilarN_approx {k : Nat} {L1 L2 : Lang A} (h : BisimilarN k L1 L2) :
    L1.approx k = L2.approx k := by
  induction k generalizing L1 L2 with
  | zero => rfl
  | succ n ih =>
    have heps := h.eps_eq
    have hdelta := h.2
    simp only [eps, delta] at heps hdelta
    -- Use L = fold (unfold L) to rewrite approx
    have eq1 : L1.approx (n + 1) = (CoInd.fold (LangF A) (CoInd.unfold (LangF A) L1)).approx (n + 1) := by
      rw [unfold_fold]
    have eq2 : L2.approx (n + 1) = (CoInd.fold (LangF A) (CoInd.unfold (LangF A) L2)).approx (n + 1) := by
      rw [unfold_fold]
    rw [eq1, eq2]
    simp only [CoInd.fold_approx]
    simp only [QPF.map, instQPF, LangPF]
    -- Goal is about pairs: (e1, fun a => (d1 a).approx n) = (e2, fun a => (d2 a).approx n)
    apply Prod.ext
    · exact heps
    · exact funext fun a => ih (hdelta a)

/-- Main theorem: bisimilar languages are equal -/
theorem eq_of_bisimilar {L1 L2 : Lang A} (h : Bisimilar L1 L2) : L1 = L2 := by
  apply CoInd.ext
  intro n
  exact bisimilarN_approx (h n)

/-- Corollary: equality and bisimilarity coincide -/
theorem bisimilar_iff_eq {L1 L2 : Lang A} : Bisimilar L1 L2 ↔ L1 = L2 :=
  ⟨eq_of_bisimilar, fun h => h ▸ Bisimilar.refl L1⟩

/-! ## Connection to Original Languages.lean

The Lang type defined here via CoInd is isomorphic to the Lang type
in Languages.lean. Both are the final coalgebra of F(X) = Bool × (A → X).
-/

end Lang

end Regex.Languages
