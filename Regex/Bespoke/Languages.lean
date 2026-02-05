/-
  Formal Languages as a Coinductive-style Type

  This file corresponds to Languages.dfy from the paper
  "Well-Behaved (Co)algebraic Semantics of Regular Expressions in Dafny"

  ## Encoding Strategy

  We encode the coinductive type using Lean's inductive types with a recursive
  continuation in the constructor. This works because the recursive occurrence
  appears in a strictly positive position (as the codomain of a function).

  The type `Lang A` is defined as:
  ```
  inductive Lang (A : Type u) where
    | mk (eps : Bool) (delta : A → Lang A)
  ```

  This is the final coalgebra of the functor F(X) = Bool × (A → X), where:
  - `eps : Bool` indicates whether the language accepts the empty string
  - `delta : A → Lang A` gives the Brzozowski derivative for each character

  ## Bisimilarity as Coinductive Equality

  Since `Lang` is coinductive, we cannot prove equality by induction on the
  structure. Instead, we use *bisimilarity*: two languages are equal if they
  agree on `eps` and their derivatives are (coinductively) equal.

  We formalize this via indexed bisimilarity:
  - `BisimilarN k L1 L2` — L1 and L2 agree up to depth k
  - `Bisimilar L1 L2` — L1 and L2 agree at all depths (∀ k, BisimilarN k L1 L2)

  This indexed approach avoids the need for Lean's `coinductive` keyword while
  still capturing the coinductive equality principle.

  ## Alternative Encoding

  See `Regex/LangCoInd.lean` for an alternative encoding using the explicit
  `CoInd` construction from `Coinductive/CoInd.lean`. That version represents
  languages as limits of finite approximations, making the coinductive structure
  more explicit. Both encodings are isomorphic as final coalgebras of F.
-/

namespace Regex

/--
  Formal languages represented coinductively.

  A language is determined by:
  - `eps`: whether it contains the empty string
  - `delta`: for each character, the derivative language

  This corresponds to the Dafny codatatype:
  `codatatype Lang<!A> = Alpha(eps: bool, delta: A -> Lang<A>)`
-/
inductive Lang (A : Type u) : Type u where
  | mk (eps : Bool) (delta : A → Lang A)

namespace Lang

/-- Does the language contain the empty string? -/
def eps : Lang A → Bool
  | mk e _ => e

/-- The derivative of the language with respect to character `a` -/
def delta (L : Lang A) (a : A) : Lang A :=
  match L with
  | mk _ d => d a

/-- Constructor that matches Dafny's Alpha -/
abbrev Alpha (e : Bool) (d : A → Lang A) : Lang A := mk e d

@[simp]
theorem eps_mk (e : Bool) (d : A → Lang A) : (mk e d).eps = e := rfl

@[simp]
theorem delta_mk (e : Bool) (d : A → Lang A) (a : A) : (mk e d).delta a = d a := rfl

/-! ## Basic Language Constructions -/

/-- The empty language: eps=false, all derivatives are also zero -/
def zero : Lang A → Lang A
  | .mk _ d => .mk false (fun a => zero (d a))

/-- The language containing only the empty string: eps=true, all derivatives are zero -/
def one : Lang A → Lang A
  | .mk _ d => .mk true (fun a => zero (d a))

/-- The language containing only a single character -/
def singleton [DecidableEq A] (c : A) : Lang A → Lang A
  | .mk _ d => .mk false (fun a => if c = a then one (d a) else zero (d a))

/-- Union of two languages (Plus in Dafny) -/
def plus : Lang A → Lang A → Lang A
  | .mk e1 d1, .mk e2 d2 => .mk (e1 || e2) (fun a => plus (d1 a) (d2 a))

@[simp]
theorem plus_eps (L1 L2 : Lang A) : (plus L1 L2).eps = (L1.eps || L2.eps) := by
  match L1, L2 with
  | .mk e1 d1, .mk e2 d2 => rfl

@[simp]
theorem plus_delta (L1 L2 : Lang A) (a : A) : (plus L1 L2).delta a = plus (L1.delta a) (L2.delta a) := by
  match L1, L2 with
  | .mk e1 d1, .mk e2 d2 => rfl

/-! ## Bisimilarity -/

/-- Bisimilarity up to depth k (prefix predicate) -/
def BisimilarN (k : Nat) (L1 L2 : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L1.eps = L2.eps ∧ ∀ a, BisimilarN n (L1.delta a) (L2.delta a)

/-- Full bisimilarity: bisimilar at all depths -/
def Bisimilar (L1 L2 : Lang A) : Prop :=
  ∀ k, BisimilarN k L1 L2

/-! ## Properties of Bisimilarity -/

@[simp]
theorem BisimilarN_zero : BisimilarN 0 L1 L2 = True := rfl

@[simp]
theorem BisimilarN_succ {L1 L2 : Lang A} {n : Nat} :
    BisimilarN (n + 1) L1 L2 ↔ (L1.eps = L2.eps ∧ ∀ a, BisimilarN n (L1.delta a) (L2.delta a)) :=
  Iff.rfl

theorem BisimilarN.eps_eq {n : Nat} (h : BisimilarN (n + 1) L1 L2) : L1.eps = L2.eps :=
  h.1

theorem BisimilarN.delta_bisim {A : Type u} {L1 L2 : Lang A} {n : Nat}
    (h : BisimilarN (n + 1) L1 L2) (a : A) :
    BisimilarN n (L1.delta a) (L2.delta a) :=
  h.2 a

/-- Bisimilarity implies bisimilarity at any depth -/
theorem Bisimilar.toN (h : Bisimilar L1 L2) (k : Nat) : BisimilarN k L1 L2 := h k

/-- Bisimilarity is reflexive -/
theorem BisimilarN.refl (L : Lang A) : ∀ k, BisimilarN k L L := by
  intro k
  induction k generalizing L with
  | zero => trivial
  | succ n ih => exact ⟨rfl, fun a => ih (L.delta a)⟩

theorem Bisimilar.refl (L : Lang A) : Bisimilar L L := BisimilarN.refl L

/-- Bisimilarity is symmetric -/
theorem BisimilarN.symm : ∀ {k}, BisimilarN k L1 L2 → BisimilarN k L2 L1 := by
  intro k
  induction k generalizing L1 L2 with
  | zero => intro _; trivial
  | succ n ih => intro h; exact ⟨h.1.symm, fun a => ih (h.2 a)⟩

theorem Bisimilar.symm (h : Bisimilar L1 L2) : Bisimilar L2 L1 :=
  fun k => BisimilarN.symm (h k)

/-- Bisimilarity is transitive -/
theorem BisimilarN.trans : ∀ {k}, BisimilarN k L1 L2 → BisimilarN k L2 L3 → BisimilarN k L1 L3 := by
  intro k
  induction k generalizing L1 L2 L3 with
  | zero => intro _ _; trivial
  | succ n ih => intro h12 h23; exact ⟨h12.1.trans h23.1, fun a => ih (h12.2 a) (h23.2 a)⟩

theorem Bisimilar.trans (h12 : Bisimilar L1 L2) (h23 : Bisimilar L2 L3) : Bisimilar L1 L3 :=
  fun k => BisimilarN.trans (h12 k) (h23 k)

/-! ## Congruence Lemmas -/

/-- zero preserves bisimilarity -/
theorem BisimilarN.zero_congr {L1 L2 : Lang A} {k : Nat} :
    BisimilarN k L1 L2 → BisimilarN k (zero L1) (zero L2) := by
  induction k generalizing L1 L2 with
  | zero => intro _; trivial
  | succ n ih =>
    intro h
    match L1, L2 with
    | .mk _ d1, .mk _ d2 =>
      simp only [zero, BisimilarN_succ] at h ⊢
      exact ⟨rfl, fun a => ih (h.2 a)⟩

theorem Bisimilar.zero_congr (h : Bisimilar L1 L2) : Bisimilar (zero L1) (zero L2) :=
  fun k => BisimilarN.zero_congr (h k)

/-- one preserves bisimilarity -/
theorem BisimilarN.one_congr {L1 L2 : Lang A} {k : Nat} :
    BisimilarN k L1 L2 → BisimilarN k (one L1) (one L2) := by
  induction k generalizing L1 L2 with
  | zero => intro _; trivial
  | succ n ih =>
    intro h
    match L1, L2 with
    | .mk _ d1, .mk _ d2 =>
      simp only [one, BisimilarN_succ] at h ⊢
      exact ⟨rfl, fun a => BisimilarN.zero_congr (h.2 a)⟩

theorem Bisimilar.one_congr (h : Bisimilar L1 L2) : Bisimilar (one L1) (one L2) :=
  fun k => BisimilarN.one_congr (h k)

/-- plus preserves bisimilarity -/
theorem BisimilarN.plus_congr {L1a L1b L2a L2b : Lang A} {k : Nat} :
    BisimilarN k L1a L1b → BisimilarN k L2a L2b →
    BisimilarN k (plus L1a L2a) (plus L1b L2b) := by
  induction k generalizing L1a L1b L2a L2b with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro h1 h2
    match L1a, L1b, L2a, L2b with
    | .mk e1a d1a, .mk e1b d1b, .mk e2a d2a, .mk e2b d2b =>
      simp only [plus, BisimilarN_succ, eps_mk, delta_mk] at h1 h2 ⊢
      exact ⟨by rw [h1.1, h2.1], fun a => ih (h1.2 a) (h2.2 a)⟩

theorem Bisimilar.plus_congr (h1 : Bisimilar L1a L1b) (h2 : Bisimilar L2a L2b) :
    Bisimilar (plus L1a L2a) (plus L1b L2b) :=
  fun k => BisimilarN.plus_congr (h1 k) (h2 k)

/-- If two languages have equal eps and pointwise bisimilar deltas, they are bisimilar -/
theorem BisimilarN.mk_congr {e1 e2 : Bool} {d1 d2 : A → Lang A} {k : Nat}
    (he : e1 = e2) (hd : ∀ a, BisimilarN k (d1 a) (d2 a)) :
    BisimilarN (k + 1) (mk e1 d1) (mk e2 d2) :=
  ⟨he, hd⟩

theorem Bisimilar.mk_congr {e1 e2 : Bool} {d1 d2 : A → Lang A}
    (he : e1 = e2) (hd : ∀ a, Bisimilar (d1 a) (d2 a)) :
    Bisimilar (mk e1 d1) (mk e2 d2) := by
  intro k
  cases k with
  | zero => trivial
  | succ n => exact ⟨he, fun a => hd a n⟩

/-- Helper: bisimilar at all depths up to k+1 implies delta bisimilar up to k -/
theorem BisimilarN.delta_from_all {L1 L2 : Lang A} {k : Nat}
    (h : ∀ n, n ≤ k + 1 → BisimilarN n L1 L2) (a : A) :
    ∀ n, n ≤ k → BisimilarN n (L1.delta a) (L2.delta a) := by
  intro n hn
  have := h (n + 1) (Nat.succ_le_succ hn)
  exact this.delta_bisim a

/-! ## Indexed Zero and One Language Specifications -/

/-- Indexed specification: L is a Zero language up to depth k -/
def IsZeroLangN (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = false ∧ ∀ a, IsZeroLangN n (L.delta a)

/-- Full specification: L is a Zero language -/
def IsZeroLang (L : Lang A) : Prop := ∀ k, IsZeroLangN k L

/-- Indexed specification: L is a One language up to depth k -/
def IsOneLangN (k : Nat) (L : Lang A) : Prop :=
  match k with
  | 0 => True
  | n + 1 => L.eps = true ∧ ∀ a, IsZeroLangN n (L.delta a)

/-- Full specification: L is a One language -/
def IsOneLang (L : Lang A) : Prop := ∀ k, IsOneLangN k L

theorem IsZeroLang.eps_false {L : Lang A} (h : IsZeroLang L) : L.eps = false := (h 1).1
theorem IsZeroLang.delta {L : Lang A} (h : IsZeroLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a
theorem IsOneLang.eps_true {L : Lang A} (h : IsOneLang L) : L.eps = true := (h 1).1
theorem IsOneLang.delta {L : Lang A} (h : IsOneLang L) (a : A) : IsZeroLang (L.delta a) :=
  fun k => (h (k + 1)).2 a

/-- Two Zero languages are bisimilar -/
theorem IsZeroLang.bisim {L1 L2 : Lang A} (h1 : IsZeroLang L1) (h2 : IsZeroLang L2) :
    Bisimilar L1 L2 := by
  intro k
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [h1.eps_false, h2.eps_false]
    · intro a; exact ih (h1.delta a) (h2.delta a)

/-- Two One languages are bisimilar -/
theorem IsOneLang.bisim {L1 L2 : Lang A} (h1 : IsOneLang L1) (h2 : IsOneLang L2) :
    Bisimilar L1 L2 := by
  intro k
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n ih =>
    constructor
    · rw [h1.eps_true, h2.eps_true]
    · intro a; exact IsZeroLang.bisim (h1.delta a) (h2.delta a) n

/-! ## Comp and Star Specifications

We parameterize comp and star by proper Zero and One languages.
-/

/-- Specification: comp is a function satisfying the Comp equations -/
structure IsCompFn (langZero langOne : Lang A) (comp : Lang A → Lang A → Lang A) : Prop where
  eps_eq : ∀ L1 L2, (comp L1 L2).eps = (L1.eps && L2.eps)
  delta_eq : ∀ L1 L2 a, (comp L1 L2).delta a =
    plus (comp (L1.delta a) L2)
         (comp (if L1.eps then langOne else langZero) (L2.delta a))

/-- Specification: star is a function satisfying the Star equations -/
structure IsStarFn (comp : Lang A → Lang A → Lang A) (star : Lang A → Lang A) : Prop where
  eps_eq : ∀ L, (star L).eps = true
  delta_eq : ∀ L a, (star L).delta a = comp (L.delta a) (star L)

/-! ## Comp Congruence

The proof uses well-founded recursion on k.
-/

/-- Helper for comp congruence with explicit recursion -/
theorem compCongruenceHelper
    {langZero langOne : Lang A}
    (_hZero : IsZeroLang langZero) (_hOne : IsOneLang langOne)
    {comp : Lang A → Lang A → Lang A} (hcomp : IsCompFn langZero langOne comp)
    {L1a L1b L2a L2b : Lang A} (k : Nat)
    (h1 : ∀ n, n ≤ k + 1 → BisimilarN n L1a L1b)
    (h2 : ∀ n, n ≤ k + 1 → BisimilarN n L2a L2b) :
    BisimilarN (k + 1) (comp L1a L2a) (comp L1b L2b) := by
  induction k generalizing L1a L1b L2a L2b with
  | zero =>
    -- BisimilarN 1 only requires eps equality
    constructor
    · simp only [hcomp.eps_eq]
      have h1' := h1 1 (Nat.le_refl 1)
      have h2' := h2 1 (Nat.le_refl 1)
      simp only [BisimilarN_succ, BisimilarN_zero] at h1' h2'
      rw [h1'.1, h2'.1]
    · intro a; trivial
  | succ n ih =>
    constructor
    · -- eps equality
      simp only [hcomp.eps_eq]
      have h1' := h1 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))
      have h2' := h2 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))
      simp only [BisimilarN_succ, BisimilarN_zero] at h1' h2'
      rw [h1'.1, h2'.1]
    · -- delta bisimilarity at depth n+1
      intro a
      simp only [hcomp.delta_eq]
      -- Goal: BisimilarN (n+1) (plus (comp (L1a.delta a) L2a) (comp (if...) (L2a.delta a)))
      --                        (plus (comp (L1b.delta a) L2b) (comp (if...) (L2b.delta a)))
      apply BisimilarN.plus_congr
      · -- comp (L1a.delta a) L2a ≈_{n+1} comp (L1b.delta a) L2b
        apply ih
        · -- ∀ m ≤ n+1, BisimilarN m (L1a.delta a) (L1b.delta a)
          intro m hm
          have h1m := h1 (m + 1) (Nat.add_le_add_right hm 1)
          exact h1m.delta_bisim a
        · -- ∀ m ≤ n+1, BisimilarN m L2a L2b
          intro m hm
          exact h2 m (Nat.le_trans hm (Nat.le_succ (n + 1)))
      · -- comp (if L1a.eps then one else zero) (L2a.delta a) ≈_{n+1}
        -- comp (if L1b.eps then one else zero) (L2b.delta a)
        have heps : L1a.eps = L1b.eps := by
          have h1' := h1 1 (Nat.one_le_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos n)))
          exact h1'.eps_eq
        rw [heps]
        apply ih
        · -- ∀ m ≤ n+1, BisimilarN m (if L1b.eps then one else zero) (if L1b.eps then one else zero)
          intro m _
          cases L1b.eps
          · exact BisimilarN.refl langZero m
          · exact BisimilarN.refl langOne m
        · -- ∀ m ≤ n+1, BisimilarN m (L2a.delta a) (L2b.delta a)
          intro m hm
          have h2m := h2 (m + 1) (Nat.add_le_add_right hm 1)
          exact h2m.delta_bisim a

/-- Comp preserves bisimilarity -/
theorem Bisimilar.comp_congr
    {langZero langOne : Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne)
    {comp : Lang A → Lang A → Lang A} (hcomp : IsCompFn langZero langOne comp)
    (h1 : Bisimilar L1a L1b) (h2 : Bisimilar L2a L2b) :
    Bisimilar (comp L1a L2a) (comp L1b L2b) := by
  intro k
  cases k with
  | zero => trivial
  | succ n =>
    apply compCongruenceHelper hZero hOne hcomp
    · intro m _; exact h1 m
    · intro m _; exact h2 m

/-! ## Star Congruence

The proof uses comp congruence and well-founded recursion.
-/

/-- Star preserves bisimilarity -/
theorem Bisimilar.star_congr
    {langZero langOne : Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne)
    {comp : Lang A → Lang A → Lang A} {star : Lang A → Lang A}
    (hcomp : IsCompFn langZero langOne comp) (hstar : IsStarFn comp star)
    (h : Bisimilar L1 L2) :
    Bisimilar (star L1) (star L2) := by
  -- We prove BisimilarN k (star L1) (star L2) for all k by strong induction
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => trivial
    | succ n =>
      constructor
      · simp only [hstar.eps_eq]
      · intro a
        simp only [hstar.delta_eq]
        -- Goal: BisimilarN n (comp (L1.delta a) (star L1)) (comp (L2.delta a) (star L2))
        cases n with
        | zero => trivial
        | succ m =>
          apply compCongruenceHelper hZero hOne hcomp
          · -- ∀ p ≤ m+1, BisimilarN p (L1.delta a) (L2.delta a)
            intro p hp
            exact (h (p + 1)).delta_bisim a
          · -- ∀ p ≤ m+1, BisimilarN p (star L1) (star L2)
            intro p hp
            -- Need: p < m + 2 (i.e., p < succ (succ m))
            -- Have: p ≤ m + 1
            exact ih p (Nat.lt_succ_of_le hp)

end Lang

end Regex
