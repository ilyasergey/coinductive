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

  ## Comparison with Bespoke/Languages.lean

  The `Regex.Lang` type in `Bespoke/Languages.lean` uses Lean's native inductive
  types with a recursive continuation. Both representations are isomorphic — they
  are both final coalgebras of the same functor.

  ## Benefits of Using CoInd

  The main benefit of the CoInd representation is **stronger equality results**:

  | Aspect              | Bespoke (inductive)              | CoInd (this file)           |
  |---------------------|----------------------------------|-----------------------------|
  | Main result         | Bisimilarity                     | Actual equality             |
  | `eq_of_bisimilar`   | Not provable without axioms      | Theorem (from `CoInd.ext`)  |
  | Coalgebra hom       | Unique up to bisimilarity        | Unique (actual equality)    |
  | Substitutivity      | Requires congruence lemmas       | Automatic (equality)        |

  The key theorem `eq_of_bisimilar` shows that bisimilar languages are **equal**,
  not just observationally equivalent. This enables:
  - Direct substitution of semantics in any context
  - Simpler equational reasoning
  - Stronger uniqueness results for coalgebra homomorphisms

  ## Tradeoffs

  - **Definition complexity**: CoInd requires the approximation tower machinery
  - **Computation**: The bespoke version may be more directly computable
  - **Proof complexity**: Roughly similar for both approaches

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
  | succ n ih => exact ⟨h.1.symm, fun a => ih (h.2 a)⟩

/-- BisimilarN is transitive -/
theorem BisimilarN.trans {k : Nat} {L1 L2 L3 : Lang A}
    (h12 : BisimilarN k L1 L2) (h23 : BisimilarN k L2 L3) : BisimilarN k L1 L3 := by
  induction k generalizing L1 L2 L3 with
  | zero => trivial
  | succ n ih => exact ⟨h12.1.trans h23.1, fun a => ih (h12.2 a) (h23.2 a)⟩

/-- Convert Bisimilar to BisimilarN -/
theorem Bisimilar.toN {L1 L2 : Lang A} (h : Bisimilar L1 L2) (k : Nat) : BisimilarN k L1 L2 :=
  h k

/-- Bisimilarity is reflexive -/
theorem Bisimilar.refl (L : Lang A) : Bisimilar L L :=
  fun k => BisimilarN.refl k L

/-- Bisimilarity is symmetric -/
theorem Bisimilar.symm {L1 L2 : Lang A} (h : Bisimilar L1 L2) : Bisimilar L2 L1 :=
  fun k => BisimilarN.symm (h k)

/-- Bisimilarity is transitive -/
theorem Bisimilar.trans {L1 L2 L3 : Lang A}
    (h12 : Bisimilar L1 L2) (h23 : Bisimilar L2 L3) : Bisimilar L1 L3 :=
  fun k => BisimilarN.trans (h12 k) (h23 k)

/-! ## Congruence Lemmas -/

/-- plus preserves bisimilarity -/
theorem BisimilarN.plus_congr {L1 L1' L2 L2' : Lang A} {k : Nat}
    (h1 : BisimilarN k L1 L1') (h2 : BisimilarN k L2 L2') :
    BisimilarN k (plus L1 L2) (plus L1' L2') := by
  induction k generalizing L1 L1' L2 L2' with
  | zero => trivial
  | succ n ih =>
    simp only [BisimilarN, plus_eps, plus_delta, h1.1, h2.1, true_and]
    exact fun a => ih (h1.2 a) (h2.2 a)

theorem Bisimilar.plus_congr {L1 L1' L2 L2' : Lang A}
    (h1 : Bisimilar L1 L1') (h2 : Bisimilar L2 L2') :
    Bisimilar (plus L1 L2) (plus L1' L2') :=
  fun k => BisimilarN.plus_congr (h1 k) (h2 k)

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
  | succ n ih => exact ⟨by rw [h1.eps_false, h2.eps_false], fun a => ih (h1.delta a) (h2.delta a)⟩

theorem IsZeroLang.bisim {L1 L2 : Lang A} (h1 : IsZeroLang L1) (h2 : IsZeroLang L2) :
    Bisimilar L1 L2 := fun k => h1.bisimN h2 k

theorem IsOneLang.bisimN {L1 L2 : Lang A} (h1 : IsOneLang L1) (h2 : IsOneLang L2) (k : Nat) :
    BisimilarN k L1 L2 := by
  induction k generalizing L1 L2 with
  | zero => trivial
  | succ n _ => exact ⟨by rw [h1.eps_true, h2.eps_true], fun a => (h1.delta a).bisimN (h2.delta a) n⟩

theorem IsOneLang.bisim {L1 L2 : Lang A} (h1 : IsOneLang L1) (h2 : IsOneLang L2) :
    Bisimilar L1 L2 := fun k => h1.bisimN h2 k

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
    exact ⟨by simp only [hComp.eps_eq, (h1 1 (Nat.le_refl 1)).1, (h2 1 (Nat.le_refl 1)).1], fun _ => trivial⟩
  | succ n ih =>
    have hle : 1 ≤ n + 2 := by omega
    have heps : L1.eps = L1'.eps := (h1 1 hle).1
    refine ⟨by simp only [hComp.eps_eq, heps, (h2 1 hle).1], fun a => ?_⟩
    simp only [hComp.delta_eq]
    apply BisimilarN.plus_congr
    · exact ih (fun m hm => (h1 (m+1) (Nat.add_le_add_right hm 1)).delta_bisim a)
               (fun m hm => h2 m (Nat.le_trans hm (Nat.le_succ (n+1))))
    · cases hL1eps : L1.eps with
      | false => simp only [heps ▸ hL1eps]; exact ih (fun m _ => BisimilarN.refl m langZero)
                   (fun m hm => (h2 (m+1) (Nat.add_le_add_right hm 1)).delta_bisim a)
      | true => simp only [heps ▸ hL1eps]; exact ih (fun m _ => BisimilarN.refl m langOne)
                  (fun m hm => (h2 (m+1) (Nat.add_le_add_right hm 1)).delta_bisim a)

theorem Bisimilar.comp_congr {langZero langOne : Lang A}
    {comp : Lang A → Lang A → Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne) (hComp : IsCompFn langZero langOne comp)
    {L1 L1' L2 L2' : Lang A}
    (h1 : Bisimilar L1 L1') (h2 : Bisimilar L2 L2') :
    Bisimilar (comp L1 L2) (comp L1' L2') := by
  intro k; cases k with
  | zero => trivial
  | succ n => exact compCongruenceHelper hZero hOne hComp n (fun m _ => h1 m) (fun m _ => h2 m)

/-! ## Star Congruence -/

/-- Star preserves bisimilarity -/
theorem Bisimilar.star_congr {langZero langOne : Lang A}
    {comp : Lang A → Lang A → Lang A} {star : Lang A → Lang A}
    (hZero : IsZeroLang langZero) (hOne : IsOneLang langOne)
    (hComp : IsCompFn langZero langOne comp) (hStar : IsStarFn comp star)
    {L1 L2 : Lang A} (h : Bisimilar L1 L2) :
    Bisimilar (star L1) (star L2) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih => cases k with
    | zero => trivial
    | succ n =>
      refine ⟨by simp only [hStar.eps_eq], fun a => ?_⟩
      simp only [hStar.delta_eq]; cases n with
      | zero => trivial
      | succ m => exact compCongruenceHelper hZero hOne hComp m
                    (fun p _ => (h (p+1)).delta_bisim a) (fun p hp => ih p (Nat.lt_succ_of_le hp))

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
    have eq1 : L1.approx (n+1) = (CoInd.fold (LangF A) (CoInd.unfold (LangF A) L1)).approx (n+1) := by
      rw [unfold_fold]
    have eq2 : L2.approx (n+1) = (CoInd.fold (LangF A) (CoInd.unfold (LangF A) L2)).approx (n+1) := by
      rw [unfold_fold]
    rw [eq1, eq2]; simp only [CoInd.fold_approx, QPF.map, instQPF, LangPF]
    exact Prod.ext h.eps_eq (funext fun a => ih (h.2 a))

/-- Main theorem: bisimilar languages are equal -/
theorem eq_of_bisimilar {L1 L2 : Lang A} (h : Bisimilar L1 L2) : L1 = L2 := by
  apply CoInd.ext; intro n; exact bisimilarN_approx (h n)

/-- Corollary: equality and bisimilarity coincide -/
theorem bisimilar_iff_eq {L1 L2 : Lang A} : Bisimilar L1 L2 ↔ L1 = L2 :=
  ⟨eq_of_bisimilar, fun h => h ▸ Bisimilar.refl L1⟩

/-! ## Connection to Original Languages.lean

The Lang type defined here via CoInd is isomorphic to the Lang type
in Languages.lean. Both are the final coalgebra of F(X) = Bool × (A → X).
-/

end Lang

end Regex.Languages
