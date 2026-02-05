/-
  Regex Matching via Brzozowski Derivatives (CoInd Version)

  This provides an executable matcher for regular expressions.
  The algorithm is simple and elegant:
  1. For each character in the input, compute the derivative
  2. At the end, check if the resulting expression accepts ε

  This is total (no `partial` needed) because we iterate over a finite input.

  We also prove that the matcher is correct with respect to the operational
  semantics: any function f : Exp A → Lang A with operational structure
  satisfies `e.match w = (f e).acceptsWord w`.

  This version uses the CoInd-based language representation, which gives us
  stronger equality results (bisimilarity implies equality).
-/

import Regex.Expressions
import Regex.Languages
import Regex.Semantics

namespace Regex

open Exp
open Regex.Languages
open Regex.Languages.Lang
open Regex.Semantics

/-- Match a string against a regular expression using Brzozowski derivatives -/
def Exp.match [DecidableEq A] (e : Exp A) (input : List A) : Bool :=
  match input with
  | [] => e.eps
  | a :: rest => (e.delta a).match rest

/-- Alternative: fold version -/
def Exp.matches [DecidableEq A] (e : Exp A) (input : List A) : Bool :=
  (input.foldl (fun e a => e.delta a) e).eps

theorem match_eq_matches [DecidableEq A] (e : Exp A) (input : List A) :
    e.match input = e.matches input := by
  induction input generalizing e with
  | nil => rfl
  | cons a rest ih =>
    simp only [Exp.match, Exp.matches, List.foldl]
    exact ih (e.delta a)

/-! ## Examples -/

-- Example alphabet
inductive ABC where | a | b | c
  deriving DecidableEq, Repr

open ABC in
def example1 : Exp ABC := .plus (.char a) (.char b)  -- a | b

open ABC in
def example2 : Exp ABC := .comp (.char a) (.char b)  -- ab

open ABC in
def example3 : Exp ABC := .star (.char a)  -- a*

open ABC in
def example4 : Exp ABC := .comp (.star (.char a)) (.char b)  -- a*b

-- Tests
#eval example1.match [.a]        -- true: "a" matches (a|b)
#eval example1.match [.b]        -- true: "b" matches (a|b)
#eval example1.match [.c]        -- false: "c" doesn't match (a|b)
#eval example1.match []          -- false: "" doesn't match (a|b)

#eval example2.match [.a, .b]    -- true: "ab" matches ab
#eval example2.match [.a]        -- false: "a" doesn't match ab
#eval example2.match [.b]        -- false: "b" doesn't match ab

#eval example3.match []          -- true: "" matches a*
#eval example3.match [.a]        -- true: "a" matches a*
#eval example3.match [.a, .a, .a] -- true: "aaa" matches a*
#eval example3.match [.b]        -- false: "b" doesn't match a*

#eval example4.match [.b]        -- true: "b" matches a*b
#eval example4.match [.a, .b]    -- true: "ab" matches a*b
#eval example4.match [.a, .a, .b] -- true: "aab" matches a*b
#eval example4.match [.a, .a]    -- false: "aa" doesn't match a*b

/-! ## String-based matching for Char alphabet -/

def Exp.matchString (e : Exp Char) (s : String) : Bool :=
  e.match s.toList

-- String examples
def digitRegex : Exp Char :=
  .plus (.char '0') (.plus (.char '1') (.plus (.char '2') (.plus (.char '3')
    (.plus (.char '4') (.plus (.char '5') (.plus (.char '6') (.plus (.char '7')
      (.plus (.char '8') (.char '9')))))))))

def digitsRegex : Exp Char := .comp digitRegex (.star digitRegex)  -- [0-9]+

#eval digitsRegex.matchString "123"   -- true
#eval digitsRegex.matchString "0"     -- true
#eval digitsRegex.matchString ""      -- false
#eval digitsRegex.matchString "12a3"  -- false

/-! ## Correctness: Matcher agrees with Operational Semantics -/

/-- Key lemma: for any function with operational structure,
    the matcher computes the same result as language acceptance -/
theorem match_correct [DecidableEq A]
    {f : Exp A → Lang A} (hf : HasOperationalStructure f)
    (e : Exp A) (w : List A) :
    e.match w = (f e).acceptsWord w := by
  induction w generalizing e with
  | nil =>
    -- Base case: empty word
    simp only [Exp.match, HITrees.Regex.CoIndLang.Lang.acceptsWord]
    exact (hf e).1.symm
  | cons a rest ih =>
    -- Inductive case: consume character a
    simp only [Exp.match, HITrees.Regex.CoIndLang.Lang.acceptsWord]
    -- (e.delta a).match rest = ((f e).delta a).acceptsWord rest
    -- By IH: (e.delta a).match rest = (f (e.delta a)).acceptsWord rest
    -- By operational structure: (f e).delta a = f (e.delta a)
    rw [ih]
    have hdelta := (hf e).2 a
    rw [hdelta]

/-- Corollary: the matcher is correct for ANY operational semantics -/
theorem match_sound [DecidableEq A]
    {f : Exp A → Lang A} (hf : HasOperationalStructure f)
    (e : Exp A) (w : List A) :
    e.match w = true → (f e).acceptsWord w = true :=
  fun h => by rw [← match_correct hf]; exact h

theorem match_complete [DecidableEq A]
    {f : Exp A → Lang A} (hf : HasOperationalStructure f)
    (e : Exp A) (w : List A) :
    (f e).acceptsWord w = true → e.match w = true :=
  fun h => by rw [match_correct hf]; exact h

/-- The matcher is also correct w.r.t. any denotational semantics
    (since operational = denotational in the CoInd version!) -/
theorem acceptsWord_bisim [DecidableEq A] {L1 L2 : Lang A}
    (h : Bisimilar L1 L2) (w : List A) :
    L1.acceptsWord w = L2.acceptsWord w := by
  induction w generalizing L1 L2 with
  | nil =>
    simp only [HITrees.Regex.CoIndLang.Lang.acceptsWord]
    exact (h 1).eps_eq
  | cons a rest ih =>
    simp only [HITrees.Regex.CoIndLang.Lang.acceptsWord]
    apply ih
    intro k
    exact (h (k + 1)).delta_bisim a

/-- In the CoInd version, equal languages trivially accept the same words -/
theorem acceptsWord_eq [DecidableEq A] {L1 L2 : Lang A}
    (h : L1 = L2) (w : List A) :
    L1.acceptsWord w = L2.acceptsWord w := by
  rw [h]

/-- Main correctness theorem: the matcher agrees with any denotational semantics -/
theorem match_correct_denotational [DecidableEq A]
    {langZero langOne : Lang A}
    {langComp : Lang A → Lang A → Lang A}
    {langStar : Lang A → Lang A}
    {op den : Exp A → Lang A}
    (hop : HasOperationalStructure op)
    (hden : HasDenotationalStructure langZero langOne langComp langStar den)
    (e : Exp A) (w : List A) :
    e.match w = (den e).acceptsWord w := by
  rw [match_correct hop]
  -- In CoInd version, operational and denotational are EQUAL (not just bisimilar)
  rw [OperationalAndDenotationalAreEqual hop hden e]

end Regex
