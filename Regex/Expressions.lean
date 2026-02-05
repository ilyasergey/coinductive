/-
  Regular Expressions as an Inductive Datatype

  This file corresponds to Expressions.dfy from the paper
  "Well-Behaved (Co)algebraic Semantics of Regular Expressions in Dafny"
-/

namespace HITrees.Regex

/-- Regular expressions parametric in an alphabet A -/
inductive Exp (A : Type u) : Type u where
  | zero : Exp A                           -- Empty language
  | one : Exp A                            -- Epsilon (empty string)
  | char : A → Exp A                       -- Single character
  | plus : Exp A → Exp A → Exp A           -- Union/alternation
  | comp : Exp A → Exp A → Exp A           -- Concatenation
  | star : Exp A → Exp A                   -- Kleene star
  deriving Repr, DecidableEq

namespace Exp

/-- Does the expression accept the empty string? (nullability) -/
def eps {A} : Exp A → Bool
  | zero => false
  | one => true
  | char _ => false
  | plus e1 e2 => eps e1 || eps e2
  | comp e1 e2 => eps e1 && eps e2
  | star _ => true

/-- Brzozowski derivative: what remains after consuming character `a`? -/
def delta {A} [DecidableEq A] (e : Exp A) (a : A) : Exp A :=
  match e with
  | zero => zero
  | one => zero
  | char b => if a = b then one else zero
  | plus e1 e2 => plus (delta e1 a) (delta e2 a)
  | comp e1 e2 =>
      plus (comp (delta e1 a) e2)
           (comp (if eps e1 then one else zero) (delta e2 a))
  | star e1 => comp (delta e1 a) (star e1)

end Exp

end HITrees.Regex
