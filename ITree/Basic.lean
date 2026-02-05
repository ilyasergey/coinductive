import Coinductive

namespace ITree
open Coinductive Lean.Order

structure Effect : Type (u + 1) where
  I : Type u
  O : I → Type u

inductive ITreeF (E : Effect.{u}) (R : Type v) (ITree : Type w) : Type (max u v w) where
  | ret (r : R)
  | tau (t : ITree)
  | vis (i : E.I) (k : E.O i → ITree)

inductive ITreeF.In (E : Effect.{u}) (R : Type u) : Type u where
  | ret (r : R)
  | tau
  | vis (i : E.I)

instance (E : Effect.{u}) (R : Type u) : QPF (ITreeF E R) where
  PF := ⟨ITreeF.In E R, fun
    | .ret _ => PEmpty
    | .tau => PUnit
    | .vis i => E.O i⟩
  unpack
    | .ret r => .obj (.ret r) nofun
    | .tau t => .obj .tau λ _ => t
    | .vis i k => .obj (.vis i) k
  pack
    | .obj (.ret r) _ => .ret r
    | .obj .tau k => .tau (k ⟨⟩)
    | .obj (.vis i) k => .vis i k
  unpack_pack := by rintro _ ⟨⟩ <;> simp
  pack_unpack := by rintro _ (⟨⟨⟩, _⟩ | ⟨⟨⟩⟩) <;> simp <;> funext x <;> cases x

abbrev ITree (E : Effect.{u}) (R : Type u) : Type u := CoInd (ITreeF E R)

variable {E : Effect.{u}} {R : Type u}

def ITree.fold (t : ITreeF E R (ITree E R)) : ITree E R := CoInd.fold _ t
def ITree.ret (r : R) : ITree E R := ITree.fold (.ret r)
def ITree.tau (t : ITree E R) : ITree E R := ITree.fold (.tau t)
def ITree.vis (i : E.I) (k : E.O i → ITree E R) : ITree E R := ITree.fold (.vis i k)
def ITree.unfold (t : ITree E R) : ITreeF E R (ITree E R) := CoInd.unfold _ t

def ITree.spin : ITree E R := cofix _ (ITreeF.tau) PUnit.unit

instance : Inhabited (ITreeF E R PUnit) where default := .tau ⟨⟩

@[partial_fixpoint_monotone]
theorem tau_mono α [PartialOrder α] (f : α → ITree E R) :
  monotone f →
  monotone (λ x => ITree.tau (f x)) := by
    intro hf t1 t2 hle
    simp [PartialOrder.rel, CoInd.le, ITree.tau, ITree.fold, QPF.unpack]
    right
    constructor <;> try rfl
    intro _
    apply hf
    apply hle

@[partial_fixpoint_monotone]
theorem vis_mono α [PartialOrder α] i (f : α → E.O i → ITree E R) :
  monotone f →
  monotone (λ x => ITree.vis i (f x)) := by
    intro hf t1 t2 hle
    simp [PartialOrder.rel, CoInd.le, QPF.unpack]
    right
    constructor <;> try rfl
    intro _
    apply hf
    apply hle

def ITree.bind {S} (t1 : ITree E R) (t2 : R → ITree E S) :=
  match t1.unfold with
  | .ret r => t2 r
  | .tau t => .tau (ITree.bind t t2)
  | .vis i k => .vis i (λ o => ITree.bind (k o) t2)
partial_fixpoint

/-- bot = fold (.tau bot) -/
theorem bot_eq_fold_tau : CoInd.le.bot (ITreeF E R) =
    CoInd.fold _ (.tau (CoInd.le.bot (ITreeF E R))) := by
  show cofix _ (fun _ => default) PUnit.unit = _
  rw [cofix_eq]
  simp only [QPF.map, QPF.pack]
  rfl

/-- bot.unfold = tau bot -/
theorem bot_unfold_eq : ITree.unfold (CoInd.le.bot (ITreeF E R)) = .tau (CoInd.le.bot _) := by
  rw [bot_eq_fold_tau]
  simp only [ITree.unfold, fold_unfold]
  rw [← bot_eq_fold_tau]

/-- bind bot k = bot -/
theorem bind_bot {S} (k : R → ITree E S) : ITree.bind (CoInd.le.bot _) k = CoInd.le.bot _ := by
  apply CoInd.ext
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bot_eq_fold_tau (E := E) (R := S)]
    simp only [CoInd.fold_approx, QPF.map, QPF.pack]
    rw [ITree.bind, bot_unfold_eq]
    simp only [ITree.tau, ITree.fold, CoInd.fold_approx, QPF.map, QPF.pack]
    exact congrArg (ITreeF.tau) ih

/-- Helper: bind is monotone in both arguments -/
theorem bind_mono_helper {S} (t1 t2 : ITree E R) (k1 k2 : R → ITree E S) :
    t1 ⊑ t2 →
    (∀ r, k1 r ⊑ k2 r) →
    ITree.bind t1 k1 ⊑ ITree.bind t2 k2 := by
  intro hle hk
  apply CoInd.le.coinduct (ITreeF E S)
    (fun a b => (a ⊑ b) ∨
      ∃ s1 s2 c1 c2, a = ITree.bind s1 c1 ∧ b = ITree.bind s2 c2 ∧ s1 ⊑ s2 ∧ (∀ r, c1 r ⊑ c2 r))
  case x => right; exact ⟨t1, t2, k1, k2, rfl, rfl, hle, hk⟩
  intro a b hab
  cases hab with
  | inl hle' =>
    simp only [PartialOrder.rel, CoInd.le] at hle'
    cases hle' with
    | inl hbot => left; exact hbot
    | inr hcoh =>
      right
      apply coherent1_mono _ _ _ _ hcoh
      intro x y hxy; left; exact hxy
  | inr hex =>
    obtain ⟨s1, s2, c1, c2, ha, hb, hles, hkc⟩ := hex
    subst ha hb
    simp only [PartialOrder.rel, CoInd.le] at hles
    cases hles with
    | inl hbot =>
      left
      subst hbot
      exact bind_bot c1
    | inr hcoh =>
      -- Need to match on the unfolded structure
      rcases hcoh with ⟨i, _, _, ks1, ks2, heq1, heq2, hchildren⟩
      -- Convert heq1/heq2 to use ITree.unfold notation
      have heq1' : QPF.unpack s1.unfold = .obj i ks1 := heq1
      have heq2' : QPF.unpack s2.unfold = .obj i ks2 := heq2
      -- Case analysis on s1.unfold and s2.unfold
      match hs1 : s1.unfold, hs2 : s2.unfold with
      | .ret r1, .ret r2 =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        have hr : r1 = r2 := by
          have : ITreeF.In.ret r1 = ITreeF.In.ret r2 := hi1.trans hi2.symm
          injection this
        subst hr
        -- bind (ret r1) c1 = c1 r1, bind (ret r1) c2 = c2 r1
        have hc1c2 := hkc r1
        simp only [PartialOrder.rel, CoInd.le] at hc1c2
        cases hc1c2 with
        | inl hbot =>
          -- c1 r1 = bot, so bind s1 c1 = bot
          left
          rw [ITree.bind, hs1]
          exact hbot
        | inr hcohc =>
          right
          show coherent1 _ (QPF.unpack (ITree.bind s1 c1).unfold) (QPF.unpack (ITree.bind s2 c2).unfold)
          rw [ITree.bind, ITree.bind, hs1, hs2]
          simp only [ITree.unfold]  -- reduce the match expressions and unfold ITree.unfold
          rcases hcohc with ⟨ic, _, _, kc1', kc2', heqc1, heqc2, hchildrenc⟩
          rw [heqc1, heqc2]
          constructor <;> try rfl
          intro o; left; exact hchildrenc o
      | .ret _, .tau _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .ret _, .vis _ _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .tau _, .ret _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .tau t1', .tau t2' =>
        right
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 hks1
        injection heq2' with hi2 hks2
        -- i = ITreeF.In.tau, so Out i = PUnit
        subst hi1
        have ht'le : t1' ⊑ t2' := by
          have h := hchildren PUnit.unit
          have eq1 : ks1 = (fun _ => t1') := eq_of_heq hks1.symm
          have eq2 : ks2 = (fun _ => t2') := eq_of_heq hks2.symm
          simp only [eq1, eq2] at h
          exact h
        show coherent1 _ (QPF.unpack (ITree.bind s1 c1).unfold) (QPF.unpack (ITree.bind s2 c2).unfold)
        rw [ITree.bind, ITree.bind, hs1, hs2]
        simp only [ITree.unfold, fold_unfold, ITree.tau, ITree.fold, QPF.unpack]
        constructor <;> try rfl
        intro _
        right
        exact ⟨t1', t2', c1, c2, rfl, rfl, ht'le, hkc⟩
      | .tau _, .vis _ _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .vis _ _, .ret _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .vis _ _, .tau _ =>
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 _
        injection heq2' with hi2 _
        exact absurd (hi1.trans hi2.symm) (by intro h; cases h)
      | .vis iv1 kv1, .vis iv2 kv2 =>
        right
        rw [hs1, QPF.unpack] at heq1'
        rw [hs2, QPF.unpack] at heq2'
        injection heq1' with hi1 hks1
        injection heq2' with hi2 hks2
        have hiv : iv1 = iv2 := by
          have : ITreeF.In.vis iv1 = ITreeF.In.vis iv2 := hi1.trans hi2.symm
          injection this
        subst hiv
        -- i = ITreeF.In.vis iv1, so Out i = E.O iv1
        subst hi1
        have hkvle : ∀ o, kv1 o ⊑ kv2 o := fun o => by
          have h := hchildren o
          have eq1 : ks1 = kv1 := eq_of_heq hks1.symm
          have eq2 : ks2 = kv2 := eq_of_heq hks2.symm
          simp only [eq1, eq2] at h
          exact h
        show coherent1 _ (QPF.unpack (ITree.bind s1 c1).unfold) (QPF.unpack (ITree.bind s2 c2).unfold)
        rw [ITree.bind, ITree.bind, hs1, hs2]
        simp only [ITree.unfold, fold_unfold, ITree.vis, ITree.fold, QPF.unpack]
        constructor <;> try rfl
        intro o
        right
        exact ⟨kv1 o, kv2 o, c1, c2, rfl, rfl, hkvle o, hkc⟩

@[partial_fixpoint_monotone]
theorem bind_mono α {S} [PartialOrder α]
  (f : α → ITree E R) (g : α → R → ITree E S) :
  monotone f →
  monotone g →
  monotone (λ x => ITree.bind (f x) (g x)) := by
    intro hf hg t1 t2 hle
    simp only [PartialOrder.rel]
    apply bind_mono_helper
    · apply hf; exact hle
    · intro r; apply hg; exact hle

def ITree.iter {α β} (t : α → ITree E (α ⊕ β)) : α → ITree E β :=
  λ a => ITree.bind (t a) λ
    | .inl a => .iter t a
    | .inr b => .ret b
partial_fixpoint

def ITree.interp {F} (f : (i : E.I) → ITree F (E.O i)) : ITree E R → ITree F R :=
  ITree.iter λ t =>
    match t.unfold with
    | .ret r => .ret (.inr r)
    | .tau t => .ret (.inl t)
    | .vis i k => ITree.bind (f i) (λ o => .ret (.inl (k o)))

def f {E R} : ITree E R := f
partial_fixpoint

def spin2 {E R} : ITree E R := ITree.tau spin2
partial_fixpoint

example {E R} : @spin2 E R = spin2 := by unfold spin2; rfl

-- TODO: I did not expect this to work. I guess it works, but we cannot prove it monotone
def ITree.test (t1 : ITree E R) : ITree E R :=
  match t1.unfold with
  | .ret r => .ret r
  | .tau t => ITree.test t
  | .vis i k => .vis i (λ o => ITree.test (k o))
partial_fixpoint


end ITree
