import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace Theorem41

/-- A correspondence, presented as a total relation on both sides. -/
structure Correspondence (α β : Type) where
  rel : α → β → Prop
  left_total : ∀ a, ∃ b, rel a b
  right_total : ∀ b, ∃ a, rel a b

/-- The relation has distortion at most `δ`. Distances are integral here. -/
def DistortionAtMost {α β : Type} (dα : α → α → Nat) (dβ : β → β → Nat)
    (R : Correspondence α β) (δ : Nat) : Prop :=
  ∀ a a' b b', R.rel a b → R.rel a' b' → dα a a' ≤ dβ b b' + δ ∧ dβ b b' ≤ dα a a' + δ

/-- `δ` is the exact minimum correspondence distortion. For finite metric
spaces this is the usual correspondence formula for `2 * d_GH`. -/
def ExactDoubledGH {α β : Type} (dα : α → α → Nat) (dβ : β → β → Nat)
    (δ : Nat) : Prop :=
  (∃ R : Correspondence α β, DistortionAtMost dα dβ R δ) ∧
  ∀ R : Correspondence α β, ∀ ε, DistortionAtMost dα dβ R ε → δ ≤ ε

abbrev X := Fin 6
abbrev Y := Fin 5

def xComponent (x : X) : Nat := x.val / 2

def yComponent (y : Y) : Nat := if y.val < 2 then y.val else 2

def xDist (x x' : X) : Nat :=
  if x = x' then 0 else if xComponent x = xComponent x' then 2 else 10

def yDist (y y' : Y) : Nat :=
  if y = y' then 0 else if yComponent y = yComponent y' then 3 else 10

/-- Nonempty subsets of the six-point source, encoded by masks `1,...,63`. -/
abbrev ExpX := Fin 63

/-- Nonempty subsets of the five-point target, encoded by masks `1,...,31`. -/
abbrev ExpY := Fin 31

def xMask (A : ExpX) : Nat := A.val + 1
def yMask (A : ExpY) : Nat := A.val + 1

def bit (n i : Nat) : Bool := (n / 2^i) % 2 = 1

def xSupport (A : ExpX) : Nat :=
  (if bit (xMask A) 0 || bit (xMask A) 1 then 1 else 0) +
  (if bit (xMask A) 2 || bit (xMask A) 3 then 2 else 0) +
  (if bit (xMask A) 4 || bit (xMask A) 5 then 4 else 0)

def ySupport (A : ExpY) : Nat :=
  (if bit (yMask A) 0 then 1 else 0) +
  (if bit (yMask A) 1 then 2 else 0) +
  (if bit (yMask A) 2 || bit (yMask A) 3 || bit (yMask A) 4 then 4 else 0)

/-- Hausdorff distance on nonempty subsets of `X₀`, using the support-block
description proved in the paper. -/
def expXDist (A B : ExpX) : Nat :=
  if A = B then 0 else if xSupport A = xSupport B then 2 else 10

/-- Hausdorff distance on nonempty subsets of `Y₀`, using the support-block
description proved in the paper. -/
def expYDist (A B : ExpY) : Nat :=
  if A = B then 0 else if ySupport A = ySupport B then 3 else 10

end Theorem41
