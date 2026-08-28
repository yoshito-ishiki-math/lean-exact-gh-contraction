import Mathlib.Data.Fin.Basic

/-!
# Exact ordinary-GH contraction for finite ultrametrics

This is the complete statement surface submitted for comparison.  The source
and target are the explicit finite ultrametrics from Theorem 5.1 of Yoshito
Ishiki's version 1.0 report (DOI 10.5281/zenodo.21913552).

For finite metric spaces, `ExactDoubledGH dα dβ δ` states the standard
correspondence characterization `2 * d_GH = δ`: a correspondence of
distortion at most `δ` exists and every correspondence has distortion at
least `δ`.
-/

namespace Theorem41

/-- A relation covering both participating spaces. -/
structure Correspondence (α β : Type) where
  rel : α → β → Prop
  left_total : ∀ a, ∃ b, rel a b
  right_total : ∀ b, ∃ a, rel a b

/-- The distortion of a correspondence is at most the natural number `δ`. -/
def DistortionAtMost {α β : Type} (dα : α → α → Nat) (dβ : β → β → Nat)
    (R : Correspondence α β) (δ : Nat) : Prop :=
  ∀ a a' b b', R.rel a b → R.rel a' b' →
    dα a a' ≤ dβ b b' + δ ∧ dβ b b' ≤ dα a a' + δ

/-- `δ` is the exact minimum correspondence distortion. -/
def ExactDoubledGH {α β : Type} (dα : α → α → Nat) (dβ : β → β → Nat)
    (δ : Nat) : Prop :=
  (∃ R : Correspondence α β, DistortionAtMost dα dβ R δ) ∧
  ∀ R : Correspondence α β, ∀ ε,
    DistortionAtMost dα dβ R ε → δ ≤ ε

abbrev X := Fin 6
abbrev Y := Fin 5

def xComponent (x : X) : Nat := x.val / 2
def yComponent (y : Y) : Nat := if y.val < 2 then y.val else 2

/-- Three two-point components, internal distance two, cross distance ten. -/
def xDist (x x' : X) : Nat :=
  if x = x' then 0 else if xComponent x = xComponent x' then 2 else 10

/-- Component sizes `(1,1,3)`, internal distance three in the last component,
and cross distance ten. -/
def yDist (y y' : Y) : Nat :=
  if y = y' then 0 else if yComponent y = yComponent y' then 3 else 10

/-- Nonempty subsets of the six-point source, encoded by masks `1,...,63`. -/
abbrev ExpX := Fin 63

/-- Nonempty subsets of the five-point target, encoded by masks `1,...,31`. -/
abbrev ExpY := Fin 31

def xMask (A : ExpX) : Nat := A.val + 1
def yMask (A : ExpY) : Nat := A.val + 1

def bit (n i : Nat) : Bool := (n / 2^i) % 2 = 1

/-- The set of source top components met by the encoded nonempty subset. -/
def xSupport (A : ExpX) : Nat :=
  (if bit (xMask A) 0 || bit (xMask A) 1 then 1 else 0) +
  (if bit (xMask A) 2 || bit (xMask A) 3 then 2 else 0) +
  (if bit (xMask A) 4 || bit (xMask A) 5 then 4 else 0)

/-- The set of target top components met by the encoded nonempty subset. -/
def ySupport (A : ExpY) : Nat :=
  (if bit (yMask A) 0 then 1 else 0) +
  (if bit (yMask A) 1 then 2 else 0) +
  (if bit (yMask A) 2 || bit (yMask A) 3 || bit (yMask A) 4 then 4 else 0)

/-- Hausdorff distance on nonempty subsets of the source ultrametric. -/
def expXDist (A B : ExpX) : Nat :=
  if A = B then 0 else if xSupport A = xSupport B then 2 else 10

/-- Hausdorff distance on nonempty subsets of the target ultrametric. -/
def expYDist (A B : ExpY) : Nat :=
  if A = B then 0 else if ySupport A = ySupport B then 3 else 10

/-- The exact doubled ordinary GH distance drops from three to two after
passing to nonempty Hausdorff hyperspaces. -/
theorem exact_ordinary_gh_contraction :
    ExactDoubledGH xDist yDist 3 ∧
    ExactDoubledGH expXDist expYDist 2 ∧
    2 < 3 := by
  sorry

end Theorem41
