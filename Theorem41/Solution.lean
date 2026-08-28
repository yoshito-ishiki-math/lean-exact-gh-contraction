import Theorem41.Model

namespace Theorem41

set_option maxHeartbeats 2000000

private def graphCorrespondence {α β : Type} (f : α → β)
    (hs : Function.Surjective f) : Correspondence α β where
  rel a b := f a = b
  left_total a := ⟨f a, rfl⟩
  right_total b := by obtain ⟨a, rfl⟩ := hs b; exact ⟨a, rfl⟩

private def baseUpperRel (x : X) (y : Y) : Prop :=
  (x.val < 2 ∧ y.val = 0) ∨
  (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 1) ∨
  (x.val = 4 ∧ (y.val = 2 ∨ y.val = 3)) ∨
  (x.val = 5 ∧ y.val = 4)

private instance (x : X) (y : Y) : Decidable (baseUpperRel x y) := by
  unfold baseUpperRel
  infer_instance

private def baseUpper : Correspondence X Y where
  rel := baseUpperRel
  left_total := by decide
  right_total := by decide

private theorem baseUpper_distortion : DistortionAtMost xDist yDist baseUpper 3 := by
  unfold DistortionAtMost
  change ∀ a a' b b', baseUpperRel a b → baseUpperRel a' b' →
    xDist a a' ≤ yDist b b' + 3 ∧ yDist b b' ≤ xDist a a' + 3
  decide

private theorem base_upper :
    ∃ R : Correspondence X Y, DistortionAtMost xDist yDist R 3 := by
  exact ⟨baseUpper, baseUpper_distortion⟩

private theorem base_lower (R : Correspondence X Y) (ε : Nat)
    (hR : DistortionAtMost xDist yDist R ε) : 3 ≤ ε := by
  by_contra hε
  have he : ε ≤ 2 := by omega
  obtain ⟨xu, hu⟩ := R.right_total (2 : Y)
  obtain ⟨xv, hv⟩ := R.right_total (3 : Y)
  obtain ⟨xw, hw⟩ := R.right_total (4 : Y)
  have huv := hR xu xv 2 3 hu hv
  have huw := hR xu xw 2 4 hu hw
  have hvw := hR xv xw 3 4 hv hw
  fin_cases xu <;> fin_cases xv <;> fin_cases xw <;>
    simp [xDist, yDist, xComponent, yComponent] at huv huw hvw <;> omega

theorem base_exact : ExactDoubledGH xDist yDist 3 := by
  exact ⟨base_upper, base_lower⟩

private def localCode (mask shift : Nat) : Nat := (mask / 2^shift) % 4

private def expMapMask (m : Nat) : Nat :=
  let c0 := localCode m 0
  let c1 := localCode m 2
  let c2 := localCode m 4
  let s := (if c0 = 0 then 0 else 1) + (if c1 = 0 then 0 else 2) + (if c2 = 0 then 0 else 4)
  if s = 1 then 1
  else if s = 2 then 2
  else if s = 4 then 3
  else
    let targetSupport := if s = 3 then 4 else if s = 5 then 5 else if s = 6 then 6 else 7
    let rank := if s = 3 then (c0 - 1) + 3 * (c1 - 1)
      else if s = 5 then (c0 - 1) + 3 * (c2 - 1)
      else if s = 6 then (c1 - 1) + 3 * (c2 - 1)
      else (c0 - 1) + 3 * (c1 - 1) + 9 * (c2 - 1)
    (targetSupport % 4) + 4 * (rank % 7 + 1)

private def expMap (A : ExpX) : ExpY :=
  ⟨expMapMask (xMask A) - 1, by
    fin_cases A <;> decide⟩

private theorem expMap_surjective : Function.Surjective expMap := by
  decide

private theorem expMap_distortion :
    ∀ A A' : ExpX,
      expXDist A A' ≤ expYDist (expMap A) (expMap A') + 2 ∧
      expYDist (expMap A) (expMap A') ≤ expXDist A A' + 2 := by
  decide

private theorem hyperspace_upper :
    ∃ R : Correspondence ExpX ExpY, DistortionAtMost expXDist expYDist R 2 := by
  let R := graphCorrespondence expMap expMap_surjective
  refine ⟨R, ?_⟩
  intro A A' B B' h h'
  subst B; subst B'
  exact expMap_distortion A A'

private theorem expX_separated (A A' : ExpX) (h : expXDist A A' ≤ 1) : A = A' := by
  simp only [expXDist] at h
  split at h
  · assumption
  · split at h <;> omega

private theorem hyperspace_lower (R : Correspondence ExpX ExpY) (ε : Nat)
    (hR : DistortionAtMost expXDist expYDist R ε) : 2 ≤ ε := by
  by_contra hε
  have he : ε ≤ 1 := by omega
  choose f hf using R.left_total
  have hinj : Function.Injective f := by
    intro A A' haa
    have h := (hR A A' (f A) (f A') (hf A) (hf A')).1
    have h' : expXDist A A' ≤ ε := by simpa [haa, expYDist] using h
    exact expX_separated A A' (h'.trans he)
  have hc := Fintype.card_le_of_injective f hinj
  norm_num at hc

theorem hyperspace_exact : ExactDoubledGH expXDist expYDist 2 := by
  exact ⟨hyperspace_upper, hyperspace_lower⟩

/-- The doubled ordinary GH distortion drops from 3 to 2 after passing to the
nonempty Hausdorff hyperspaces of the explicit finite ultrametrics. -/
theorem exact_ordinary_gh_contraction :
    ExactDoubledGH xDist yDist 3 ∧
    ExactDoubledGH expXDist expYDist 2 ∧
    2 < 3 := by
  exact ⟨base_exact, hyperspace_exact, by decide⟩

#print axioms exact_ordinary_gh_contraction

end Theorem41
