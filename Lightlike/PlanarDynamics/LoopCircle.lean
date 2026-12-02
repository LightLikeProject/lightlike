import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A closed loop as a map of the circle

A curve `g : ℝ → X` that is continuous on `[0, 2π]`, closed (`g 0 = g (2π)`) and injective on `[0, 2π)` is a
continuous injective map of the unit circle with the same image (`exists_circle_param`): Mathlib's
`AddCircle.liftIco` on `AddCircle (2π)`, composed with the homeomorphism `AddCircle (2π) ≃ₜ Circle`. This is the
form of a Jordan curve in `Lightlike.PL.jordan_curve_theorem`.
-/

open Set Real

namespace Lightlike.PlanarDynamics

/-- **A closed loop on `[0, 2π]`, injective on `[0, 2π)`, is a Jordan curve**: a continuous injective
`F : Circle → X` with range `g '' [0, 2π]`. -/
theorem exists_circle_param {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hc : ContinuousOn g (Icc 0 (2 * π)))
    (hp : g 0 = g (2 * π)) (hi : InjOn g (Ico 0 (2 * π))) :
    ∃ F : Circle → X, Continuous F ∧ Function.Injective F ∧ range F = g '' Icc 0 (2 * π) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  set L : AddCircle (2 * π) → X := AddCircle.liftIco (2 * π) 0 g
  have hL : Continuous L := AddCircle.liftIco_continuous (by simpa using hp) (by simpa using hc)
  have hLi : Function.Injective L := by
    intro z w h
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (0 + 2 * π), (x : AddCircle (2 * π)) = z :=
      ⟨(AddCircle.equivIco (2 * π) 0 z : ℝ), (AddCircle.equivIco (2 * π) 0 z).2,
        (AddCircle.equivIco (2 * π) 0).symm_apply_apply z⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (0 : ℝ) (0 + 2 * π), (y : AddCircle (2 * π)) = w :=
      ⟨(AddCircle.equivIco (2 * π) 0 w : ℝ), (AddCircle.equivIco (2 * π) 0 w).2,
        (AddCircle.equivIco (2 * π) 0).symm_apply_apply w⟩
    simp only [L, AddCircle.liftIco_coe_apply hx, AddCircle.liftIco_coe_apply hy] at h
    rw [zero_add] at hx hy
    rw [hi hx hy h]
  refine ⟨L ∘ AddCircle.homeomorphCircle'.symm, hL.comp AddCircle.homeomorphCircle'.symm.continuous,
    hLi.comp AddCircle.homeomorphCircle'.symm.injective, ?_⟩
  rw [Set.range_comp, AddCircle.homeomorphCircle'.symm.range_coe, image_univ]
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (0 + 2 * π), (x : AddCircle (2 * π)) = z :=
      ⟨(AddCircle.equivIco (2 * π) 0 z : ℝ), (AddCircle.equivIco (2 * π) 0 z).2,
        (AddCircle.equivIco (2 * π) 0).symm_apply_apply z⟩
    rw [zero_add] at hx
    exact ⟨x, Ico_subset_Icc_self hx, by simp only [L]; rw [AddCircle.liftIco_coe_apply (by simpa using hx)]⟩
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.2 with h | h
    · refine ⟨((0 : ℝ) : AddCircle (2 * π)), ?_⟩
      simp only [L]; rw [AddCircle.liftIco_coe_apply (by simp; positivity), h, hp]
    · exact ⟨(x : AddCircle (2 * π)), by simp only [L]; rw [AddCircle.liftIco_coe_apply (by simpa using ⟨hx.1, h⟩)]⟩

end Lightlike.PlanarDynamics
