import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelJoint
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: uniform chart bounds of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_chart_bounds` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 5 ≥ n/2 + 2 + 2`, at derivative order `ℓ = 2` and `t = 1/2`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.LeviKernelJointTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 5, ∀ i : A.ι, ∃ C : ℝ, ∀ m ≤ 2,
    ∀ a ∈ Metric.ball (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i) (A.z i)) (A.ρ i),
      (∀ y, ‖iteratedFDeriv ℝ m (fun a' => A.leviKernel (1 / 2) ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a') y) a‖
        ≤ C) ∧ Continuous (fun y => iteratedFDeriv ℝ m
          (fun a' => A.leviKernel (1 / 2) ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a') y) a) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 5
  exact ⟨A, fun i => A.leviKernel_chart_bounds 2 (by norm_num) ⟨by norm_num, by norm_num⟩ i⟩

end Lightlike.LeviKernelJointTests
