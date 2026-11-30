import Mathlib
import Lightlike.Geometry.HeatKernel.LeviSolution
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: continuity in the second variable of Levi's correction

Non-vacuity of `Lightlike.ParametrixAtlas.dK_bound` and `continuous_levi_conv_kernel_time_snd` on the flat torus
`(ℝ/ℤ)²` with an atlas of order `N = 3 ≥ n/2 + 2`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviSolutionTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ B : ℝ, ∀ x y : FlatTorus 2, ∀ τ ∈ Ioc (0 : ℝ) 1,
    ∀ s ∈ Ioc (0 : ℝ) 1, |A.dK x y τ s| ≤ B := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.dK_bound (by norm_num)⟩

example (x : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    Continuous (fun y => levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr 1 x y +
      ∫ s in Ioo 0 1, A.dK x y (1 - s) s) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.continuous_levi_conv_kernel_time_snd (by norm_num) x ⟨one_pos, le_rfl⟩⟩

end Lightlike.LeviSolutionTests
