import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelDelta
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the initial condition of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_delta` on the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 3`,
for the constant function `1`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviKernelDeltaTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ x : FlatTorus 2,
    |(∫ y, A.leviKernel t x y * 1 ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) - 1| ≤ ε := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.leviKernel_delta (by norm_num) continuous_const⟩

end Lightlike.LeviKernelDeltaTests
