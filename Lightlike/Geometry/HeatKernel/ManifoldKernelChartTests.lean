import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldKernelChart
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: joint smoothness of the manifold parametrix and the time derivative of its operators

Non-vacuity of `Lightlike.ParametrixAtlas.contDiffOn_kernel_chart` and `hasDerivAt_kernelOp` on the flat torus
`(ℝ/ℤ)²` at every order `N`, with the constant function `1`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldKernelChartTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∀ (x₀ : FlatTorus 2) (i' : A.ι),
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      A.kernel q.1 ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i')).symm q.2.2))
      (Ioi 0 ×ˢ ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).target ×ˢ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i')).target)) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.contDiffOn_kernel_chart⟩

example (N : ℕ) (x : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    HasDerivAt (fun s => A.kernelOp s (fun _ => 1) x)
      (∫ z, deriv (fun s' => A.kernel s' x z) 1 * 1 ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) 1 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.hasDerivAt_kernelOp one_pos continuous_const x⟩

end Lightlike.ManifoldKernelChartTests
