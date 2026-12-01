import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceIntegral
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the small-time expansion of `∫ K(t, x, x)` on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.hasHeatExpansion_integral_leviKernel` on the flat torus `(ℝ/ℤ)²`, with an
atlas of order `N = 3`. The expansion holds to order `4`, and its leading coefficient is `(4π)^{-1} vol_g(M)`
(`Lightlike.ParametrixAtlas.traceCoeff_zero`).
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatTraceIntegralTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    Geometry.HeatTraceExpansion.HasHeatExpansion
      (fun t => ∫ x, A.leviKernel t x x ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) 2
      A.traceCoeff 4 ∧
    A.traceCoeff 0 = (4 * Real.pi) ^ (-(2 : ℝ) / 2) *
      (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure.real univ := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  refine ⟨A, A.hasHeatExpansion_integral_leviKernel (by norm_num), ?_⟩
  simpa using A.traceCoeff_zero

end Lightlike.HeatTraceIntegralTests
