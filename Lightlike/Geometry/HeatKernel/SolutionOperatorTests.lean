import Mathlib
import Lightlike.Geometry.HeatKernel.SolutionOperator
import Lightlike.Geometry.FlatTorusRiemannian
import Lightlike.Spacetime.LaplaceBeltrami.Tests

/-!
# Tests: the solution operator of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.solOp_heat` on the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 3`, for
the constant function `1` at `t = 1/2`; and of `Lightlike.IsCoordMetric.coordLaplacian_mul_const` for the flat line:
`Δ(3 y²) = 3 Δ(y²) = −6`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.SolutionOperatorTests

open Lightlike.FlatTorus Lightlike.LaplaceBeltramiTests

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ x : FlatTorus 2, ∃ D,
    HasDerivAt (fun t => A.solOp t (fun _ => 1) x) D (1 / 2) ∧
      D + (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (A.solOp (1 / 2) fun _ => 1) x = 0 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, (A.solOp_heat (by norm_num) continuous_const ⟨by norm_num, by norm_num⟩).2⟩

example (y : Fin 1 → ℝ) : coordLaplacian gLine (fun w => w 0 * w 0 * 3) y = -6 := by
  have hF : ContDiffOn ℝ 2 (fun w : Fin 1 → ℝ => w 0 * w 0) univ := by fun_prop
  rw [isCoordMetric_gLine.coordLaplacian_mul_const hF 3 (mem_univ y), coordLaplacian_gLine_sq]
  norm_num

end Lightlike.SolutionOperatorTests
