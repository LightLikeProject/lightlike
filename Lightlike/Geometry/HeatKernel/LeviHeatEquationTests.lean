import Mathlib
import Lightlike.Geometry.HeatKernel.LeviHeatEquation
import Lightlike.Geometry.FlatTorusRiemannian
import Lightlike.Spacetime.LaplaceBeltrami.Tests

/-!
# Tests: the Levi kernel solves the heat equation

Non-vacuity of `Lightlike.ParametrixAtlas.levi_kernel_heat` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 3 ≥ n/2 + 2`, at `t = 1/2`; and of `Lightlike.IsCoordMetric.coordLaplacian_sub` for the flat metric of the line:
`Δ(y² − y) = Δ(y²) − Δ(y) = −2`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviHeatEquationTests

open Lightlike.FlatTorus Lightlike.LaplaceBeltramiTests

example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ D,
    HasDerivAt (fun t => A.leviKernel t x y) D (1 / 2) ∧
      D + (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x => A.leviKernel (1 / 2) x y) x = 0 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.levi_kernel_heat (by norm_num) x y ⟨by norm_num, by norm_num⟩⟩

example (y : Fin 1 → ℝ) : coordLaplacian gLine (fun w => w 0 * w 0 - w 0) y = -2 := by
  have hF : ContDiffOn ℝ 2 (fun w : Fin 1 → ℝ => w 0 * w 0) univ := by fun_prop
  have hG : ContDiffOn ℝ 2 (fun w : Fin 1 → ℝ => w 0) univ := by fun_prop
  rw [isCoordMetric_gLine.coordLaplacian_sub hF hG (mem_univ y), coordLaplacian_gLine_sq, coordLaplacian_gLine_coord]
  ring

end Lightlike.LeviHeatEquationTests
