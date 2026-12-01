import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceZero
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the zero eigenvalue on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.solOp_one` and `Lightlike.ParametrixAtlas.exists_lam_eq_zero` on the flat
torus `(ℝ/ℤ)²` with an atlas of order `N = 3`. The torus is non-empty, so the eigenbasis of
`Lightlike.ParametrixAtlas.exists_heat_eigenbasis` contains the eigenvalue `0`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatTraceZeroTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, A.solOp (1 / 2) (fun _ => 1) 0 = 1 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.solOp_one (by norm_num) _ ⟨by norm_num, by norm_num⟩ 0⟩

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ (ι : Type) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧
    ∃ i, lam i = 0 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨ι, b, lam, h0, hPt, -, -, -⟩ := A.exists_heat_eigenbasis (by norm_num)
  exact ⟨A, ι, lam, h0, A.exists_lam_eq_zero (by norm_num) b lam fun i => hPt i _ ⟨by norm_num, by norm_num⟩⟩

end Lightlike.HeatTraceZeroTests
