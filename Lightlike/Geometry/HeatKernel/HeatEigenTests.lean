import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigen
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: eigenvectors of the heat operator on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.heatOp_eigen` on the flat torus `(ℝ/ℤ)²`, with an atlas of order `N = 3`.
The zero vector is an eigenvector of `P_{1/2}` for every `μ`, so the hypothesis can be met.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatEigenTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ w, A.heatOp (1 / 2) w = ((1 / 2 : ℝ) : ℂ) • w →
    A.heatOp (1 / 3) w = (((1 / 2 : ℝ) ^ (2 * (1 / 3 : ℝ)) : ℝ) : ℂ) • w := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, fun w hw => ParametrixAtlas.heatOp_eigen (by norm_num) (by norm_num) hw _ ⟨by norm_num, by norm_num⟩⟩

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ f g,
    ContinuousAt (fun t => inner ℂ (A.heatOp t f) g) (1 / 2) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, fun f g => A.continuousAt_inner_heatOp (by norm_num) ⟨by norm_num, by norm_num⟩ f g⟩

end Lightlike.HeatEigenTests
