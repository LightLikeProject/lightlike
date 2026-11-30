import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelTime
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the time derivative of the parametrix operators on the Volterra series

Non-vacuity of `Lightlike.ParametrixAtlas.abs_laplaceBeltrami_le` and `dK_props` on the flat torus `(ℝ/ℤ)²` with an
atlas of order `N = 3 ≥ n/2 + 2`; and of `Lightlike.abs_pd_le` on a coordinate.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.DuhamelTimeTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ F : FlatTorus 2 → ℝ,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) 2 F → ∀ B : ℝ, A.IsCBound 2 F B →
      ∀ x, |(NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami F x| ≤ C * B := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.abs_laplaceBeltrami_le⟩

example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    ∃ B : ℝ, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, |A.dK x y τ s| ≤ B := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, (A.dK_props (by norm_num) x y).2.1⟩

example (y : Fin 2 → ℝ) : |pd 0 (fun w : Fin 2 → ℝ => w 0) y| ≤ ‖iteratedFDeriv ℝ 1 (fun w : Fin 2 → ℝ => w 0) y‖ :=
  abs_pd_le _ 0 y

end Lightlike.DuhamelTimeTests
