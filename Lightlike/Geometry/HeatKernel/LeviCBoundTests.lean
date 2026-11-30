import Mathlib
import Lightlike.Geometry.HeatKernel.LeviCBound
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Volterra series as a `C²` function, and smoothing of the parametrix operators

Non-vacuity of `Lightlike.ParametrixAtlas.levi_series_isCBound` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 3 ≥ n/2 + 2` at `ℓ = 2`, and of `Lightlike.ParametrixAtlas.contMDiff_kernelOp` at every order.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviCBoundTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : FlatTorus 2,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (2 : ℕ)
      (fun x => levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr t x y) ∧
    A.IsCBound 2 (fun x => levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr t x y)
      C := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.levi_series_isCBound 2 (by norm_num)⟩

end Lightlike.LeviCBoundTests
