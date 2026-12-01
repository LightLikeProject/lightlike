import Mathlib
import Lightlike.Geometry.HeatKernel.SolOpSmooth
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the heat semigroup is smoothing

`Lightlike.ParametrixAtlas.contMDiff_solOp` and `Lightlike.ParametrixAtlas.solOp_isCBound` on the flat torus `(ℝ/ℤ)²`:
`S_{1/2} f` is smooth for every continuous `f`, and its first chart derivatives are bounded by `C ∫ |f|`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.SolOpSmoothTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ f : FlatTorus 2 → ℝ, Continuous f →
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (A.solOp (1 / 2) f) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, fun f hf => A.contMDiff_solOp (by norm_num) ⟨by norm_num, by norm_num⟩ hf⟩

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 5, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FlatTorus 2 → ℝ, Continuous f →
    A.IsCBound 1 (A.solOp (1 / 2) f)
      (C * ∫ y, |f y| ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 5
  obtain ⟨C, hC0, hC⟩ := A.solOp_isCBound 1 (by norm_num) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨A, C, hC0, fun f hf => (hC f hf).2⟩

end Lightlike.SolOpSmoothTests
