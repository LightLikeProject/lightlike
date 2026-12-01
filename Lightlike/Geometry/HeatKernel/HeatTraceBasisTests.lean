import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceBasis
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the heat trace in an eigenbasis on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.exists_heat_eigenbasis` on the flat torus `(ℝ/ℤ)²`, with an atlas of order
`N = 3`: the eigenvalue series `∑ e^{-tλ_i}` converges to `∫ K(t, x, x)` at `t = 1/3`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatTraceBasisTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ (ι : Type) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧
    HasSum (fun i => Real.exp (-(1 / 3) * lam i))
      (∫ x, A.leviKernel (1 / 3) x x ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) ∧
    ∀ c : ℝ, {i | lam i ≤ c}.Finite := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨ι, -, lam, h0, -, -, htr, hfin⟩ := A.exists_heat_eigenbasis (by norm_num)
  exact ⟨A, ι, lam, h0, htr _ ⟨by norm_num, by norm_num⟩, hfin⟩

end Lightlike.HeatTraceBasisTests
