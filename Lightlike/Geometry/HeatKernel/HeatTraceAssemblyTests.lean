import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceAssembly
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Laplace spectrum and its heat expansion on the flat torus

`Lightlike.Riemannian.exists_laplace_spectrum_heatExpansion` on the flat torus `(ℝ/ℤ)²`, `n = 2`. The eigenvalues
form a sequence `0 = λ₀ ≤ λ₁ ≤ … → ∞`, and the heat trace has the expansion to order `3` with
`a_0 = (4π)^{-1} vol(M)`. `HasHeatExpansion.mono` and `rpow_isBigO_rpow` are checked on a pure power.
-/

open Set Manifold MeasureTheory Filter Topology
noncomputable section
namespace Lightlike.HeatTraceAssemblyTests

open Lightlike.FlatTorus Lightlike.Geometry.HeatTraceExpansion

example : ∃ ev : ℕ → ℝ, ev 0 = 0 ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧ ∃ a : ℕ → ℝ,
    a 0 = (4 * Real.pi) ^ (-(2 : ℝ) / 2) *
      (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure.real univ ∧
    HasHeatExpansion (heatTrace ev fun _ => 1) 2 a 3 := by
  obtain ⟨ev, -, h0, hm, ht, -, -, -, a, ha0, -, -, hK⟩ :=
    Riemannian.exists_laplace_spectrum_heatExpansion (flatRiemannian 2) (by norm_num)
  exact ⟨ev, h0, hm, ht, a, by simpa using ha0, hK 3⟩

/-- `t^{1 - 1/2}` has the expansion with all coefficients zero to order `1` in dimension `1`, and therefore to
order `0`. -/
example : HasHeatExpansion (fun t => t ^ ((1 : ℝ) - 1 / 2)) 1 (fun _ => 0) 0 :=
  HasHeatExpansion.mono (K' := 1) (by
    unfold HasHeatExpansion
    simpa using Asymptotics.isBigO_refl (fun t : ℝ => t ^ ((1 : ℝ) - 1 / 2)) (𝓝[>] 0)) (by norm_num)

end Lightlike.HeatTraceAssemblyTests
