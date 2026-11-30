import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldDelta
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the delta property of the manifold parametrix

Non-vacuity of `Lightlike.ParametrixAtlas.tendsto_integral_left` on the flat torus `(ℝ/ℤ)²` at every order, for the
constant function `1`: `∫ H(t, x, y) dvol(x) → 1` uniformly in `y`, and of `tendsto_integral` (the second slot). Trust check of `exists_pos_le_finite`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.ManifoldDeltaTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
    ∀ y, |(∫ x, A.kernel t x y * 1 ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) - 1| ≤ ε := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.tendsto_integral_left continuous_const⟩

/-- The second slot: `∫ H(t, x, y) dvol(y) → 1` uniformly in `x`. -/
example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
    ∀ x, |(∫ y, A.kernel t x y * 1 ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) - 1| ≤ ε := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.tendsto_integral continuous_const⟩

example : ∃ t₀ > (0 : ℝ), ∀ i : Fin 2, t₀ ≤ (fun _ => (1 : ℝ)) i :=
  ParametrixAtlas.exists_pos_le_finite _ fun _ => one_pos

end Lightlike.ManifoldDeltaTests
