import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorDeriv
import Lightlike.Geometry.FlatTorusRiemannian
import Lightlike.Geometry.HeatKernel.ChartParametrixTests

/-!
# Tests: derivative bounds of the heat error of the manifold parametrix

Non-vacuity of `Lightlike.ParametrixAtlas.heatErr_deriv_le` on the flat torus `(ℝ/ℤ)²` at every order `N` and every
derivative order `ℓ`, and of `Lightlike.IsChartParametrix.contDiffOn_heatError` for the flat chart metric of the line.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldHeatErrorDerivTests

open Lightlike.FlatTorus Lightlike.LaplaceBeltramiTests Lightlike.ChartParametrixTests

example (N ℓ : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ i i' : A.ι, ∀ m ≤ ℓ,
      ∀ a ∈ Metric.closedBall (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i) (A.z i)) (A.ρ i),
      ∀ b ∈ Metric.closedBall (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i') (A.z i')) (A.ρ i'),
        ‖iteratedFDeriv ℝ m (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          A.heatErr t ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm z.1)
            ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i')).symm z.2)) (a, b)‖ ≤
          C * t ^ ((N : ℝ) - (2 : ℕ) / 2 - ℓ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.heatErr_deriv_le ℓ⟩

example (N : ℕ) : ∃ H : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ, ∃ r > 0, ContDiffOn ℝ ∞
    (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => deriv (fun s => H s q.1 q.2) 1 + coordLaplacian gLine (H 1 q.1) q.2)
    {q | ‖q.1 - 0‖ < r} := by
  obtain ⟨r, u, H, Ω, θ, σ, V, h⟩ := exists_isChartParametrix isRiemMetric_gLine (mem_univ 0) N
  exact ⟨H, r, h.r_pos, h.contDiffOn_heatError isCoordMetric_gLine one_pos⟩

end Lightlike.ManifoldHeatErrorDerivTests
