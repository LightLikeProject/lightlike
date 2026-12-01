import Mathlib
import Lightlike.Geometry.HeatKernel.HeatCoeffOneDiagValue
import Lightlike.Geodesic.Tests

/-!
# Tests: `u₁(x, x) = R(x)/6`

`Lightlike.IsCoordMetric.exists_heatCoeffs_one_diag` for the flat metric on `ℝ²`. The coefficient `u₁` at the diagonal
is `R/6`, and the flat scalar curvature vanishes, so `u₁(x, x) = 0`. This is the free heat kernel, whose only
coefficient is `u₀ = 1`.
-/

open Set
noncomputable section
namespace Lightlike.HeatCoeffOneDiagValueTests

example (x : Fin 2 → ℝ) : ∃ (Ω : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (u : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ),
    (x, x) ∈ Ω ∧ u 1 (x, x) = 0 := by
  obtain ⟨Ω, σ, u, -, hx, -, -, -, -, h1, -⟩ :=
    (Geodesic.Tests.isCoordMetric_flat 2).exists_heatCoeffs_one_diag (mem_univ x)
  refine ⟨Ω, u, hx, ?_⟩
  have h := (h1 x hx).2.2
  rw [h]
  have : scalarCurvature (fun _ : Fin 2 → ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 := by
    have hc : ∀ k i j, christoffel (fun _ : Fin 2 → ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k i j = fun _ => 0 :=
      fun k i j => funext fun y => by simp [christoffel, pd_const]
    simp [scalarCurvature, ricci, riemann, hc, pd_const]
  rw [this]; norm_num

end Lightlike.HeatCoeffOneDiagValueTests
