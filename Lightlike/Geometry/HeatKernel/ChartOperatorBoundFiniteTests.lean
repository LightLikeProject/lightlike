import Mathlib
import Lightlike.Geometry.HeatKernel.ChartOperatorBoundFinite
import Lightlike.Geometry.HeatKernel.ChartOperatorBoundTests

/-!
# Tests: the chart operator bound for finitely differentiable functions

Non-vacuity of `Lightlike.IsChartParametrix.exists_operator_bound_of_le` for the flat metric of the line at every order
`N` and every `ℓ`, and a check of `Lightlike.norm_iteratedFDeriv_mul_le_of_bounds_of_le` on constant functions.
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.ChartOperatorBoundFiniteTests

open Lightlike.LaplaceBeltramiTests Lightlike.ChartParametrixTests

example (N ℓ : ℕ) : ∃ H : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ, ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    ContDiff ℝ ℓ (fun w => ∫ p, H t p w * (0 : ℝ)) ∧
      ∀ w, ‖iteratedFDeriv ℝ ℓ (fun w => ∫ p, H t p w * (0 : ℝ)) w‖ ≤ C * 0 := by
  obtain ⟨r, u, H, Ω, θ, σ, V, h⟩ := exists_isChartParametrix isRiemMetric_gLine (mem_univ 0) N
  obtain ⟨ρ, -, -, hb⟩ := h.exists_operator_bound_of_le isCoordMetric_gLine
  obtain ⟨C, -, hC⟩ := hb ℓ
  exact ⟨H, C, fun t ht => hC t ht (fun _ => 0) contDiff_const (fun _ _ => rfl) 0 fun i _ p => by
    rw [iteratedFDeriv_fun_zero]; simp⟩

example (ℓ : ℕ) (x : Fin 1 → ℝ) : ∀ m ≤ ℓ,
    ‖iteratedFDeriv ℝ m (fun y : Fin 1 → ℝ => (fun _ => (1 : ℝ)) y * (fun _ => (1 : ℝ)) y) x‖ ≤ 2 ^ ℓ * 1 * 1 :=
  norm_iteratedFDeriv_mul_le_of_bounds_of_le contDiff_const contDiff_const x
    (fun m _ => by rcases m with _ | m <;> simp [iteratedFDeriv_const_of_ne])
    (fun m _ => by rcases m with _ | m <;> simp [iteratedFDeriv_const_of_ne])

end Lightlike.ChartOperatorBoundFiniteTests
