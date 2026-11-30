import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorPartial
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: derivatives of the heat error in the first variable

Non-vacuity of `Lightlike.ParametrixAtlas.heatErr_partial_le` on the flat torus `(ℝ/ℤ)²` at every order `N` and every
`ℓ`, and of the slice bound `Lightlike.norm_iteratedFDeriv_slice_le` for the projection `(a, b) ↦ a` on `ℝ²`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldHeatErrorPartialTests

open Lightlike.FlatTorus

example (N ℓ : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ i : A.ι, ∀ y : FlatTorus 2,
      ∀ a ∈ Metric.closedBall (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ∃ V : Set (Fin 2 → ℝ), IsOpen V ∧ a ∈ V ∧
          ContDiffOn ℝ ∞ (fun a' => A.heatErr t ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a') y) V ∧
          ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (fun a' => A.heatErr t ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a') y) a‖ ≤
            C * t ^ ((N : ℝ) - (2 : ℕ) / 2 - ℓ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.heatErr_partial_le ℓ⟩

example (a b : ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun a' : ℝ => (fun z : ℝ × ℝ => z.1) (a', b)) a‖ ≤
      ‖iteratedFDeriv ℝ m (fun z : ℝ × ℝ => z.1) (a, b)‖ :=
  norm_iteratedFDeriv_slice_le (f := fun z : ℝ × ℝ => z.1) (k := ∞) isOpen_univ contDiffOn_fst (mem_univ (a, b))
    (by exact_mod_cast le_top)

end Lightlike.ManifoldHeatErrorPartialTests
