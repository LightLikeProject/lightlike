import Mathlib
import Lightlike.Geometry.HeatKernel.LeviRegularity
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: regularity of the Levi series in the first variable

Non-vacuity of `Lightlike.ParametrixAtlas.levi_series_regular` on the flat torus `(ℝ/ℤ)²` (`n = 2`) with an atlas of
order `N = 3 ≥ n/2 + 2`, at derivative order `ℓ = 2` (the order the heat equation needs), and of the slice formula
`Lightlike.iteratedFDeriv_slice_eq` for the projection `(a, b) ↦ a`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviRegularityTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : FlatTorus 2,
    ∀ i : A.ι,
      ContDiffOn ℝ (2 : ℕ) (fun a => levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure
        A.heatErr t ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a) y)
        (Metric.ball (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      ∀ m ≤ 2, ∀ a ∈ Metric.ball (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (fun a => levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure
          A.heatErr t ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm a) y) a‖ ≤ C := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.levi_series_regular 2 (by norm_num)⟩

example (a b : ℝ) (m : ℕ) : iteratedFDeriv ℝ m (fun a' : ℝ => (fun z : ℝ × ℝ => z.1) (a', b)) a =
    (iteratedFDeriv ℝ m (fun z : ℝ × ℝ => z.1) (a, b)).compContinuousLinearMap
      fun _ => ContinuousLinearMap.inl ℝ ℝ ℝ :=
  iteratedFDeriv_slice_eq (f := fun z : ℝ × ℝ => z.1) (k := ∞) isOpen_univ contDiffOn_fst (mem_univ (a, b))
    (by exact_mod_cast le_top)

end Lightlike.LeviRegularityTests
