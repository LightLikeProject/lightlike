import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelJointSmooth
import Lightlike.Geometry.HeatKernel.HeatTraceBasis
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the heat kernel of the flat torus is smooth

`Lightlike.ParametrixAtlas.contMDiffOn_leviKernel` on the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 3`: the Levi
kernel is smooth jointly in `(t, x, y)` on `(0, 1) × M × M`; and `Lightlike.ParametrixAtlas.contMDiffOn_eigenSeries`:
the eigenfunction series of the heat kernel is smooth on `(0, ∞) × M × M`. Also checked: `Lightlike.one_add_pow_le_exp` and
`Lightlike.norm_iteratedFDeriv_exp_neg_mul` on numbers.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviKernelJointSmoothTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × FlatTorus 2 × FlatTorus 2 => A.leviKernel P.1 P.2.1 P.2.2) (Ioo 0 1 ×ˢ univ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.contMDiffOn_leviKernel (by norm_num)⟩

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ (ι : Type) (lam : ι → ℝ) (φ : ι → C(FlatTorus 2, ℂ)),
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × FlatTorus 2 × FlatTorus 2 => ParametrixAtlas.eigenSeries lam φ P.1 P.2.1 P.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  have := (NondegMetric.ofRiemannian (flatRiemannian 2)).isFiniteMeasure_volumeMeasure
  obtain ⟨ι, b, lam, hlam0, hPt, hφ, htr, hfin⟩ := A.exists_heat_eigenbasis (by norm_num)
  have := countable_of_finite_sublevel lam hfin
  choose φ hbφ _ using hφ
  refine ⟨A, ι, lam, φ, A.contMDiffOn_eigenSeries (by norm_num) b lam hlam0 hPt φ hbφ fun c hc => ?_⟩
  have h' : min c (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hc (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine (htr _ h').summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun i => Real.exp_le_exp.2 ?_
  have := hlam0 i; have := min_le_left c (1 / 2); nlinarith

/-- `(1 + 2)² ≤ max(1, 2)² e²`. -/
example : (1 + (2 : ℝ)) ^ 2 ≤ max 1 ((2 : ℕ) / (1 : ℝ)) ^ 2 * Real.exp (1 * 2) :=
  one_add_pow_le_exp (by norm_num) (by norm_num) 2

/-- `‖D¹ e^{-3t}‖ = 3 e^{-3t}`. -/
example (t : ℝ) : ‖iteratedFDeriv ℝ 1 (fun t : ℝ => Real.exp (-t * 3)) t‖ = 3 * Real.exp (-t * 3) := by
  rw [norm_iteratedFDeriv_exp_neg_mul]; norm_num

end Lightlike.LeviKernelJointSmoothTests
