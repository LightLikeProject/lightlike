import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmall
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the small-time expansion of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_diag` on the flat torus `(ℝ/ℤ)²` at order `N = 1 ≥ n/2`, and of
`Lightlike.abs_levi_series_le_rpow` for the constant remainder `R = 1` on a one-point space (`α = 0`).
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviKernelSmallTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : FlatTorus 2,
    |A.leviKernel t x x - (4 * Real.pi * t) ^ (-((2 : ℕ) : ℝ) / 2) *
      ∑ k ∈ Finset.range (1 + 1), t ^ k * A.diagCoeff k x| ≤ C * t ^ (((1 : ℕ) : ℝ) - (2 : ℕ) / 2 + 1) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 1
  exact ⟨A, A.leviKernel_diag (by norm_num)⟩

example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |levi_series (Measure.dirac ()) (fun _ _ _ => (1 : ℝ)) t () ()| ≤
      1 * Real.exp (1 * (Measure.dirac ()).real univ) * t ^ (0 : ℝ) :=
  abs_levi_series_le_rpow zero_le_one le_rfl (fun _ _ _ _ => by simp) t ht () ()

end Lightlike.LeviKernelSmallTests
