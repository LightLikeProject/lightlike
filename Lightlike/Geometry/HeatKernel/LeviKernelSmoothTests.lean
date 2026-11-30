import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmooth
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Levi kernel is smooth in the first variable

Non-vacuity of `Lightlike.ParametrixAtlas.contMDiff_leviKernel_fst` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 3`, at `t = 1/2`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviKernelSmoothTests

open Lightlike.FlatTorus

example (y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (fun x => A.leviKernel (1 / 2) x y) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.contMDiff_leviKernel_fst (by norm_num) ⟨by norm_num, by norm_num⟩ y⟩

end Lightlike.LeviKernelSmoothTests
