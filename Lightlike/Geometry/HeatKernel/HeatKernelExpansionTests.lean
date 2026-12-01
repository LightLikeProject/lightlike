import Mathlib
import Lightlike.Geometry.HeatKernel.HeatKernelExpansion
import Lightlike.Geometry.HeatKernel.HeatTraceBasis
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the eigenfunction expansion of the heat kernel on the flat torus

`Lightlike.ParametrixAtlas.leviKernel_hasSum` on the flat torus `(ℝ/ℤ)²`, with the eigenbasis of
`Lightlike.ParametrixAtlas.exists_heat_eigenbasis` (atlas of order `3`): at `t = 1/2`, the Levi kernel is the sum of its
eigenfunction expansion.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatKernelExpansionTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ (ι : Type) (lam : ι → ℝ) (φ : ι → C(FlatTorus 2, ℂ)),
    ∀ x y, HasSum (fun i => Real.exp (-(1 / 2) * lam i) * ((φ i x).re * (φ i y).re + (φ i x).im * (φ i y).im))
      (A.leviKernel (1 / 2) x y) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨ι, b, lam, -, hPt, hφ, htr, hfin⟩ := A.exists_heat_eigenbasis (by norm_num)
  have := countable_of_finite_sublevel lam hfin
  choose φ hbφ _ using hφ
  exact ⟨A, ι, lam, φ, A.leviKernel_hasSum (by norm_num) b lam hPt φ hbφ (fun t ht => (htr t ht).summable) _
    ⟨by norm_num, by norm_num⟩⟩

end Lightlike.HeatKernelExpansionTests
