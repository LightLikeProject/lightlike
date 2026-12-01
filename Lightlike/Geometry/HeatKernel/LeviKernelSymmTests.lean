import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSymm
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: joint continuity of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.continuous_leviKernel` and `leviKernel_symm` on the flat torus `(ℝ/ℤ)²`, order
`N = 3`, at `t = 1`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.LeviKernelSymmTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    Continuous (fun p : FlatTorus 2 × FlatTorus 2 => A.leviKernel 1 p.1 p.2) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.continuous_leviKernel (by norm_num) ⟨one_pos, le_rfl⟩⟩

end Lightlike.LeviKernelSymmTests

namespace Lightlike.LeviKernelSymmTests2

open Lightlike.FlatTorus

/-- Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_symm` on the flat torus at `t = 1/2`. -/
example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    A.leviKernel (1 / 2) x y = A.leviKernel (1 / 2) y x := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.leviKernel_symm (by norm_num) ⟨by norm_num, by norm_num⟩ x y⟩

end Lightlike.LeviKernelSymmTests2
