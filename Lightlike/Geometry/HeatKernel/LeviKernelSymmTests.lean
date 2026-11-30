import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSymm
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: joint continuity of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.continuous_leviKernel` on the flat torus `(ℝ/ℤ)²` with an atlas of order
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
