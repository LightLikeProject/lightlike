import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelUnique
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Levi kernel does not depend on the parametrix

Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_unique` on the flat torus `(ℝ/ℤ)²` for two atlases of
different orders `N = 3` and `N' = 4` (both `≥ n/2 + 2`), at `t = 1/2`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.LeviKernelUniqueTests

open Lightlike.FlatTorus

example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ A' : ParametrixAtlas (flatRiemannian 2) 4,
    A.leviKernel (1 / 2) x y = A'.leviKernel (1 / 2) x y := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨A'⟩ := exists_parametrixAtlas (flatRiemannian 2) 4
  exact ⟨A, A', A.leviKernel_unique A' (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ x y⟩

end Lightlike.LeviKernelUniqueTests
