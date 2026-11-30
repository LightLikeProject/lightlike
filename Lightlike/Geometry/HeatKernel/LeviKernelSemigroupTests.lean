import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSemigroup
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the semigroup property of the Levi kernel

Non-vacuity of `Lightlike.ParametrixAtlas.leviKernel_semigroup` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 3`, at `t = s = 1/4`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.LeviKernelSemigroupTests

open Lightlike.FlatTorus

example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    A.leviKernel (1 / 4 + 1 / 4) x y =
      ∫ z, A.leviKernel (1 / 4) x z * A.leviKernel (1 / 4) z y
        ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.leviKernel_semigroup (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y⟩

end Lightlike.LeviKernelSemigroupTests
