import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelFTC
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: Duhamel's formula in time

Non-vacuity of `Lightlike.ParametrixAtlas.levi_conv_kernel_sub` on the flat torus `(ℝ/ℤ)²` with an atlas of order
`N = 3 ≥ n/2 + 2`, between `t₁ = 1/2` and `t₂ = 1`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.DuhamelFTCTests

open Lightlike.FlatTorus

example (x y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    levi_conv (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr) 1 x y -
      levi_conv (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr) (1 / 2) x y =
      ∫ t in (1 / 2 : ℝ)..1, (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure
        A.heatErr t x y + ∫ s in Ioo 0 t, A.dK x y (t - s) s) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.levi_conv_kernel_sub (by norm_num) x y (by norm_num) (by norm_num) le_rfl⟩

end Lightlike.DuhamelFTCTests
