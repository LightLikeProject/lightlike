import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelLaplacian
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Laplacian of Levi's correction term

Non-vacuity of `Lightlike.ParametrixAtlas.laplaceBeltrami_levi_conv_kernel` on the flat torus `(ℝ/ℤ)²` (`n = 2`) with
an atlas of order `N = 3 ≥ n/2 + 2`, at `t = 1`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.DuhamelLaplacianTests

open Lightlike.FlatTorus

example (y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) 2 (fun x => levi_conv (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure
      A.kernel (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr) 1 x y) ∧
    ∀ x : FlatTorus 2, (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x => levi_conv
        (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr) 1 x y) x =
      ∫ s in Ioo 0 1, (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami
        (A.kernelOp (1 - s) fun z =>
          levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr s z y) x := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨C, hC⟩ := A.laplaceBeltrami_levi_conv_kernel (by norm_num)
  exact ⟨A, (hC y 1 ⟨one_pos, le_rfl⟩).1, (hC y 1 ⟨one_pos, le_rfl⟩).2.2.1⟩

end Lightlike.DuhamelLaplacianTests
