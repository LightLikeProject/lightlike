import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorCont
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: continuity of the heat error and the Levi series on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.continuousOn_heatErr` and `Lightlike.ParametrixAtlas.levi_heatErr` on the
flat torus `(ℝ/ℤ)²` with an atlas of order `N = 1 ≥ n/2`.
-/

open Set Manifold
noncomputable section
namespace Lightlike.ManifoldHeatErrorContTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    ContinuousOn (fun p : ℝ × FlatTorus 2 × FlatTorus 2 => A.heatErr p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.continuousOn_heatErr⟩

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : FlatTorus 2,
    levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr t x y = A.heatErr t x y -
      levi_conv (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr
        (levi_series (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure A.heatErr) t x y := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 1
  exact ⟨A, (A.levi_heatErr (by norm_num)).2.2⟩

end Lightlike.ManifoldHeatErrorContTests
