import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigenBounds
import Lightlike.Geometry.HeatKernel.HeatTraceBasis
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: bounds for the heat eigenfunctions on the flat torus

On the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 5`, every basis vector of the heat eigenbasis
(`Lightlike.ParametrixAtlas.exists_heat_eigenbasis`) has a continuous representative. Its real part solves
`S_t u = e^{-tλ} u` (`Lightlike.ParametrixAtlas.solOp_eigen_of_heatOp`), it is `C¹` with chart bounds `C e^{λ/2} ∫|u|`
(`Lightlike.ParametrixAtlas.eigen_isCBound`), and `∫ |u| ≤ (vol + 1)/2`
(`Lightlike.ParametrixAtlas.integral_abs_re_le`).
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatEigenBoundsTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 5, ∃ C : ℝ, ∃ (ι : Type) (lam : ι → ℝ), ∀ i, ∃ φ : C(FlatTorus 2, ℂ),
    A.IsCBound 1 (fun y => (φ y).re) (C * Real.exp (1 / 2 * lam i) *
      ∫ y, |(φ y).re| ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure) ∧
    ∫ y, |(φ y).re| ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure ≤
      ((NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure.real univ + 1) / 2 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 5
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, -, hC⟩ := A.eigen_isCBound 1 (by norm_num) h12
  obtain ⟨ι, b, lam, -, hPt, hφ, -, -⟩ := A.exists_heat_eigenbasis (by norm_num)
  refine ⟨A, C, ι, lam, fun i => ?_⟩
  obtain ⟨φ, hbφ, -⟩ := hφ i
  have hS := A.solOp_eigen_of_heatOp (by norm_num) (hPt i) hbφ
  refine ⟨φ, (hC (lam i) _ (Complex.continuous_re.comp φ.continuous) fun x => (hS _ h12 x).1).2,
    (ParametrixAtlas.integral_abs_re_le (b.orthonormal.1 i) hbφ).1⟩

end Lightlike.HeatEigenBoundsTests
