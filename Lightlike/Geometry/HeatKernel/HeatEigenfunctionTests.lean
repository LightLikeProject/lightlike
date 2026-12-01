import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigenfunction
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: eigenfunctions of the Laplacian on the flat torus from the heat operator

Non-vacuity of `Lightlike.ParametrixAtlas.heatOp_eigenfunction` and `Lightlike.ParametrixAtlas.heatOp_injective` on
the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 3`. `P_{1/2}` has an orthonormal eigenbasis
(`Lightlike.ParametrixAtlas.heatOp_props` and the compact self-adjoint spectral theorem), and each basis vector is a
non-zero eigenvector, so the hypotheses are met.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatEigenfunctionTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∃ (ι : Type) (b : HilbertBasis ι ℂ
    (Lp ℂ 2 (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure)) (mu : ι → ℝ),
    ∀ i, A.heatOp (1 / 2) (b i) = (mu i : ℂ) • b i ∧ ∃ lam : ℝ, 0 ≤ lam ∧ mu i = Real.exp (-lam / 2) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  have := (NondegMetric.ofRiemannian (flatRiemannian 2)).isFiniteMeasure_volumeMeasure
  obtain ⟨ι, b, mu, hb⟩ := OperatorAlgebras.exists_hilbertBasis_eigenvectors_kernelOp
    (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure (A.heatKerC (1 / 2))
    (A.heatKerC_symm (by norm_num) ⟨by norm_num, by norm_num⟩)
  refine ⟨A, ι, b, mu, fun i => ⟨hb i, ?_⟩⟩
  have hb0 : b i ≠ 0 := fun h => by simpa [h] using b.orthonormal.1 i
  obtain ⟨lam, hlam, hmu, -⟩ := A.heatOp_eigenfunction (by norm_num) (hb i) hb0
  exact ⟨lam, hlam, hmu⟩

end Lightlike.HeatEigenfunctionTests
