import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrixDiag
import Lightlike.Spacetime.ChartAgreement
import Lightlike.Spacetime.LeviCivitaSmooth

/-!
# The first diagonal heat coefficient on a manifold is `R/6`

For a parametrix atlas on a Riemannian manifold, the glued first diagonal coefficient
`u₁(x) = Σ_i φ_i(x) u^{(i)}_1(κ_i x, κ_i x)` (`Lightlike.ParametrixAtlas.diagCoeff`) is a sixth of the scalar curvature
of the Levi-Civita connection: `u₁(x) = R(x)/6` (`Lightlike.ParametrixAtlas.diagCoeff_one`). In each chart
`u^{(i)}_1(p, p) = R_coord(p)/6` (`Lightlike.IsCoordMetric.heatCoeff_one_diag`), and the coordinate scalar curvature
is the scalar curvature of the Levi-Civita connection in every chart (`Lightlike.scalarCurvatureAt_coord`, LL-0411).
The partition of unity sums to one.

## References

* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256.
* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.98): `[A₁] = R/6`.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)

/-- **`u₁ = R/6`**: the first diagonal heat coefficient is a sixth of the scalar curvature of the Levi-Civita
connection of the metric. -/
theorem diagCoeff_one [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] (x : M) :
    A.diagCoeff 1 x = (leviCivita (NondegMetric.ofRiemannian hR)).scalarCurvatureAt
      (NondegMetric.ofRiemannian hR) x / 6 := by
  have hsum : ∑ i, A.φ i x = 1 := by
    have := A.φ.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this
  have hLC : (leviCivita (NondegMetric.ofRiemannian hR)).IsLeviCivita (NondegMetric.ofRiemannian hR) :=
    ⟨leviCivita_torsion _, leviCivita_compat _⟩
  rw [← one_mul (_ / 6), ← hsum, Finset.sum_mul, diagCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ tsupport (A.φ i)
  · have hxs := (A.subordinate i hx).1
    have hxr := lt_trans (A.norm_chart_sub_lt i hx) (A.ρ_lt_r i)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hxs), (A.isChartParametrix i).u_one_diag _ hxr]
    have hy : extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target :=
      (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).map_source hxs
    have hc := scalarCurvatureAt_coord (leviCivita (NondegMetric.ofRiemannian hR)) (A.z i)
      (NondegMetric.ofRiemannian hR) hLC hy
    rw [(extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).left_inv hxs] at hc
    rw [hc]
  · have h0 : A.φ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, zero_mul, zero_mul]

end ParametrixAtlas

end Lightlike
