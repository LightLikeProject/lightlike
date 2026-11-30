import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrix

/-!
# The diagonal of the manifold parametrix

On the diagonal the manifold parametrix is `H(t, x, x) = (4πt)^{-n/2} Σ_{k ≤ N} tᵏ u_k(x)`
(`Lightlike.ParametrixAtlas.kernel_diag`) with the coefficients `u_k(x) = Σ_i φ_i(x) u^{(i)}_k(κ_i x, κ_i x)` glued
from the chart coefficients (`Lightlike.ParametrixAtlas.diagCoeff`). They are continuous (`continuous_diagCoeff`) and
`u_0 = 1` (`diagCoeff_zero`).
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

open scoped Classical in
/-- **The diagonal coefficients on `M`**: `u_k(x) = Σ_i φ_i(x) u^{(i)}_k(κ_i x, κ_i x)`. -/
def diagCoeff (k : ℕ) (x : M) : ℝ :=
  ∑ i, A.φ i x * (if x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source then
    A.u i k (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x, extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x) else 0)

/-- The chart point of a point of the support of `φ_i` is in the chart ball of radius `ρ_i`. -/
theorem norm_chart_sub_lt (i : A.ι) {x : M} (hx : x ∈ tsupport (A.φ i)) :
    ‖extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ < A.ρ i := by
  have := (A.subordinate i hx).2
  rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this

/-- **The diagonal of the manifold parametrix**: `H(t, x, x) = (4πt)^{-n/2} Σ_{k ≤ N} tᵏ u_k(x)`. -/
theorem kernel_diag {t : ℝ} (ht : 0 < t) (x : M) :
    A.kernel t x x = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∑ k ∈ Finset.range (N + 1), t ^ k * A.diagCoeff k x := by
  simp only [kernel, diagCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ tsupport (A.φ i)
  · have hxs := (A.subordinate i hx).1
    have hxr := lt_trans (A.norm_chart_sub_lt i hx) (A.ρ_lt_r i)
    simp only [term, ite_eq_left_of_eq_true _ _ (eq_true hxs)]
    rw [(A.isChartParametrix i).diag_eq t ht _ hxr, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have h0 : A.φ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [term, h0, zero_mul, mul_zero, ite_self, Finset.sum_const_zero]

/-- **`u₀ = 1`**. -/
theorem diagCoeff_zero (x : M) : A.diagCoeff 0 x = 1 := by
  have hsum : ∑ i, A.φ i x = 1 := by
    have := A.φ.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [← hsum, diagCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ tsupport (A.φ i)
  · have hxs := (A.subordinate i hx).1
    have hxr := lt_trans (A.norm_chart_sub_lt i hx) (A.ρ_lt_r i)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hxs), (A.isChartParametrix i).u_zero_diag _ hxr, mul_one]
  · have h0 : A.φ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, zero_mul]

/-- **The diagonal coefficients are continuous.** -/
theorem continuous_diagCoeff (k : ℕ) : Continuous (A.diagCoeff k) := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  by_cases hx : x ∈ tsupport (A.φ i)
  · have hxs := (A.subordinate i hx).1
    have hxr := lt_trans (A.norm_chart_sub_lt i hx) (A.ρ_lt_r i)
    have h := A.isChartParametrix i
    have hΩ : (κ x, κ x) ∈ A.Ω i := h.mem_of_lt _ _ hxr (by simpa using h.r_pos)
    have hev : (fun x' => A.φ i x' * (if x' ∈ κ.source then A.u i k (κ x', κ x') else 0)) =ᶠ[𝓝 x]
        fun x' => A.φ i x' * A.u i k (κ x', κ x') :=
      Filter.eventually_of_mem ((isOpen_extChartAt_source (A.z i)).mem_nhds hxs) fun x' hx' => by
        simp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (show x' ∈ κ.source from hx'))]
    refine ContinuousAt.congr ?_ hev.symm
    have hκc : ContinuousAt κ x := continuousAt_extChartAt' hxs
    exact (A.φ i).contMDiff.continuous.continuousAt.mul
      (ContinuousAt.comp (g := A.u i k) (f := fun x' => (κ x', κ x'))
        ((h.u_smooth k).continuousOn.continuousAt (h.isOpen.mem_nhds hΩ)) (hκc.prodMk hκc))
  · have h0 : ∀ᶠ x' in 𝓝 x, A.φ i x' = 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun x' hx' => by simp only; rw [hx', zero_mul])

end ParametrixAtlas

end Lightlike
