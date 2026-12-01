import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmall
import Lightlike.Geometry.HeatKernel.LeviKernelSymm
import Lightlike.Geometry.HeatTraceExpansion.Defs

/-!
# The small-time expansion of `∫ K(t, x, x)`

For a parametrix atlas of order `N ≥ n/2 + 2` on a compact Riemannian manifold, the diagonal expansion
`K(t, x, x) = (4πt)^{-n/2} ∑_{k ≤ N} t^k u_k(x, x) + O(t^{N - n/2 + 1})`, uniform in `x`
(`ParametrixAtlas.leviKernel_diag`), integrates to the heat expansion
`∫_M K(t, x, x) dvol_g = ∑_{k ≤ N} a_k t^{k - n/2} + O(t^{N + 1 - n/2})` with
`a_k = (4π)^{-n/2} ∫_M u_k(x, x) dvol_g` (`Lightlike.ParametrixAtlas.hasHeatExpansion_integral_leviKernel`).
Here `a_0 = (4π)^{-n/2} vol_g(M)`, because `u_0(x, x) = 1` (`ParametrixAtlas.diagCoeff_zero`).

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 and (3.2.16) (the diagonal expansion of the heat
  kernel).
* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256 (the expansion of the heat trace).
-/

open Set Filter MeasureTheory Manifold Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- The heat-trace coefficients `a_k = (4π)^{-n/2} ∫_M u_k(x, x) dvol_g` of a parametrix atlas. -/
def traceCoeff (k : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, A.diagCoeff k x ∂(NondegMetric.ofRiemannian hR).volumeMeasure

omit [BorelSpace M] [CompactSpace M] in
/-- `a_0 = (4π)^{-n/2} vol_g(M)`. -/
theorem traceCoeff_zero :
    A.traceCoeff 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ := by
  simp [traceCoeff, diagCoeff_zero]

/-- **The small-time expansion of `∫ K(t, x, x)`** to order `N + 1`, with the coefficients
`a_k = (4π)^{-n/2} ∫ u_k(x, x) dvol_g`. -/
theorem hasHeatExpansion_integral_leviKernel (hN : (n : ℝ) / 2 + 2 ≤ N) :
    Geometry.HeatTraceExpansion.HasHeatExpansion
      (fun t => ∫ x, A.leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) n A.traceCoeff (N + 1) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨C, hC0, hC⟩ := A.leviKernel_diag hN'
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  unfold Geometry.HeatTraceExpansion.HasHeatExpansion
  rw [isBigO_iff]
  refine ⟨C * μ.real univ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hKc : Continuous fun x => A.leviKernel t x x :=
    (A.continuous_leviKernel hN ht1).comp (continuous_id.prodMk continuous_id)
  set P : M → ℝ := fun x => (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    ∑ k ∈ Finset.range (N + 1), t ^ k * A.diagCoeff k x with hP
  have hPc : Continuous P := continuous_const.mul
    (continuous_finsetSum _ fun k _ => continuous_const.mul (A.continuous_diagCoeff k))
  have hsum : ∑ k ∈ Finset.range (N + 1), A.traceCoeff k * t ^ ((k : ℝ) - n / 2) = ∫ x, P x ∂μ := by
    rw [hP, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _
      (f := fun k x => t ^ k * A.diagCoeff k x)
      (fun k _ => hcpt (continuous_const.mul (A.continuous_diagCoeff k))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, traceCoeff, Real.mul_rpow (by positivity) ht.1.le,
      Real.rpow_sub ht.1, Real.rpow_natCast, show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring,
      Real.rpow_neg ht.1.le]
    ring
  rw [hsum, ← integral_sub (hcpt hKc) (hcpt hPc)]
  have hpos : 0 < t ^ (((N + 1 : ℕ) : ℝ) - n / 2) := Real.rpow_pos_of_pos ht.1 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  calc |∫ x, (A.leviKernel t x x - P x) ∂μ| ≤ ∫ x, |A.leviKernel t x x - P x| ∂μ :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _x, C * t ^ ((N : ℝ) - n / 2 + 1) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
          (Eventually.of_forall fun x => hC t ht1 x)
    _ = C * μ.real univ * t ^ (((N + 1 : ℕ) : ℝ) - n / 2) := by
        rw [MeasureTheory.integral_const, smul_eq_mul]; push_cast; ring_nf

end ParametrixAtlas

end Lightlike
