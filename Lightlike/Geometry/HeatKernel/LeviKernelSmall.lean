import Mathlib
import Lightlike.Geometry.HeatKernel.LeviHeatEquation
import Lightlike.Geometry.HeatKernel.ManifoldParametrixDiag

/-!
# Levi's correction is small for small times

The Volterra series of a remainder `|R(τ)| ≤ a τ^α` satisfies `|Φ(t)| ≤ a e^{a μ(X)} t^α` on `(0, 1]`
(`Lightlike.abs_levi_series_le_rpow`). For the heat error of the manifold parametrix (`α = N − n/2`) Levi's correction
term is therefore `|(H # Φ)(t, x, y)| ≤ C t^{N − n/2 + 1}` (`Lightlike.ParametrixAtlas.abs_levi_conv_kernel_le`): the
Levi kernel `K = H − H # Φ` has the same small-time expansion as the parametrix up to order `t^{N + 1 − n/2}`. So
on the diagonal `K(t, x, x) = (4πt)^{-n/2} Σ_{k ≤ N} tᵏ u_k(x) + O(t^{N − n/2 + 1})`
(`Lightlike.ParametrixAtlas.leviKernel_diag`), and `K` inherits the delta property of `H`
(`Lightlike.ParametrixAtlas.leviKernel_delta`). Liu Bo, *Note on Global Analysis on Manifolds*, Thm 3.2.6, p. 116
(read).
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral Nat
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Series

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The Volterra series is `O(t^α)`**: `|Φ(t)| ≤ a e^{a μ(X)} t^α` on `(0, 1]` for `|R(τ)| ≤ a τ^α`. -/
theorem abs_levi_series_le_rpow [IsFiniteMeasure μ] {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, |levi_series μ R t x y| ≤ a * Real.exp (a * μ.real univ) * t ^ α := by
  intro t ht x y
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le _
  have hb : ∀ k : ℕ, ‖(-1 : ℝ) ^ k * levi_iter μ R k t x y‖ ≤ a ^ (k + 1) * V ^ k / k ! * t ^ α := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (abs_levi_iter_le μ ha hα hR k t ht x y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by
      have : (0 : ℝ) ≤ (k : ℝ) * α + k := by positivity
      push_cast; nlinarith)
  have hsum : Summable fun k : ℕ => a ^ (k + 1) * V ^ k / k ! * t ^ α :=
    (summable_levi_bound a V).mul_right _
  have hs := hsum.of_norm_bounded hb
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hb hsum).trans (le_of_eq ?_))
  rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun k => by rw [mul_pow]; ring

end Series

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **Levi's correction is `O(t^{N − n/2 + 1})`**: `|(H # Φ)(t, x, y)| ≤ C t^{N − n/2 + 1}` on `(0, 1]`, for
`N ≥ n/2`. -/
theorem abs_levi_conv_kernel_le [CompactSpace M] (hN : (n : ℝ) / 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      |levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y| ≤
          C * t ^ ((N : ℝ) - n / 2 + 1) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  obtain ⟨Ca, hCa0, hCa⟩ := A.abs_heatErr_le
  set α := (N : ℝ) - n / 2 with hαdef
  have hα : 0 ≤ α := by linarith
  have hΦb := abs_levi_series_le_rpow (μ := μ) hCa0 hα hCa
  set a' := Ca * Real.exp (Ca * μ.real univ) with ha'
  have ha'0 : 0 ≤ a' := by positivity
  obtain ⟨C0, hC0⟩ := A.integral_abs_kernel_right_le
  set C1 := max C0 0 with hC1def
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hC1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M, ∫ y, |A.kernel t x y| ∂μ ≤ C1 := fun t ht x =>
    (hC0 t ht x).trans (le_max_left _ _)
  refine ⟨C1 * a', mul_nonneg hC10 ha'0, fun t ht x y => ?_⟩
  have ht0 : 0 < t := ht.1
  -- the inner integral
  have hin : ∀ s ∈ Ioo 0 t, |∫ z, A.kernel (t - s) x z * Φ s z y ∂μ| ≤ C1 * a' * s ^ α := by
    intro s hs
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hkc : Continuous fun z => A.kernel (t - s) x z :=
      continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
        (f := fun z : M => ((t - s, x, z) : ℝ × M × M))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun _ _ => ⟨hts.1, mem_univ _⟩)
    have hki : Integrable (fun z => |A.kernel (t - s) x z|) μ :=
      hkc.abs.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |A.kernel (t - s) x z * Φ s z y| ∂μ ≤ ∫ z, |A.kernel (t - s) x z| * (a' * s ^ α) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) (hki.mul_const _)
            (Eventually.of_forall fun z => ?_)
          show |A.kernel (t - s) x z * Φ s z y| ≤ |A.kernel (t - s) x z| * (a' * s ^ α)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦb s hs1 z y) (abs_nonneg _)
      _ = (∫ z, |A.kernel (t - s) x z| ∂μ) * (a' * s ^ α) := integral_mul_const _ _
      _ ≤ C1 * (a' * s ^ α) := mul_le_mul_of_nonneg_right (hC1 (t - s) hts x)
          (mul_nonneg ha'0 (Real.rpow_nonneg hs.1.le _))
      _ = C1 * a' * s ^ α := by ring
  have hint : IntervalIntegrable (fun s => C1 * a' * s ^ α) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)).const_mul _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht0.le
    (f := fun s => ∫ z, A.kernel (t - s) x z * Φ s z y ∂μ) (g := fun s => C1 * a' * s ^ α)
    ((ae_ne_real t).mono fun s hst hs => by
      rw [Real.norm_eq_abs]; exact hin s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩) hint
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α)),
    Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
  have hpos : (1 : ℝ) ≤ α + 1 := by linarith
  have htp : 0 ≤ t ^ (α + 1) := Real.rpow_nonneg ht0.le _
  calc C1 * a' * (t ^ (α + 1) / (α + 1)) ≤ C1 * a' * (t ^ (α + 1) / 1) := by
        gcongr
    _ = C1 * a' * t ^ (α + 1) := by rw [div_one]

/-- **The diagonal of the Levi kernel**: for `N ≥ n/2` and `t ∈ (0, 1]`,
`|K(t, x, x) − (4πt)^{-n/2} Σ_{k ≤ N} tᵏ u_k(x)| ≤ C t^{N − n/2 + 1}`. -/
theorem leviKernel_diag [CompactSpace M] (hN : (n : ℝ) / 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M,
      |A.leviKernel t x x - (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        ∑ k ∈ Finset.range (N + 1), t ^ k * A.diagCoeff k x| ≤ C * t ^ ((N : ℝ) - n / 2 + 1) := by
  obtain ⟨C, hC0, hC⟩ := A.abs_levi_conv_kernel_le hN
  refine ⟨C, hC0, fun t ht x => ?_⟩
  rw [leviKernel, A.kernel_diag ht.1 x]
  rw [show ∀ a b : ℝ, a - b - a = -b from fun a b => by ring, abs_neg]
  exact hC t ht x x

end ParametrixAtlas

end Lightlike
