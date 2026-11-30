import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmall

/-!
# The initial condition of the Levi kernel

Levi's correction `y ↦ (H # Φ)(t, x, y)` is continuous (`Lightlike.ParametrixAtlas.continuous_levi_conv_kernel_snd`)
and `O(t^{N − n/2 + 1})` (`Lightlike.ParametrixAtlas.abs_levi_conv_kernel_le`), so the Levi kernel `K = H − H # Φ`
inherits the delta property of the parametrix: `∫ K(t, x, y) f(y) dvol(y) → f(x)` uniformly in `x` as `t → 0⁺`, for `f`
continuous (`Lightlike.ParametrixAtlas.leviKernel_delta`). With `Lightlike.ParametrixAtlas.levi_kernel_heat` this makes
`K` a fundamental solution of the heat equation (Liu Bo, *Note on Global Analysis on Manifolds*, Thm 3.2.6, p. 116,
read).
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **Levi's correction is continuous in the second variable.** -/
theorem continuous_levi_conv_kernel_snd [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (x : M) :
    Continuous (fun y => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨C0, hC0⟩ := A.integral_abs_kernel_right_le
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hkc : ∀ s ∈ Ioo 0 t, Continuous fun z => A.kernel (t - s) x z := fun s hs =>
    continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
      (f := fun z : M => ((t - s, x, z) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _ _ => ⟨(hts s hs).1, mem_univ _⟩)
  have hki : ∀ s ∈ Ioo 0 t, Integrable (fun z => |A.kernel (t - s) x z|) μ := fun s hs =>
    (hkc s hs).abs.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _)
      (subset_univ _))
  have hrep : ∀ y, levi_conv μ A.kernel Φ t x y = ∫ s in Ioo 0 t, ∫ z, A.kernel (t - s) x z * Φ s z y ∂μ :=
    fun y => by rw [levi_conv, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hfun : (fun y => levi_conv μ A.kernel Φ t x y) =
      fun y => ∫ s in Ioo 0 t, ∫ z, A.kernel (t - s) x z * Φ s z y ∂μ := funext hrep
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ => max C0 0 * BΦ) (fun y => ?_) (fun y => ?_)
    (integrableOn_const (by simp)) ?_
  · -- measurability in `s`
    obtain ⟨Ck, hCk⟩ := A.kΦ_cont_bound hN x y
    refine ((hCk t ht).1.aestronglyMeasurable measurableSet_Ioo).congr ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    simp only [kΦ, ite_eq_left_of_eq_true _ _ (eq_true hs.2), kernelOp]
    rfl
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    rw [Real.norm_eq_abs]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |A.kernel (t - s) x z * Φ s z y| ∂μ ≤ ∫ z, |A.kernel (t - s) x z| * BΦ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) ((hki s hs).mul_const _)
            (Eventually.of_forall fun z => ?_)
          show |A.kernel (t - s) x z * Φ s z y| ≤ |A.kernel (t - s) x z| * BΦ
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦb s (hs1 s hs) z y) (abs_nonneg _)
      _ = (∫ z, |A.kernel (t - s) x z| ∂μ) * BΦ := integral_mul_const _ _
      _ ≤ max C0 0 * BΦ := mul_le_mul_of_nonneg_right ((hC0 (t - s) (hts s hs) x).trans (le_max_left _ _))
          ((abs_nonneg _).trans (hΦb s (hs1 s hs) y y))
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    -- continuity in `y` of the inner integral
    refine continuous_of_dominated (bound := fun z => |A.kernel (t - s) x z| * BΦ)
      (fun y => ((hkc s hs).mul (continuous_of_continuousOn_leviDom' hΦc (hs1 s hs) y)).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun z => ?_) ((hki s hs).mul_const _)
      (Eventually.of_forall fun z => continuous_const.mul ?_)
    · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hΦb s (hs1 s hs) z y) (abs_nonneg _)
    · exact continuousOn_univ.1 (hΦc.comp (f := fun y : M => ((s, z, y) : ℝ × M × M))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨hs1 s hs, mem_univ _⟩)

/-- **The delta property of the Levi kernel**: for `f` continuous,
`∫ K(t, x, y) f(y) dvol(y) → f(x)` uniformly in `x` as `t → 0⁺`. -/
theorem leviKernel_delta [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ x : M,
      |(∫ y, A.leviKernel t x y * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure) - f x| ≤ ε := by
  intro ε hε
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨t₁, ht₁, hH⟩ := A.tendsto_integral hf (ε / 2) (by linarith)
  obtain ⟨C, hC0, hC⟩ := A.abs_levi_conv_kernel_le hN'
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set K := max (C * max Bf 0 * μ.real univ) 1 with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set α := (N : ℝ) - n / 2 + 1 with hα
  have hα1 : 1 ≤ α := by simp only [hα]; linarith
  refine ⟨min (min t₁ 1) (ε / (2 * K)), lt_min (lt_min ht₁ one_pos) (by positivity), fun t ht x => ?_⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ((ht.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)).le⟩
  have htH : t ∈ Ioo (0 : ℝ) t₁ := ⟨ht.1, (ht.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
  have htε : t < ε / (2 * K) := ht.2.trans_le (min_le_right _ _)
  have hkc : Continuous fun y => A.kernel t x y :=
    continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
      (f := fun y : M => ((t, x, y) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun _ _ => ⟨ht.1, mem_univ _⟩)
  have hWc := A.continuous_levi_conv_kernel_snd hN ht1 x
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hsplit : ∫ y, A.leviKernel t x y * f y ∂μ = (∫ y, A.kernel t x y * f y ∂μ) -
      ∫ y, levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y ∂μ := by
    rw [← integral_sub (f := fun y => A.kernel t x y * f y)
      (g := fun y => levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y)
      (hcpt (hkc.mul hf)) (hcpt (hWc.mul hf))]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [leviKernel]; ring)
  rw [hsplit]
  have h1 := hH t htH x
  have h2 : |∫ y, levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y ∂μ| ≤ ε / 2 := by
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    have hpt : ∀ y, |levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y| ≤ C * max Bf 0 * t := fun y => by
      rw [abs_mul]
      have hfy0 : |f y| ≤ Bf := by have := hBf y (mem_univ _); rwa [Real.norm_eq_abs] at this
      have hfy : |f y| ≤ max Bf 0 := hfy0.trans (le_max_left _ _)
      have hpow : t ^ α ≤ t := by
        have := Real.rpow_le_rpow_of_exponent_ge ht1.1 ht1.2 hα1
        rwa [Real.rpow_one] at this
      calc |levi_conv μ A.kernel (levi_series μ A.heatErr) t x y| * |f y| ≤ (C * t ^ α) * max Bf 0 :=
            mul_le_mul (hC t ht1 x y) hfy (abs_nonneg _) (mul_nonneg hC0 (Real.rpow_nonneg ht1.1.le _))
        _ ≤ (C * t) * max Bf 0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0)
            (le_max_right _ _)
        _ = C * max Bf 0 * t := by ring
    calc ∫ y, |levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y| ∂μ ≤ ∫ _y, C * max Bf 0 * t ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall hpt)
      _ = C * max Bf 0 * μ.real univ * t := by rw [MeasureTheory.integral_const, smul_eq_mul]; ring
      _ ≤ K * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht1.1.le
      _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left htε.le hK0.le
      _ = ε / 2 := by field_simp
  calc |(∫ y, A.kernel t x y * f y ∂μ) - (∫ y, levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y ∂μ) -
        f x| = |((∫ y, A.kernel t x y * f y ∂μ) - f x) -
          ∫ y, levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y ∂μ| := by ring_nf
    _ ≤ |(∫ y, A.kernel t x y * f y ∂μ) - f x| +
          |∫ y, levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y ∂μ| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

end ParametrixAtlas

end Lightlike
