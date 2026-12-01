import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelDelta
import Lightlike.Geometry.HeatKernel.HeatUniqueness

/-!
# Continuity in the second variable of Levi's correction

For the Levi kernel `K = H − H # Φ` of a parametrix of order `N ≥ n/2 + 2`, the chart derivatives in `x` of order
`≤ 2` of Levi's correction `W = H # Φ` and its time derivative are continuous in the second variable `y`
(`Lightlike.ParametrixAtlas.continuous_levi_conv_kernel_deriv`, `Lightlike.ParametrixAtlas.continuous_dK_snd`).
This is the measurability that lets derivatives pass under `∫ dvol(y)` in the solution operator
`S_t f(x) = ∫ K(t, x, y) f(y) dvol(y)`.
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

/-- The chart derivatives of `K_τ Φ(s, ·, y)` at a fixed time are continuous in `y`. -/
theorem continuous_kernelOp_levi_deriv [CompactSpace M] (hN : (n : ℝ) / 2 ≤ N) {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioc (0 : ℝ) 1) (x₀ : M) (m : ℕ) {a : Fin n → ℝ} (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    Continuous (fun y => iteratedFDeriv ℝ m (fun a' => A.kernelOp τ
      (fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y)
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a')) a) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN
  obtain ⟨δ, hδ, -, hCb, hform⟩ := A.iteratedFDeriv_kernelOp_chart (τ₂ := τ) hτ x₀ ha
  obtain ⟨C, hC⟩ := hCb m
  have hfun : (fun y => iteratedFDeriv ℝ m (fun a' => A.kernelOp τ (fun z => Φ s z y)
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a')) a) = fun y => ∫ z, Φ s z y •
        iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a ∂μ :=
    funext fun y => hform τ ⟨le_rfl, le_rfl⟩ (continuous_of_continuousOn_leviDom' hΦc hs y) m a (mem_ball_self hδ)
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ => BΦ * C) (fun y => ?_) (fun y => ?_) (integrable_const _)
    (Eventually.of_forall fun z => ?_)
  · exact ((continuous_of_continuousOn_leviDom' hΦc hs y).smul
      (A.continuous_kernel_deriv hτ x₀ m ha)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hΦb s hs z y) (hC m le_rfl τ ⟨le_rfl, le_rfl⟩ z a (mem_ball_self hδ)) (norm_nonneg _)
      ((abs_nonneg _).trans (hΦb s hs z y))
  · exact (continuous_of_continuousOn_leviDom hΦc hs z).smul continuous_const

/-- **The chart derivatives of order `≤ 2` of Levi's correction are continuous in `y`.** -/
theorem continuous_levi_conv_kernel_deriv [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (i : A.ι) {m : ℕ} (hm : m ≤ 2) {a : Fin n → ℝ}
    (ha : a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) :
    Continuous (fun y => iteratedFDeriv ℝ m (fun a' => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure
      A.kernel (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound 2 (by exact_mod_cast hN)
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound 2
  obtain ⟨CW, hCW⟩ := A.laplaceBeltrami_levi_conv_kernel hN
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hat : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target := A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r i])
  have hfun : (fun y => iteratedFDeriv ℝ m (fun a' => levi_conv μ A.kernel Φ t
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a) = fun y => ∫ s in Ioo 0 t, iteratedFDeriv ℝ m
        (fun a' => A.kernelOp (t - s) (fun z => Φ s z y) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a')) a :=
    funext fun y => (hCW y t ht).2.2.2 i m hm a ha
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ => Cop * BC) (fun y => ?_) (fun y => ?_)
    (integrableOn_const (by simp)) ?_
  · exact (A.continuousOn_kernelOp_deriv_time hΦc hΦb ht y (A.z i) m hat).aestronglyMeasurable measurableSet_Ioo
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact hCop (t - s) (hts s hs) _ (hBC s (hs1 s hs) y).1 BC (hBC s (hs1 s hs) y).2 i m hm a
      (ball_subset_closedBall ha)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact A.continuous_kernelOp_levi_deriv hN' (hts s hs).1 (hs1 s hs) (A.z i) m hat

/-- **A bound of `dK` uniform in `x` and `y`.** -/
theorem dK_bound [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) :
    ∃ B : ℝ, ∀ x y : M, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, |A.dK x y τ s| ≤ B := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound 2 (by exact_mod_cast hN)
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound 2
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  obtain ⟨CR, hCR0, hCR⟩ := A.abs_heatErr_le
  have hα : 0 ≤ (N : ℝ) - n / 2 := by linarith
  refine ⟨CR * BΦ * μ.real univ + CL * (Cop * BC), fun x y τ hτ s hs => ?_⟩
  have hfc : Continuous fun z => Φ s z y := continuous_of_continuousOn_leviDom' hΦc hs y
  obtain ⟨D, hD, hDeq⟩ := A.kernelOp_heat hτ.1 hfc x
  have hDe : D = A.dK x y τ s := hD.unique ((A.dK_props hN x y).1 τ hτ.1 s hs)
  rw [← hDe, eq_sub_of_add_eq hDeq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |A.heatErr τ x z * Φ s z y| ∂μ ≤ ∫ _z, CR * BΦ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall fun z => ?_)
          show |A.heatErr τ x z * Φ s z y| ≤ CR * BΦ
          rw [abs_mul]
          refine mul_le_mul ((hCR τ hτ x z).trans ?_) (hΦb s hs z y) (abs_nonneg _) hCR0
          calc CR * τ ^ ((N : ℝ) - n / 2) ≤ CR * 1 :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_one hτ.1.le hτ.2 hα) hCR0
            _ = CR := mul_one _
      _ = CR * BΦ * μ.real univ := by rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
  · exact hCL _ ((A.contMDiff_kernelOp hτ.1 hfc).of_le (by norm_num)) _ (hCop τ hτ _ (hBC s hs y).1 BC (hBC s hs y).2) x

/-- **`dK` is continuous in `y`.** -/
theorem continuous_dK_snd [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x : M) {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : Continuous (fun y => A.dK x y τ s) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨-, hdc⟩ := A.hasDerivAt_kernel_time x
  have hcd : Continuous fun z => deriv (fun s' => A.kernel s' x z) τ :=
    continuousOn_univ.1 (hdc.comp (f := fun z : M => ((τ, z) : ℝ × M))
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hτ, mem_univ _⟩)
  have hci : Integrable (fun z => |deriv (fun s' => A.kernel s' x z) τ| * BΦ) μ :=
    (hcd.abs.mul continuous_const).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  refine continuous_of_dominated (bound := fun z => |deriv (fun s' => A.kernel s' x z) τ| * BΦ)
    (fun y => (hcd.mul (continuous_of_continuousOn_leviDom' hΦc hs y)).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun z => ?_) hci (Eventually.of_forall fun z => continuous_const.mul ?_)
  · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hΦb s hs z y) (abs_nonneg _)
  · exact continuousOn_univ.1 (hΦc.comp (f := fun y : M => ((s, z, y) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _ _ => ⟨hs, mem_univ _⟩)

/-- **The time derivative of Levi's correction is continuous in `y`.** -/
theorem continuous_levi_conv_kernel_time_snd [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x : M) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    Continuous (fun y => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y +
      ∫ s in Ioo 0 t, A.dK x y (t - s) s) := by
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, -, -⟩ := A.levi_heatErr hN'
  obtain ⟨B, hB⟩ := A.dK_bound hN
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  refine (continuous_of_continuousOn_leviDom hΦc ht x).add ?_
  refine continuous_of_dominated (bound := fun _ => B) (fun y => ?_) (fun y => ?_)
    (integrableOn_const (by simp)) ?_
  · obtain ⟨-, -, hdc⟩ := A.dK_props hN x y
    exact (hdc.comp (f := fun s : ℝ => ((t - s, s) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
      fun s hs => ⟨show 0 < t - s by linarith [hs.2], hs1 s hs⟩).aestronglyMeasurable measurableSet_Ioo
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    rw [Real.norm_eq_abs]; exact hB x y _ (hts s hs) s (hs1 s hs)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact A.continuous_dK_snd hN x (hts s hs).1 (hs1 s hs)

end ParametrixAtlas

end Lightlike
