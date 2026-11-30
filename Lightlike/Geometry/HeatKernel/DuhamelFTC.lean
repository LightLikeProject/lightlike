import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelTime

/-!
# Duhamel's formula in time

For the manifold parametrix of order `N ≥ n/2 + 2` and its Volterra series `Φ`, Levi's correction term
`W(t) = (H # Φ)(t, x, y) = ∫₀ᵗ (K_{t−s} Φ(s, ·, y))(x) ds` satisfies
`W(t₂) − W(t₁) = ∫_{t₁}^{t₂} (Φ(t, x, y) + ∫₀ᵗ ∂_τ(K_τ Φ(s, ·, y))(x)|_{τ = t − s} ds) dt`
(`Lightlike.ParametrixAtlas.levi_conv_kernel_sub`): for each `s` the fundamental theorem of calculus in `t`, with the
boundary value `Φ(s, x, y)` at `t = s` from the delta property of the parametrix, then Fubini on the triangle
`0 < s < t`. Liu Bo, *Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115 (read).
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

/-- The parametrix operator applied to `Φ(s, ·, y)` at time `t − s`, extended by its boundary value `Φ(s, x, y)` for
`t ≤ s`. -/
def kΦ (x y : M) (t s : ℝ) : ℝ :=
  if s < t then A.kernelOp (t - s) (fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y) x
  else levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s x y

/-- **The fundamental theorem of calculus at fixed `s`**: for `0 < s` and `s ≤ a ≤ b ≤ 1`,
`kΦ(b, s) − kΦ(a, s) = ∫_a^b ∂_τ K_τ Φ(s)|_{τ = t − s} dt`. -/
theorem kΦ_sub [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) {s a b : ℝ} (hs : 0 < s) (hsa : s ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1 + s) (hs1 : s ≤ 1) :
    A.kΦ x y b s - A.kΦ x y a s = ∫ t in a..b, A.dK x y (t - s) s := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  obtain ⟨hd, ⟨B, hB⟩, hdc⟩ := A.dK_props hN x y
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, -, -⟩ := A.levi_heatErr hN'
  have hfc : Continuous fun z => Φ s z y := continuous_of_continuousOn_leviDom' hΦc ⟨hs, hs1⟩ y
  -- continuity of `t ↦ kΦ t s` on `[s, ∞)`
  have hcont : ContinuousOn (fun t => A.kΦ x y t s) (Icc a b) := by
    intro t ht
    by_cases hts : s < t
    · -- away from the diagonal `kΦ` is differentiable
      have hev : (fun t => A.kΦ x y t s) =ᶠ[𝓝 t] fun t => A.kernelOp (t - s) (fun z => Φ s z y) x :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hts) fun t' ht' => by
          simp only [kΦ]; exact ite_eq_left_of_eq_true _ _ (eq_true (show s < t' from ht'))
      have hda := (hd (t - s) (by linarith) s ⟨hs, hs1⟩).comp_sub_const t s
      exact (hda.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    · -- at the diagonal: the delta property
      have hteq : t = s := le_antisymm (not_lt.1 hts) (hsa.trans ht.1)
      subst hteq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨t₀, ht₀, hδ⟩ := A.tendsto_integral hfc (ε / 2) (by linarith)
      refine ⟨t₀, ht₀, fun t' ht' hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      by_cases hst : t < t'
      · simp only [kΦ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hst), ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl t))]
        have hτ : t' - t ∈ Ioo (0 : ℝ) t₀ := ⟨by linarith, by rw [abs_lt] at hdist; linarith [hdist.2]⟩
        have := hδ (t' - t) hτ x
        simp only [kernelOp] at this ⊢
        linarith [this]
      · have : t' = t := le_antisymm (not_lt.1 hst) (hsa.trans ht'.1)
        rw [this, sub_self, abs_zero]; exact hε
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t => A.kΦ x y t s) (A.dK x y (t - s) s) t := by
    intro t ht
    have hts : s < t := lt_of_le_of_lt hsa ht.1
    have hev : (fun t => A.kΦ x y t s) =ᶠ[𝓝 t] fun t => A.kernelOp (t - s) (fun z => Φ s z y) x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hts) fun t' ht' => by
        simp only [kΦ]; exact ite_eq_left_of_eq_true _ _ (eq_true (show s < t' from ht'))
    exact ((hd (t - s) (by linarith) s ⟨hs, hs1⟩).comp_sub_const t s).congr_of_eventuallyEq hev
  have hint : IntervalIntegrable (fun t => A.dK x y (t - s) s) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 ?_
    refine (integrableOn_const (C := B) (by simp)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact hdc.comp (f := fun t : ℝ => ((t - s, s) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
        fun t ht => ⟨show 0 < t - s by linarith [ht.1], hs, hs1⟩
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]
      exact hB (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ s ⟨hs, hs1⟩
  exact (integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint).symm

/-- `s ↦ kΦ(t, s)` is continuous on `(0, t)` and bounded for `t ≤ 1`. -/
theorem kΦ_cont_bound [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousOn (fun s => A.kΦ x y t s) (Ioo 0 t) ∧
      ∀ s ∈ Ioo 0 t, |A.kΦ x y t s| ≤ C := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨C1, hC1⟩ := A.integral_abs_kernel_right_le
  refine ⟨C1 * BΦ, fun t ht => ⟨?_, fun s hs => ?_⟩⟩
  · set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) x with hκ
    have h := A.continuousOn_kernelOp_deriv_time hΦc hΦb ht y x 0 (κ.map_source (mem_extChartAt_source x))
    have h2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Fin n → ℝ) ℝ 0).continuous.comp_continuousOn h)
    refine h2.congr fun s hs => ?_
    simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply, kΦ]
    rw [hκ, extChartAt_to_inv x]
    exact (ite_eq_left_of_eq_true _ _ (eq_true hs.2))
  · have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    simp only [kΦ, ite_eq_left_of_eq_true _ _ (eq_true hs.2), kernelOp]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    have hBΦ0 : 0 ≤ BΦ := (abs_nonneg _).trans (hΦb s hs1 y y)
    calc ∫ z, |A.kernel (t - s) x z * Φ s z y| ∂μ ≤ ∫ z, |A.kernel (t - s) x z| * BΦ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) ?_
            (Eventually.of_forall fun z => ?_)
          · have hkc : Continuous fun z => A.kernel (t - s) x z :=
              continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
                (f := fun z : M => ((t - s, x, z) : ℝ × M × M))
                (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
                fun _ _ => ⟨hts.1, mem_univ _⟩)
            exact (hkc.abs.integrable_of_hasCompactSupport
              (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))).mul_const _
          · show |A.kernel (t - s) x z * Φ s z y| ≤ |A.kernel (t - s) x z| * BΦ
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦb s hs1 z y) (abs_nonneg _)
      _ = (∫ z, |A.kernel (t - s) x z| ∂μ) * BΦ := integral_mul_const _ _
      _ ≤ C1 * BΦ := mul_le_mul_of_nonneg_right (hC1 (t - s) hts x) hBΦ0

/-- **Duhamel's formula in time**: for `0 < t₁ ≤ t₂ ≤ 1`,
`W(t₂) − W(t₁) = ∫_{t₁}^{t₂} (Φ(t, x, y) + ∫₀ᵗ ∂_τ K_τ Φ(s)|_{τ = t − s}(x) ds) dt` for `W = (H # Φ)(·, x, y)`. -/
theorem levi_conv_kernel_sub [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) {t₁ t₂ : ℝ} (h₁ : 0 < t₁)
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ 1) :
    levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t₂ x y -
      levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t₁ x y =
      ∫ t in t₁..t₂, (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y +
        ∫ s in Ioo 0 t, A.dK x y (t - s) s) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨-, ⟨B, hB⟩, hdc⟩ := A.dK_props hN x y
  obtain ⟨Ck, hCk⟩ := A.kΦ_cont_bound hN x y
  -- `W(t) = ∫_{(0,t)} kΦ(t, s) ds`
  have hW : ∀ t, 0 < t → levi_conv μ A.kernel Φ t x y = ∫ s in Ioo 0 t, A.kΦ x y t s := fun t ht => by
    rw [levi_conv, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [kΦ, ite_eq_left_of_eq_true _ _ (eq_true hs.2), kernelOp]
    rfl
  rw [hW t₂ (lt_of_lt_of_le h₁ h₁₂), hW t₁ h₁]
  -- the triangle and the Fubini integrand
  set T := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ t₁ < p.2 ∧ p.2 ≤ t₂} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const)))
  set φ0 : ℝ × ℝ → ℝ := fun p => A.dK x y (p.2 - p.1) p.1 with hφ0
  set φ : ℝ → ℝ → ℝ := fun s t => T.indicator φ0 (s, t) with hφ
  have hφint : Integrable (Function.uncurry φ) ((volume : Measure ℝ).prod volume) := by
    have hu : Function.uncurry φ = T.indicator φ0 := by funext p; rfl
    rw [hu, integrable_indicator_iff hTm]
    have hTsub : T ⊆ Icc 0 t₂ ×ˢ Icc 0 t₂ := fun p hp =>
      ⟨⟨hp.1.le, by linarith [hp.2.1, hp.2.2.2]⟩, ⟨by linarith [hp.1, hp.2.1], hp.2.2.2⟩⟩
    have hfin : ((volume : Measure ℝ).prod volume) T ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hTsub)
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    refine (integrableOn_const (C := B) hfin).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ hTm
      exact hdc.comp (f := fun p : ℝ × ℝ => ((p.2 - p.1, p.1) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
        fun p hp => ⟨show 0 < p.2 - p.1 by linarith [hp.2.1], hp.1, by linarith [hp.2.1, hp.2.2.2]⟩
    · refine (ae_restrict_iff' hTm).2 (Eventually.of_forall fun p hp => ?_)
      rw [Real.norm_eq_abs]
      exact hB _ ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2.2]⟩ _ ⟨hp.1, by linarith [hp.2.1, hp.2.2.2]⟩
  -- the slices
  have hIs : ∀ s ∈ Ioo 0 t₂, ∫ t, φ s t = ∫ t in max s t₁..t₂, A.dK x y (t - s) s := fun s hs => by
    have hslice : (fun t => φ s t) = (Ioc (max s t₁) t₂).indicator (fun t => A.dK x y (t - s) s) := by
      funext t
      by_cases h : s < t ∧ t₁ < t ∧ t ≤ t₂
      · have h1 : (s, t) ∈ T := ⟨hs.1, h.1, h.2.1, h.2.2⟩
        have h2 : t ∈ Ioc (max s t₁) t₂ := ⟨max_lt h.1 h.2.1, h.2.2⟩
        simp only [hφ, indicator_of_mem h1, indicator_of_mem h2, hφ0]
      · have h1 : (s, t) ∉ T := fun h' => h ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
        have h2 : t ∉ Ioc (max s t₁) t₂ := fun h' => h ⟨(max_lt_iff.1 h'.1).1, (max_lt_iff.1 h'.1).2, h'.2⟩
        simp only [hφ, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (max_le hs.2.le h₁₂)]
  have hIs0 : ∀ s ∉ Ioo 0 t₂, ∫ t, φ s t = 0 := fun s hs => by
    have : (fun t => φ s t) = fun _ => 0 := funext fun t => by
      have h1 : (s, t) ∉ T := by
        rintro ⟨h0, hst, -, ht2⟩
        exact hs ⟨h0, lt_of_lt_of_le hst ht2⟩
      simp only [hφ, indicator_of_notMem h1]
    rw [this, MeasureTheory.integral_zero]
  have hJt : ∀ t, ∫ s, φ s t = (Ioc t₁ t₂).indicator (fun t => ∫ s in Ioo 0 t, A.dK x y (t - s) s) t := fun t => by
    by_cases ht : t ∈ Ioc t₁ t₂
    · rw [indicator_of_mem ht]
      have hslice : (fun s => φ s t) = (Ioo 0 t).indicator (fun s => A.dK x y (t - s) s) := by
        funext s
        by_cases h : 0 < s ∧ s < t
        · have h1 : (s, t) ∈ T := ⟨h.1, h.2, ht.1, ht.2⟩
          have h2 : s ∈ Ioo 0 t := h
          simp only [hφ, indicator_of_mem h1, indicator_of_mem h2, hφ0]
        · have h1 : (s, t) ∉ T := fun h' => h ⟨h'.1, h'.2.1⟩
          have h2 : s ∉ Ioo 0 t := h
          simp only [hφ, indicator_of_notMem h1, indicator_of_notMem h2]
      rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioo]
    · rw [indicator_of_notMem ht]
      have : (fun s => φ s t) = fun _ => 0 := funext fun s => by
        have h1 : (s, t) ∉ T := by
          rintro ⟨-, -, h1, h2⟩
          exact ht ⟨h1, h2⟩
        simp only [hφ, indicator_of_notMem h1]
      rw [this, MeasureTheory.integral_zero]
  have hswap := integral_integral_swap hφint
  -- the integrals of `kΦ`
  set P : ℝ → ℝ := fun s => A.kΦ x y (max s t₁) s with hP
  have hP1 : ∀ s ∈ Ioo 0 t₁, P s = A.kΦ x y t₁ s := fun s hs => by
    simp only [hP, max_eq_right hs.2.le]
  have hP2 : ∀ s ∈ Ico t₁ t₂, P s = Φ s x y := fun s hs => by
    simp only [hP, max_eq_left hs.1, kΦ, lt_irrefl, ite_false]
    rfl
  have hsplit : Ioo 0 t₂ = Ioo 0 t₁ ∪ Ico t₁ t₂ := (Ioo_union_Ico_eq_Ioo h₁ h₁₂).symm
  have hPi1 : IntegrableOn P (Ioo 0 t₁) := by
    refine (integrableOn_const (C := Ck) (by simp)).mono' ?_ ?_
    · exact ((hCk t₁ ⟨h₁, by linarith⟩).1.congr fun s hs => hP1 s hs).aestronglyMeasurable measurableSet_Ioo
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
      rw [hP1 s hs, Real.norm_eq_abs]; exact (hCk t₁ ⟨h₁, by linarith⟩).2 s hs
  have hΦcont : ContinuousOn (fun s => Φ s x y) (Ioc 0 1) :=
    hΦc.comp (f := fun s : ℝ => ((s, x, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
      fun s hs => ⟨hs, mem_univ _⟩
  have hPi2 : IntegrableOn P (Ico t₁ t₂) := by
    refine (integrableOn_const (C := BΦ) (by simp)).mono' ?_ ?_
    · exact ((hΦcont.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs =>
        hP2 s hs).aestronglyMeasurable measurableSet_Ico
    · refine (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun s hs => ?_)
      rw [hP2 s hs, Real.norm_eq_abs]; exact hΦb s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x y
  have hIi : Integrable (fun s => ∫ t, φ s t) := hφint.integral_prod_left
  -- assemble
  have hk2 : ∫ s in Ioo 0 t₂, A.kΦ x y t₂ s = ∫ s in Ioo 0 t₂, (P s + ∫ t, φ s t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [hIs s hs, hP, ← A.kΦ_sub hN x y hs.1 (le_max_left _ _) (max_le hs.2.le h₁₂) (by linarith [hs.1])
      (by linarith [hs.2])]
    ring
  rw [hk2, integral_add (hsplit ▸ hPi1.union hPi2) hIi.integrableOn]
  rw [hsplit, setIntegral_union (Set.disjoint_left.2 fun s h1 h2 => absurd h2.1 (not_le.2 h1.2)) measurableSet_Ico
    hPi1 hPi2,
    setIntegral_congr_fun measurableSet_Ioo hP1, setIntegral_congr_fun measurableSet_Ico hP2]
  have hI : ∫ s in Ioo 0 t₂, ∫ t, φ s t = ∫ t in Ioc t₁ t₂, ∫ s in Ioo 0 t, A.dK x y (t - s) s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => hIs0 s hs, hswap]
    simp_rw [hJt]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [hsplit] at hI
  rw [hI]
  -- the right side
  have hJi : IntegrableOn (fun t => ∫ s in Ioo 0 t, A.dK x y (t - s) s) (Ioc t₁ t₂) := by
    have := hφint.integral_prod_right
    rw [show (fun t => ∫ s, Function.uncurry φ (s, t)) =
      (Ioc t₁ t₂).indicator (fun t => ∫ s in Ioo 0 t, A.dK x y (t - s) s) from funext hJt] at this
    exact (integrable_indicator_iff measurableSet_Ioc).1 this
  have hΦi : IntegrableOn (fun t => Φ t x y) (Ioc t₁ t₂) := by
    refine (integrableOn_const (C := BΦ) (by simp)).mono' ?_ ?_
    · exact (hΦcont.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).aestronglyMeasurable
        measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      rw [Real.norm_eq_abs]; exact hΦb s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x y
  rw [intervalIntegral.integral_of_le h₁₂, integral_add hΦi hJi, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo (f := fun t => Φ t x y)]
  ring

end ParametrixAtlas

end Lightlike
