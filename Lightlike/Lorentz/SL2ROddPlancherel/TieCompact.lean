import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelTie

/-!
# The tie for every `F ∈ L¹ ∩ L²(SL(2,ℝ))`

For `F ∈ L²(SL(2,ℝ))` vanishing outside a compact set, `F` is integrable, the matrix coefficients
`∫ F(g) ⟨e_a, π_ν(g) e_b⟩ dg` of the principal series converge absolutely, and the outputs with the phase removed are
the density times these coefficients almost everywhere (`tieOutEven_ae_of_compact`, `tieOutOdd_ae_of_compact`).  Truncating
to a compact exhaustion extends this to every `F ∈ L¹ ∩ L²` (`tieOutEven_ae_of_integrable`, `tieOutOdd_ae_of_integrable`),
the functions for which the coefficient integrals converge absolutely.  The proof
approximates `F` by smooth compactly supported functions simultaneously in `L¹` and `L²`
(`exists_smoothClass_approx_L1L2`: a continuous approximation in `L²`, cut off by a Urysohn function that is one on the support,
then smoothed uniformly), and passes to the limit: the outputs converge in `L²(0, ∞)`, the coefficients pointwise.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) the identity with the coefficient integrals is
proved for every `F ∈ L¹ ∩ L²`, and for a general `F ∈ L²`, where the integral need not converge, the outputs are the unique
continuous extension (`tieOutEven_unique`); (2) the outputs are the block outputs with the unimodular phase removed; (3) the discrete weight is
`(n/2 - 1/2)/(4π²)` with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **`L¹` from `L²` on a compact set**: a function vanishing outside a compact `K` has
`‖u‖₁ ≤ ‖u‖₂ · μ(K)^{1/2}`. -/
lemma eLpNorm_one_le_of_compact {u : SL2R → ℂ} (hu : AEStronglyMeasurable u haarR) {K : Set SL2R}
    (_hK : IsCompact K) (huK : ∀ x, x ∉ K → u x = 0) :
    eLpNorm u 1 haarR ≤ eLpNorm u 2 haarR * haarR K ^ (1 / 2 : ℝ) := by
  have hsupp : Function.support u ⊆ K := fun x hx => by
    by_contra h; exact hx (huK x h)
  rw [← eLpNorm_restrict_eq_of_support_subset hu hsupp, ← eLpNorm_restrict_eq_of_support_subset (p := 2) hu hsupp]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := haarR.restrict K) (by norm_num)
    hu.restrict
  rw [Measure.restrict_apply_univ] at h
  convert h using 2
  norm_num

/-- `ε ‖·‖`-bound of a function by an indicator: the `Lᵖ` norm is at most `η μ(𝒦)^{1/p}`. -/
lemma eLpNorm_le_of_indicator {u : SL2R → ℂ} (hu : AEStronglyMeasurable u haarR) {𝒦 : Set SL2R}
    (h𝒦 : IsCompact 𝒦) {η : ℝ} (hη : 0 ≤ η) (hbd : ∀ x, ‖u x‖ ≤ 𝒦.indicator (fun _ => η) x) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm u p haarR ≤ ENNReal.ofReal η * haarR 𝒦 ^ (1 / p.toReal) := by
  calc eLpNorm u p haarR ≤ eLpNorm (𝒦.indicator fun _ => η) p haarR :=
        eLpNorm_mono_ae_real hu (Filter.Eventually.of_forall hbd)
    _ = ‖η‖ₑ * haarR 𝒦 ^ (1 / p.toReal) :=
        eLpNorm_indicator_const h𝒦.isClosed.measurableSet.nullMeasurableSet hp0 hpt
    _ = ENNReal.ofReal η * haarR 𝒦 ^ (1 / p.toReal) := by rw [Real.enorm_eq_ofReal hη]

/-- **Simultaneous `L¹` and `L²` approximation by the smooth class** of an `L²` function vanishing outside a compact set. -/
theorem exists_smoothClass_approx_L1L2 {f : SL2R → ℂ} (hf : MemLp f 2 haarR) {S : Set SL2R} (hS : IsCompact S)
    (hfS : ∀ x, x ∉ S → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SL2R → ℂ, IsSmoothClass s ∧ MemLp s 2 haarR ∧ Integrable s haarR ∧
      eLpNorm (s - f) 2 haarR ≤ ENNReal.ofReal ε ∧ eLpNorm (s - f) 1 haarR ≤ ENNReal.ofReal ε := by
  -- the cut-off
  obtain ⟨χ, hχS, -, hχc, hχ01⟩ := exists_continuous_one_zero_of_isCompact hS isClosed_empty (disjoint_empty S)
  set K' := tsupport χ with hK'
  have hK'c : IsCompact K' := hχc
  have hSK' : S ⊆ K' := fun x hx => subset_tsupport _ (by rw [Function.mem_support, hχS hx]; norm_num)
  set m' : ℝ := (haarR K').toReal with hm'
  have hm'fin : haarR K' ≠ ⊤ := hK'c.measure_lt_top.ne
  set δ : ℝ := (ε / 2) / (Real.sqrt m' + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  -- a continuous approximation in `L²`
  obtain ⟨h, hhc, hh2, hhcont, -⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num) (ε := ENNReal.ofReal δ)
      (by simp; positivity)
  set h' : SL2R → ℂ := fun x => ((χ x : ℝ) : ℂ) * h x with hh'
  have hh'cont : Continuous h' := (Complex.continuous_ofReal.comp χ.continuous).mul hhcont
  have hh'c : HasCompactSupport h' := by
    have : HasCompactSupport fun x => ((χ x : ℝ) : ℂ) := hχc.comp_left Complex.ofReal_zero
    exact this.mul_right
  have hpt : ∀ x, ‖h' x - f x‖ ≤ ‖h x - f x‖ := by
    intro x
    by_cases hx : x ∈ S
    · simp [hh', hχS hx]
    · rw [hfS x hx, sub_zero, sub_zero, hh', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hχ01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
  have hoff : ∀ x, x ∉ K' → h' x - f x = 0 := by
    intro x hx
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hh', h0, hfS x (fun h => hx (hSK' h))]
  have hfm : AEStronglyMeasurable f haarR := hf.aestronglyMeasurable
  have e2 : eLpNorm (h' - f) 2 haarR ≤ ENNReal.ofReal δ := by
    calc eLpNorm (h' - f) 2 haarR ≤ eLpNorm (h - f) 2 haarR :=
          eLpNorm_mono (hh'cont.aestronglyMeasurable.sub hfm) (fun x => by simpa using hpt x)
      _ = eLpNorm (f - h) 2 haarR := eLpNorm_sub_comm _ _ _ _
      _ ≤ _ := hh2
  have hrt : haarR K' ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt m') := by
    rw [hm', Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hm'fin]
  have e1 : eLpNorm (h' - f) 1 haarR ≤ ENNReal.ofReal (δ * Real.sqrt m') := by
    calc eLpNorm (h' - f) 1 haarR ≤ eLpNorm (h' - f) 2 haarR * haarR K' ^ (1 / 2 : ℝ) :=
          eLpNorm_one_le_of_compact (hh'cont.aestronglyMeasurable.sub hfm) hK'c (fun x hx => by simpa using hoff x hx)
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (Real.sqrt m') := by rw [hrt]; gcongr
      _ = _ := (ENNReal.ofReal_mul hδ0.le).symm
  -- the smooth approximation
  obtain ⟨𝒦, h𝒦, h𝒦0, happ⟩ := exists_smooth_approx h' hh'cont hh'c
  set m : ℝ := (haarR 𝒦).toReal with hm
  have hmfin : haarR 𝒦 ≠ ⊤ := h𝒦.measure_lt_top.ne
  set η : ℝ := (ε / 2) / (m + Real.sqrt m + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Fs, hFs, hFsc, hFsd, hFs0⟩ := happ η hη0
  set s : SL2R → ℂ := fun x => Fs (entriesOf x) with hs
  have hscont : Continuous s := hFs.continuous.comp continuous_entriesOf
  have hsc : HasCompactSupport s := hFsc.comp_isClosedEmbedding isClosedEmbedding_entriesOf
  have hbd : ∀ x, ‖(s - h') x‖ ≤ 𝒦.indicator (fun _ => η) x := by
    intro x
    by_cases hx : x ∈ 𝒦
    · rw [Set.indicator_of_mem hx, Pi.sub_apply]; exact hFsd x
    · rw [Set.indicator_of_notMem hx, Pi.sub_apply]
      simp [hs, hFs0 x hx, h𝒦0 x hx]
  have hsm : AEStronglyMeasurable (s - h') haarR := (hscont.sub hh'cont).aestronglyMeasurable
  have s2 : eLpNorm (s - h') 2 haarR ≤ ENNReal.ofReal (η * Real.sqrt m) := by
    have := eLpNorm_le_of_indicator hsm h𝒦 hη0.le hbd (p := 2) (by norm_num) (by norm_num)
    have hrt' : haarR 𝒦 ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal (Real.sqrt m) := by
      rw [ENNReal.toReal_ofNat, hm, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by norm_num), ENNReal.ofReal_toReal hmfin]
    rw [hrt', ← ENNReal.ofReal_mul hη0.le] at this
    exact this
  have s1 : eLpNorm (s - h') 1 haarR ≤ ENNReal.ofReal (η * m) := by
    have := eLpNorm_le_of_indicator hsm h𝒦 hη0.le hbd (p := 1) (by norm_num) (by norm_num)
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← ENNReal.ofReal_toReal hmfin, ← hm,
      ← ENNReal.ofReal_mul hη0.le] at this
    exact this
  have hsplit : s - f = (s - h') + (h' - f) := by abel
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hsq0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsq0' : 0 ≤ Real.sqrt m' := Real.sqrt_nonneg _
  refine ⟨s, ⟨Fs, hFs, fun x => rfl, hsc⟩, hscont.memLp_of_hasCompactSupport hsc,
    hscont.integrable_of_hasCompactSupport hsc, ?_, ?_⟩
  · rw [hsplit]
    calc eLpNorm ((s - h') + (h' - f)) 2 haarR ≤ eLpNorm (s - h') 2 haarR + eLpNorm (h' - f) 2 haarR :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (η * Real.sqrt m) + ENNReal.ofReal δ := add_le_add s2 e2
      _ = ENNReal.ofReal (η * Real.sqrt m + δ) := (ENNReal.ofReal_add (by positivity) hδ0.le).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : η * Real.sqrt m ≤ ε / 2 := by
            rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
          have h2 : δ ≤ ε / 2 := by
            rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
          linarith
  · rw [hsplit]
    calc eLpNorm ((s - h') + (h' - f)) 1 haarR ≤ eLpNorm (s - h') 1 haarR + eLpNorm (h' - f) 1 haarR :=
          eLpNorm_add_le le_rfl
      _ ≤ ENNReal.ofReal (η * m) + ENNReal.ofReal (δ * Real.sqrt m') := add_le_add s1 e1
      _ = ENNReal.ofReal (η * m + δ * Real.sqrt m') := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : η * m ≤ ε / 2 := by
            rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
          have h2 : δ * Real.sqrt m' ≤ ε / 2 := by
            rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
          linarith

/-- **The `L¹` Lipschitz bound of an integral against a bounded continuous coefficient.** -/
lemma norm_integral_mul_sub_le {c : SL2R → ℂ} (hc : Continuous c) {K : ℝ} (hK : ∀ g, ‖c g‖ ≤ K)
    {f h : SL2R → ℂ} (hf : Integrable f haarR) (hh : Integrable h haarR) :
    ‖∫ g, h g * c g ∂haarR - ∫ g, f g * c g ∂haarR‖ ≤ K * (eLpNorm (h - f) 1 haarR).toReal := by
  have h1 : Integrable (fun g => h g * c g) haarR :=
    hh.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  have h2 : Integrable (fun g => f g * c g) haarR :=
    hf.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  rw [← integral_sub h1 h2]
  calc ‖∫ g, (h g * c g - f g * c g) ∂haarR‖ ≤ ∫ g, ‖h g - f g‖ * K ∂haarR := by
        refine norm_integral_le_of_norm_le ((hh.sub hf).norm.mul_const K) (Filter.Eventually.of_forall fun g => ?_)
        rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hK g) (norm_nonneg _)
    _ = K * (eLpNorm (h - f) 1 haarR).toReal := by
        rw [integral_mul_const, mul_comm, eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (hh.sub hf).aestronglyMeasurable]
        rfl
        exact (hh.sub hf).aestronglyMeasurable

/-- **Passing an a.e. identity to the limit**: if the identity `T(g_k) = C(g_k)` holds for functions `g_k → f` in `L¹` and
`L²`, `T` is continuous on `L²` and `C ρ` is `L¹`-Lipschitz for each `ρ`, then `T(f) = C(f)` almost everywhere. -/
theorem ae_eq_of_approx_L1L2 {T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi} (hT : Continuous T)
    (C : ℝ → (SL2R → ℂ) → ℂ)
    (hC : ∀ ρ, ∃ K, ∀ f h : SL2R → ℂ, Integrable f haarR → Integrable h haarR →
      ‖C ρ h - C ρ f‖ ≤ K * (eLpNorm (h - f) 1 haarR).toReal)
    {f : SL2R → ℂ} (hf1 : Integrable f haarR) (hf2 : MemLp f 2 haarR)
    (g : ℕ → SL2R → ℂ) (hg1 : ∀ k, Integrable (g k) haarR) (hg2 : ∀ k, MemLp (g k) 2 haarR)
    (hid : ∀ k, (T ((hg2 k).toLp (g k)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ => C ρ (g k))
    (h2 : Tendsto (fun k => eLpNorm (g k - f) 2 haarR) atTop (𝓝 0))
    (h1 : Tendsto (fun k => eLpNorm (g k - f) 1 haarR) atTop (𝓝 0)) :
    (T (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ => C ρ f := by
  have hL : Tendsto (fun k => (hg2 k).toLp (g k)) atTop (𝓝 (hf2.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg2 f hf2).2 h2
  refine ae_eq_of_tendsto_L2Ioi ((hT.tendsto _).comp hL) (fun k ρ => C ρ (g k)) _ hid
    (Filter.Eventually.of_forall fun ρ => ?_)
  obtain ⟨K, hK⟩ := hC ρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1' : Tendsto (fun k => (eLpNorm (g k - f) 1 haarR).toReal) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => hK f (g k) hf1 (hg1 k)) ?_
  simpa using h1'.const_mul K

/-- A compactly supported `L²` function is integrable. -/
lemma integrable_of_compact {f : SL2R → ℂ} (hf : MemLp f 2 haarR) {S : Set SL2R} (hS : IsCompact S)
    (hfS : ∀ x, x ∉ S → f x = 0) : Integrable f haarR := by
  have hlt : eLpNorm f 1 haarR < ⊤ :=
    lt_of_le_of_lt (eLpNorm_one_le_of_compact hf.aestronglyMeasurable hS hfS)
      (ENNReal.mul_lt_top hf.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hS.measure_lt_top.ne))
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_enorm]
  · exact hlt
  · exact hf.aestronglyMeasurable

/-- A sequence of smooth compactly supported functions converging to `f` in `L¹` and `L²`. -/
lemma exists_seq_smoothClass_L1L2 {f : SL2R → ℂ} (hf : MemLp f 2 haarR) {S : Set SL2R} (hS : IsCompact S)
    (hfS : ∀ x, x ∉ S → f x = 0) :
    ∃ g : ℕ → SL2R → ℂ, (∀ k, IsSmoothClass (g k)) ∧ (∀ k, MemLp (g k) 2 haarR) ∧ (∀ k, Integrable (g k) haarR) ∧
      Tendsto (fun k => eLpNorm (g k - f) 2 haarR) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (g k - f) 1 haarR) atTop (𝓝 0) := by
  choose g hgs hg2 hg1 hb2 hb1 using fun k : ℕ =>
    exists_smoothClass_approx_L1L2 hf hS hfS (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hz : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨g, hgs, hg2, hg1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le) hb2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le) hb1⟩

/-- **The even tie for every compactly supported `F ∈ L²`**: `tieOutEven F (a, b)(ρ) = √(ρ tanh(πρ))/(π (2π)²) ·
∫ F(g) ⟨e_a, π^{even}_{-2ρ}(g) e_b⟩ dg` for almost every `ρ > 0`. -/
theorem tieOutEven_ae_of_compact (p : ℤ × ℤ) {f : SL2R → ℂ} (hf : MemLp f 2 haarR) {S : Set SL2R}
    (hS : IsCompact S) (hfS : ∀ x, x ∉ S → f x = 0) :
    (tieOutEven (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2 := by
  obtain ⟨g, hgs, hg2, hg1, h2, h1⟩ := exists_seq_smoothClass_L1L2 hf hS hfS
  refine ae_eq_of_approx_L1L2 (continuous_tieOutEven p)
    (fun ρ f => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2) (fun ρ => ?_)
    (integrable_of_compact hf hS hfS) hf g hg1 hg2 (fun k => ?_) h2 h1
  · refine ⟨‖((tieDensityE ρ : ℝ) : ℂ)‖ * (‖kVecL2 (-(2 * ρ)) p.1‖ * ‖kVecL2 (-(2 * ρ)) p.2‖),
      fun f h hf hh => ?_⟩
    rw [← mul_sub, norm_mul, mul_assoc]
    gcongr
    exact norm_integral_mul_sub_le (continuous_inner_principalSeries_kVecL2 _ _ _)
      (norm_inner_principalSeries_le _ _ _) hf hh
  · obtain ⟨Fs, hFs, hfF, hc⟩ := hgs k
    exact tieOutEven_ae hFs hfF hc (hg2 k) p

/-- **The odd tie for every compactly supported `F ∈ L²`**: `tieOutOdd F (a, b)(ρ) = √(ρ coth(πρ))/(π (2π)²) ·
∫ F(g) ⟨e_a, π^{odd}_{±2ρ}(g) e_b⟩ dg` for almost every `ρ > 0`. -/
theorem tieOutOdd_ae_of_compact (p : ℤ × ℤ) {f : SL2R → ℂ} (hf : MemLp f 2 haarR) {S : Set SL2R}
    (hS : IsCompact S) (hfS : ∀ x, x ∉ S → f x = 0) :
    (tieOutOdd (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2 := by
  obtain ⟨g, hgs, hg2, hg1, h2, h1⟩ := exists_seq_smoothClass_L1L2 hf hS hfS
  refine ae_eq_of_approx_L1L2 (continuous_tieOutOdd p)
    (fun ρ f => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2) (fun ρ => ?_)
    (integrable_of_compact hf hS hfS) hf g hg1 hg2 (fun k => ?_) h2 h1
  · refine ⟨‖((tieDensityO ρ : ℝ) : ℂ)‖ *
      (‖weightL2 1 (oddParam p ρ) p.1‖ * ‖weightL2 1 (oddParam p ρ) p.2‖), fun f h hf hh => ?_⟩
    rw [← mul_sub, norm_mul, mul_assoc]
    gcongr
    exact norm_integral_mul_sub_le (continuous_inner_principalSeries_weightL2 _ _ _)
      (norm_inner_principalSeries_weightL2_le _ _ _) hf hh
  · obtain ⟨Fs, hFs, hfF, hc⟩ := hgs k
    exact tieOutOdd_ae hFs hfF hc (hg2 k) p

/-- **The tails of an `Lᵖ` function over a compact exhaustion tend to zero**: `‖1_{K_Nᶜ} f‖_p → 0`. -/
lemma tendsto_eLpNorm_indicator_compl {f : SL2R → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hf : MemLp f p haarR) :
    Tendsto (fun N => eLpNorm ((compactCovering SL2R N)ᶜ.indicator f) p haarR) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hmeas : ∀ N, MeasurableSet (compactCovering SL2R N)ᶜ :=
    fun N => (isCompact_compactCovering SL2R N).isClosed.measurableSet.compl
  have heq : ∀ N, eLpNorm ((compactCovering SL2R N)ᶜ.indicator f) p haarR =
      (∫⁻ x, ‖(compactCovering SL2R N)ᶜ.indicator f x‖ₑ ^ p.toReal ∂haarR) ^ (1 / p.toReal) :=
    fun N => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hf.aestronglyMeasurable.indicator (hmeas N))
  simp_rw [heq]
  have hlim : Tendsto (fun N => ∫⁻ x, ‖(compactCovering SL2R N)ᶜ.indicator f x‖ₑ ^ p.toReal ∂haarR) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂haarR)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p.toReal)
      (fun N => ((hf.aestronglyMeasurable.indicator (hmeas N)).enorm.pow_const _))
      (fun N => Filter.Eventually.of_forall fun x =>
        ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self _ _) hpr.le)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top).ne
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨N₀, hN₀⟩ := mem_iUnion.1 ((iUnion_compactCovering SL2R).symm ▸ mem_univ x : x ∈ ⋃ N, compactCovering SL2R N)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hx : x ∈ compactCovering SL2R N := compactCovering_subset SL2R hN hN₀
    rw [Set.indicator_of_notMem (fun h : x ∈ (compactCovering SL2R N)ᶜ => h hx), enorm_zero, ENNReal.zero_rpow_of_pos hpr]
  rw [lintegral_zero] at hlim
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at hc

/-- The truncations of an `L¹ ∩ L²` function to a compact exhaustion converge to it in `Lᵖ`. -/
lemma tendsto_eLpNorm_indicator_sub {f : SL2R → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hf : MemLp f p haarR) :
    Tendsto (fun N => eLpNorm ((compactCovering SL2R N).indicator f - f) p haarR) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_indicator_compl hp0 hpt hf).congr fun N => ?_
  rw [← eLpNorm_neg]
  congr 1
  rw [Set.indicator_compl]
  abel

/-- **The even tie for every `F ∈ L¹ ∩ L²`**: `tieOutEven F (a, b)(ρ) = √(ρ tanh(πρ))/(π (2π)²) ·
∫ F(g) ⟨e_a, π^{even}_{-2ρ}(g) e_b⟩ dg` for almost every `ρ > 0`. -/
theorem tieOutEven_ae_of_integrable (p : ℤ × ℤ) {f : SL2R → ℂ} (hf1 : Integrable f haarR)
    (hf : MemLp f 2 haarR) :
    (tieOutEven (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2 := by
  have hm : ∀ N, MeasurableSet (compactCovering SL2R N) :=
    fun N => (isCompact_compactCovering SL2R N).isClosed.measurableSet
  refine ae_eq_of_approx_L1L2 (continuous_tieOutEven p)
    (fun ρ f => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2) (fun ρ => ?_)
    hf1 hf (fun N => (compactCovering SL2R N).indicator f) (fun N => hf1.indicator (hm N))
    (fun N => hf.indicator (hm N).nullMeasurableSet) (fun N => ?_) (tendsto_eLpNorm_indicator_sub (by norm_num) (by norm_num) hf)
    (tendsto_eLpNorm_indicator_sub (by norm_num) (by norm_num) (memLp_one_iff_integrable.2 hf1))
  · refine ⟨‖((tieDensityE ρ : ℝ) : ℂ)‖ * (‖kVecL2 (-(2 * ρ)) p.1‖ * ‖kVecL2 (-(2 * ρ)) p.2‖),
      fun f h hf hh => ?_⟩
    rw [← mul_sub, norm_mul, mul_assoc]
    gcongr
    exact norm_integral_mul_sub_le (continuous_inner_principalSeries_kVecL2 _ _ _)
      (norm_inner_principalSeries_le _ _ _) hf hh
  · exact tieOutEven_ae_of_compact p (hf.indicator (hm N).nullMeasurableSet) (isCompact_compactCovering SL2R N)
      (fun x hx => Set.indicator_of_notMem hx f)

/-- **The odd tie for every `F ∈ L¹ ∩ L²`**: `tieOutOdd F (a, b)(ρ) = √(ρ coth(πρ))/(π (2π)²) ·
∫ F(g) ⟨e_a, π^{odd}_{±2ρ}(g) e_b⟩ dg` for almost every `ρ > 0`. -/
theorem tieOutOdd_ae_of_integrable (p : ℤ × ℤ) {f : SL2R → ℂ} (hf1 : Integrable f haarR)
    (hf : MemLp f 2 haarR) :
    (tieOutOdd (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2 := by
  have hm : ∀ N, MeasurableSet (compactCovering SL2R N) :=
    fun N => (isCompact_compactCovering SL2R N).isClosed.measurableSet
  refine ae_eq_of_approx_L1L2 (continuous_tieOutOdd p)
    (fun ρ f => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2) (fun ρ => ?_)
    hf1 hf (fun N => (compactCovering SL2R N).indicator f) (fun N => hf1.indicator (hm N))
    (fun N => hf.indicator (hm N).nullMeasurableSet) (fun N => ?_) (tendsto_eLpNorm_indicator_sub (by norm_num) (by norm_num) hf)
    (tendsto_eLpNorm_indicator_sub (by norm_num) (by norm_num) (memLp_one_iff_integrable.2 hf1))
  · refine ⟨‖((tieDensityO ρ : ℝ) : ℂ)‖ *
      (‖weightL2 1 (oddParam p ρ) p.1‖ * ‖weightL2 1 (oddParam p ρ) p.2‖), fun f h hf hh => ?_⟩
    rw [← mul_sub, norm_mul, mul_assoc]
    gcongr
    exact norm_integral_mul_sub_le (continuous_inner_principalSeries_weightL2 _ _ _)
      (norm_inner_principalSeries_weightL2_le _ _ _) hf hh
  · exact tieOutOdd_ae_of_compact p (hf.indicator (hm N).nullMeasurableSet) (isCompact_compactCovering SL2R N)
      (fun x hx => Set.indicator_of_notMem hx f)

end Lightlike.Lorentz.SL2ROddPlancherel
