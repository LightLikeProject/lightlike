module

public import Lightlike.Oscillatory.QuadraticExpansion
public import Lightlike.Oscillatory.StationaryPhase

/-!
# Stationary phase to every order near a nondegenerate critical point

Let `φ` be smooth with `φ(0) = 0`, `dφ(0) = 0`, `Im φ ≥ 0` near `0` and nondegenerate Hessian
`A = φ''(0)`, and write `φ = ⟨A x, x⟩/2 + g`. For every `k` and every smooth `u` supported near `0`,

  `∫ u e^{iτφ} = (2π/τ)^{n/2} invSqrtDet(-iA) Σ_{j ≤ k} τ^{-j} L_j u + O(τ^{-n/2-k-1})`

(`stationary_phase_local_expansion`), with Hörmander's operators

  `L_j u = Σ_{ν - μ = j, 2ν ≥ 3μ} i^{-j} 2^{-ν} ⟨A⁻¹D, D⟩^ν (g^μ u)(0) / (μ! ν!)`
       `= Σ_{μ ≤ 2j} i^μ/μ! (i/2)^{j+μ}/(j+μ)! (Δ_A^{j+μ} (g^μ u))(0)`

(`statL`, with `⟨A⁻¹D, D⟩ = -Δ_A`, `D = -i∂`). Source: Hörmander, *The Analysis of Linear Partial
Differential Operators I*, Theorem 7.7.5 and (7.7.12)-(7.7.13), restated as Theorem A.1 and (A.3)
of arXiv:2603.28697; here for smooth `φ` and `u`, with a remainder that is not uniform in `u`.

The proof is Hörmander's: Taylor's formula for `e^{iτ g}` (`expansion`) gives the terms
`(iτ)^μ/μ! ∫ g^μ u e^{iτ⟨A x, x⟩/2}`, each expanded to order `k + μ` by the quadratic-phase lemma
(`quadratic_phase_expansion`). Since `g^μ u` vanishes to order `3μ` at `0`, `Δ_A^ν (g^μ u)(0) = 0`
for `2ν < 3μ` (`iterate_lapA_apply_zero`), and collecting powers of `τ` (`sum_collect`) gives the
`L_j`. The Taylor remainder is bounded uniformly along the phase family (`exists_bound_phaseFamily`).
-/

@[expose] public section

namespace Lightlike.Oscillatory

open MeasureTheory Complex Matrix Finset Set Filter Asymptotics
open scoped Real ContDiff Topology

variable {n : ℕ} {K : Set (Fin n → ℝ)}

/-! ## `Δ_A` lowers the order of vanishing by two -/

theorem vanish_lapA (hK : IsClosed K) (A : Matrix (Fin n) (Fin n) ℂ) {p : ℕ}
    {v : ℝ → (Fin n → ℝ) → ℂ} (hv : Vanish K (p + 1 + 1) v) :
    Vanish K p (fun s => lapA A (v s)) := by
  have h : ∀ j m, Vanish K p (fun s x => A⁻¹ j m * coordDeriv (coordDeriv (v s) j) m x) := by
    intro j m
    have h1 := vanish_coordDeriv hK j hv
    have h2 := vanish_coordDeriv hK m h1
    exact vanish_mul (c := fun _ _ => A⁻¹ j m) contDiff_const h2
  exact vanish_sum univ fun j _ => vanish_sum univ fun m _ => h j m

theorem vanish_iterate_lapA (hK : IsClosed K) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (ν : ℕ) {p : ℕ} {v : ℝ → (Fin n → ℝ) → ℂ}, Vanish K (p + 2 * ν) v →
      Vanish K p (fun s => (lapA A)^[ν] (v s))
  | 0, p, v, hv => hv
  | ν + 1, p, v, hv => by
    have h := vanish_lapA hK A (p := p + 2 * ν) (v := v)
      (by rwa [show p + 2 * ν + 1 + 1 = p + 2 * (ν + 1) by ring])
    exact vanish_iterate_lapA hK A ν h

/-- If `v` vanishes to order `q > 2ν`, then `(Δ_A^ν v)(0) = 0`. -/
theorem iterate_lapA_apply_zero (hK : IsClosed K) (A : Matrix (Fin n) (Fin n) ℂ) {q ν : ℕ}
    {v : ℝ → (Fin n → ℝ) → ℂ} (hv : Vanish K q v) (h : 2 * ν < q) (s : ℝ) :
    (lapA A)^[ν] (v s) 0 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 + 2 * ν := ⟨q - 2 * ν - 1, by omega⟩
  exact (vanish_iterate_lapA hK A ν hv).apply_zero s

/-! ## Collecting powers of `τ` -/

/-- Reindexing `ν = j + μ`: if `c μ ν = 0` whenever `2ν < 3μ`, then
`Σ_{μ ≤ T} (iτ)^μ/μ! Σ_{ν ≤ k+μ} τ^{-ν} c μ ν = Σ_{j ≤ k} τ^{-j} Σ_{μ ≤ 2j} i^μ/μ! c μ (j+μ)`
for `2k ≤ T`. -/
theorem sum_collect (c : ℕ → ℕ → ℂ) (hc : ∀ μ ν, 2 * ν < 3 * μ → c μ ν = 0) (k T : ℕ)
    (hT : 2 * k ≤ T) {τ : ℝ} (hτ : τ ≠ 0) :
    ∑ μ ∈ range (T + 1), (I * τ) ^ μ / (μ.factorial : ℂ) *
        ∑ ν ∈ range (k + μ + 1), ((τ⁻¹ ^ ν : ℝ) : ℂ) * c μ ν =
      ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
        ∑ μ ∈ range (2 * j + 1), I ^ μ / (μ.factorial : ℂ) * c μ (j + μ) := by
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have step : ∀ μ, (I * τ) ^ μ / (μ.factorial : ℂ) *
      ∑ ν ∈ range (k + μ + 1), ((τ⁻¹ ^ ν : ℝ) : ℂ) * c μ ν =
      ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * (I ^ μ / (μ.factorial : ℂ) * c μ (j + μ)) := by
    intro μ
    rw [show k + μ + 1 = μ + (k + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := range μ) fun ν hν => by
      rw [hc μ ν (by simp at hν; omega), mul_zero], zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : (μ.factorial : ℂ) ≠ 0 := by exact_mod_cast μ.factorial_ne_zero
    push_cast
    rw [add_comm μ j, pow_add, mul_pow]
    field_simp
    rw [← mul_pow, mul_one_div_cancel hτc, one_pow, one_mul]
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hjT : 2 * j + 1 ≤ T + 1 := by simp at hj; omega
  rw [show T + 1 = (2 * j + 1) + (T + 1 - (2 * j + 1)) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range (T + 1 - (2 * j + 1))) fun μ _ => by
    rw [hc _ _ (by omega), mul_zero], add_zero]

/-! ## Hörmander's operators `L_j` -/

/-- `L_j u = Σ_{μ ≤ 2j} i^μ/μ! (i/2)^{j+μ}/(j+μ)! (Δ_A^{j+μ}(g^μ u))(0)` at the critical point `0`
of `φ`, with `A = φ''(0)` and `g = φ - ⟨A x, x⟩/2` (`phaseRem`). -/
noncomputable def statL (φ u : (Fin n → ℝ) → ℂ) (j : ℕ) : ℂ :=
  ∑ μ ∈ range (2 * j + 1), I ^ μ / (μ.factorial : ℂ) *
    ((I / 2) ^ (j + μ) / ((j + μ).factorial : ℂ) *
      (lapA (hessMat φ 0))^[j + μ] (fun x => phaseRem φ x ^ μ * u x) 0)

section Phase

variable {φ : (Fin n → ℝ) → ℂ}

/-- **Local stationary phase to every order** (Hörmander, Theorem 7.7.5, smooth data). Let `φ`
be smooth with `φ(0) = 0`, `dφ(0) = 0`, `Im φ ≥ 0` on `ball 0 r` and `det A ≠ 0` for `A = φ''(0)`.
Then for some `0 < δ < r`, every smooth `u` supported in `closedBall 0 δ` and every `k`,
`∫ u e^{iτφ} = (2π/τ)^{n/2} invSqrtDet(-iA) Σ_{j ≤ k} τ^{-j} L_j u + O(τ^{-n/2-k-1})`. -/
theorem stationary_phase_local_expansion (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (hφ1 : fderiv ℝ φ 0 = 0) {r : ℝ} (hr : 0 < r)
    (hIm : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) r, 0 ≤ (φ x).im) (hdet : (hessMat φ 0).det ≠ 0)
    (k : ℕ) :
    ∃ δ, 0 < δ ∧ δ < r ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u →
      tsupport u ⊆ Metric.closedBall 0 δ →
      (fun τ : ℝ => (∫ x, u x * cexp (I * τ * φ x)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • hessMat φ 0) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * statL φ u j) =O[atTop]
        fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
  obtain ⟨δ, hδ, hδr, hB⟩ := exists_bound_phaseFamily hφ hφ0 hφ1 hdet hr hIm
  refine ⟨δ, hδ, hδr, fun u hu hsupp => ?_⟩
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) δ) := isCompact_closedBall 0 δ
  have hA : (hessMat φ 0).IsSymm := hessMat_isSymm hφ 0
  have hQIm : ∀ x, 0 ≤ (qform (hessMat φ 0) x).im := im_qform_hessMat_nonneg hφ hφ0 hφ1 hr hIm
  have hus : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) hsupp
  have huK : ∀ x ∉ Metric.closedBall (0 : Fin n → ℝ) δ, u x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have hv := vanish_phaseRem_pow hφ hφ0 hφ1 hu huK
  set T := 2 * n + 2 * k + 2 with hT
  have hg : Continuous (phaseRem φ) := (contDiff_phaseRem hφ).continuous
  have hQc : Continuous (fun x => qform (hessMat φ 0) x / 2) :=
    ((contDiff_qform _).div_const 2).continuous
  have hFc : Continuous (fun p : (Fin n → ℝ) × ℝ => phaseFamily φ p.2 p.1) :=
    (hQc.comp continuous_fst).add ((continuous_ofReal.comp continuous_snd).mul
      (hg.comp continuous_fst))
  have hint_j : ∀ (τ : ℝ) (j : ℕ), Integrable (fun x => phaseRem φ x ^ j * u x *
      cexp (I * τ * (qform (hessMat φ 0) x / 2))) := by
    intro τ j
    refine Continuous.integrable_of_hasCompactSupport
      (((hg.pow j).mul hu.continuous).mul ((continuous_const.mul hQc).cexp)) ?_
    exact HasCompactSupport.intro hK fun x hx => by simp [huK x hx]
  have hRc : ∀ τ : ℝ, Continuous (fun x => ∫ s in (0 : ℝ)..1,
      (1 - (s : ℂ)) ^ T * cexp (I * τ * phaseFamily φ s x)) := fun τ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_const.sub (continuous_ofReal.comp continuous_snd)).pow T).mul
        ((continuous_const.mul hFc).cexp)) 0 1
  have hint_R : ∀ τ : ℝ, Integrable (fun x => phaseRem φ x ^ (T + 1) * u x *
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ T * cexp (I * τ * phaseFamily φ s x)) := by
    intro τ
    refine Continuous.integrable_of_hasCompactSupport
      (((hg.pow _).mul hu.continuous).mul (hRc τ)) ?_
    exact HasCompactSupport.intro hK fun x hx => by simp [huK x hx]
  set Q2 : ℝ → ℂ := fun τ => ∫ x, u x * cexp (I * τ * qform (hessMat φ 0) x / 2) with hQ2
  set J : ℕ → ℝ → ℂ := fun m τ => ∫ x, phaseRem φ x ^ m * u x *
    cexp (I * τ * (qform (hessMat φ 0) x / 2)) with hJ
  set R : ℝ → ℂ := fun τ => ∫ x, phaseRem φ x ^ (T + 1) * u x *
    ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ T * cexp (I * τ * phaseFamily φ s x) with hR
  set A := hessMat φ 0 with hAdef
  set lead : ℝ → ℂ := fun τ => ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) with hlead
  set c : ℕ → ℕ → ℂ := fun μ ν =>
    (I / 2) ^ ν / (ν.factorial : ℂ) * (lapA A)^[ν] (fun x => phaseRem φ x ^ μ * u x) 0 with hcdef
  have hc0 : ∀ μ ν, 2 * ν < 3 * μ → c μ ν = 0 := by
    intro μ ν h
    simp only [hcdef]
    rw [iterate_lapA_apply_zero hK.isClosed A (hv μ) h 0, mul_zero]
  set D : ℕ → ℝ → ℂ := fun μ τ =>
    J μ τ - lead τ * ∑ ν ∈ range (k + μ + 1), ((τ⁻¹ ^ ν : ℝ) : ℂ) * c μ ν with hD
  have hdecomp : ∀ τ : ℝ, 0 < τ → (∫ x, u x * cexp (I * τ * φ x)) -
      ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • hessMat φ 0) *
        ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * statL φ u j =
      ∑ μ ∈ range (T + 1), (I * τ) ^ μ / (μ.factorial : ℂ) * D μ τ +
        (I * τ) ^ (T + 1) / (T.factorial : ℂ) * R τ := by
    intro τ hτ
    have h1 : (∫ x, u x * cexp (I * τ * φ x)) =
        ∑ j ∈ range (T + 1), (I * τ) ^ j / (j.factorial : ℂ) * J j τ +
          (I * τ) ^ (T + 1) / (T.factorial : ℂ) * R τ := by
      simp_rw [expansion τ T u]
      rw [integral_add, integral_finsetSum]
      · simp_rw [integral_const_mul]
        rfl
      · exact fun j _ => (hint_j τ j).const_mul _
      · exact integrable_finsetSum _ fun j _ => (hint_j τ j).const_mul _
      · exact (hint_R τ).const_mul _
    have hcol := sum_collect c hc0 k T (by omega) hτ.ne'
    have e1 : ∑ μ ∈ range (T + 1), (I * τ) ^ μ / (μ.factorial : ℂ) * D μ τ =
        ∑ μ ∈ range (T + 1), (I * τ) ^ μ / (μ.factorial : ℂ) * J μ τ -
          lead τ * ∑ μ ∈ range (T + 1), (I * τ) ^ μ / (μ.factorial : ℂ) *
            ∑ ν ∈ range (k + μ + 1), ((τ⁻¹ ^ ν : ℝ) : ℂ) * c μ ν := by
      simp only [hD, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      ring
    rw [h1, e1, hcol]
    simp only [hlead, statL, hcdef]
    ring
  -- each `D μ` is `O(τ^{-n/2-k-μ-1})`
  have hterm : ∀ μ ∈ range (T + 1), (fun τ : ℝ => (I * τ) ^ μ / (μ.factorial : ℂ) * D μ τ)
      =O[atTop] fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
    intro μ _
    have hgu : ContDiff ℝ ∞ (fun x => phaseRem φ x ^ μ * u x) := (hv μ).contDiff_slice 0
    have hgus : HasCompactSupport (fun x => phaseRem φ x ^ μ * u x) :=
      HasCompactSupport.intro hK fun x hx => (hv μ).eq_zero 0 hx
    obtain ⟨C, τ₀, hτ₀, hC⟩ := quadratic_phase_expansion hA hQIm hdet hgu hgus (k + μ)
    refine Asymptotics.IsBigO.of_bound (C / (μ.factorial : ℝ)) ?_
    filter_upwards [eventually_ge_atTop τ₀] with τ hτ
    have hτp : 0 < τ := hτ₀.trans_le hτ
    have hDb : ‖D μ τ‖ ≤ C * τ ^ (-((n : ℝ) / 2) - ((k + μ : ℕ) : ℝ) - 1) := by
      have h := hC τ hτ
      convert h using 2
      simp only [hD, hJ, hlead, hcdef, mul_div_assoc]
    have hpow : τ ^ μ * τ ^ (-((n : ℝ) / 2) - ((k + μ : ℕ) : ℝ) - 1) =
        τ ^ (-((n : ℝ) / 2) - k - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτp]
      congr 1; push_cast; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hτp.le _)]
    simp only [norm_mul, norm_div, norm_pow, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hτp.le, Complex.norm_natCast]
    calc τ ^ μ / (μ.factorial : ℝ) * ‖D μ τ‖
        ≤ τ ^ μ / (μ.factorial : ℝ) *
          (C * τ ^ (-((n : ℝ) / 2) - ((k + μ : ℕ) : ℝ) - 1)) := by gcongr
      _ = C / (μ.factorial : ℝ) * τ ^ (-((n : ℝ) / 2) - k - 1) := by rw [← hpow]; ring
  have hR_fubini : ∀ τ : ℝ, R τ = ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ T *
      ∫ x, phaseRem φ x ^ (T + 1) * u x * cexp (I * τ * phaseFamily φ s x) := by
    intro τ
    set G : (Fin n → ℝ) → ℝ → ℂ := fun x s => (sBump s : ℂ) * ((1 - (s : ℂ)) ^ T *
      (phaseRem φ x ^ (T + 1) * u x * cexp (I * τ * phaseFamily φ s x))) with hG
    have hGc : Continuous (Function.uncurry G) :=
      (continuous_ofReal.comp (sBump.continuous.comp continuous_snd)).mul
        (((continuous_const.sub (continuous_ofReal.comp continuous_snd)).pow T).mul
          ((((hg.comp continuous_fst).pow _).mul (hu.continuous.comp continuous_fst)).mul
            ((continuous_const.mul hFc).cexp)))
    have hGs : HasCompactSupport (Function.uncurry G) := by
      refine HasCompactSupport.intro (hK.prod (isCompact_closedBall (1 / 2 : ℝ) 1))
        fun p hp => ?_
      show G p.1 p.2 = 0
      by_cases h1 : p.1 ∈ Metric.closedBall (0 : Fin n → ℝ) δ
      · have h2 : p.2 ∉ Metric.closedBall (1 / 2 : ℝ) 1 := fun h2 => hp ⟨h1, h2⟩
        have h3 : sBump p.2 = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          rw [ContDiffBump.tsupport_eq]
          exact h2
        simp [hG, h3]
      · simp [hG, huK _ h1]
    have hsw := integral_integral_swap_of_hasCompactSupport hGc hGs (μ := volume)
      (ν := volume.restrict (Ioc (0 : ℝ) 1))
    have hL : R τ = ∫ x, ∫ s in Ioc (0 : ℝ) 1, G x s := by
      simp only [hR]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hG, sBump_eq_one (Ioc_subset_Icc_self hs), ofReal_one, one_mul]
      ring
    rw [hL, hsw, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hG, sBump_eq_one (Ioc_subset_Icc_self hs), ofReal_one, one_mul]
    rw [integral_const_mul]
  have h₃ : (fun τ : ℝ => (I * τ) ^ (T + 1) / (T.factorial : ℂ) * R τ) =O[atTop]
      fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
    obtain ⟨C, hC⟩ := hB (3 * (T + 1)) (hv (T + 1))
    have hp : 3 * (T + 1) / 2 = 3 * n + 3 * k + 4 := by omega
    have hRb : ∀ τ : ℝ, 1 ≤ τ → ‖R τ‖ ≤ max C 0 * (τ ^ (3 * n + 3 * k + 4))⁻¹ := by
      intro τ hτ
      rw [hR_fubini τ]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := max C 0 * (τ ^ (3 * n + 3 * k + 4))⁻¹) (f := fun s : ℝ => (1 - (s : ℂ)) ^ T *
          ∫ x, phaseRem φ x ^ (T + 1) * u x * cexp (I * τ * phaseFamily φ s x)) ?_
      · rw [sub_zero, abs_one, mul_one] at hb
        exact hb
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have h1 : ‖(1 - (s : ℂ)) ^ T‖ ≤ 1 := by
        rw [norm_pow]
        apply pow_le_one₀ (norm_nonneg _)
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs'.2])]
        linarith [hs'.1]
      have h2 := hC s hs' τ hτ
      rw [hp] at h2
      have hτ0 : 0 ≤ (τ ^ (3 * n + 3 * k + 4))⁻¹ := by positivity
      rw [norm_mul]
      calc ‖(1 - (s : ℂ)) ^ T‖ *
            ‖∫ x, phaseRem φ x ^ (T + 1) * u x * cexp (I * τ * phaseFamily φ s x)‖
          ≤ 1 * (max C 0 * (τ ^ (3 * n + 3 * k + 4))⁻¹) := by
            gcongr
            exact h2.trans (by gcongr; exact le_max_left _ _)
        _ = max C 0 * (τ ^ (3 * n + 3 * k + 4))⁻¹ := one_mul _
    refine Asymptotics.IsBigO.of_bound (max C 0 / (T.factorial : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    have hτp : 0 < τ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hτp.le _)]
    simp only [norm_mul, norm_div, norm_pow, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hτp.le, Complex.norm_natCast]
    have hpow : τ ^ (T + 1) * (τ ^ (3 * n + 3 * k + 4))⁻¹ ≤ τ ^ (-((n : ℝ) / 2) - k - 1) := by
      rw [show T + 1 = 2 * n + 2 * k + 3 by omega, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg hτp.le, ← Real.rpow_add hτp]
      apply Real.rpow_le_rpow_of_exponent_le hτ
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hC0 : 0 ≤ max C 0 / (T.factorial : ℝ) := by positivity
    calc τ ^ (T + 1) / (T.factorial : ℝ) * ‖R τ‖
        ≤ τ ^ (T + 1) / (T.factorial : ℝ) * (max C 0 * (τ ^ (3 * n + 3 * k + 4))⁻¹) := by
          gcongr
          exact hRb τ hτ
      _ = max C 0 / (T.factorial : ℝ) * (τ ^ (T + 1) * (τ ^ (3 * n + 3 * k + 4))⁻¹) := by ring
      _ ≤ max C 0 / (T.factorial : ℝ) * τ ^ (-((n : ℝ) / 2) - k - 1) := by gcongr
  have hsum := (Asymptotics.IsBigO.fun_sum hterm).add h₃
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  exact (hdecomp τ hτ).symm

end Phase

/-! ## The operators `L_j` depend only on the germ of the amplitude -/

lemma coordDeriv_eventuallyEq {f h : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} (hfh : f =ᶠ[𝓝 x] h)
    (l : Fin n) : coordDeriv f l =ᶠ[𝓝 x] coordDeriv h l :=
  (hfh.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [coordDeriv, hy]

lemma lapA_eventuallyEq (A : Matrix (Fin n) (Fin n) ℂ) {f h : (Fin n → ℝ) → ℂ}
    {x : Fin n → ℝ} (hfh : f =ᶠ[𝓝 x] h) : lapA A f =ᶠ[𝓝 x] lapA A h := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ j m,
      coordDeriv (coordDeriv f j) m y = coordDeriv (coordDeriv h j) m y :=
    eventually_all.mpr fun j => eventually_all.mpr fun m =>
      coordDeriv_eventuallyEq (coordDeriv_eventuallyEq hfh j) m
  filter_upwards [hall] with y hy
  simp only [lapA, hy]

lemma iterate_lapA_eventuallyEq (A : Matrix (Fin n) (Fin n) ℂ) {x : Fin n → ℝ} :
    ∀ (ν : ℕ) {f h : (Fin n → ℝ) → ℂ}, f =ᶠ[𝓝 x] h → (lapA A)^[ν] f =ᶠ[𝓝 x] (lapA A)^[ν] h
  | 0, _, _, hfh => hfh
  | ν + 1, _, _, hfh => iterate_lapA_eventuallyEq A ν (lapA_eventuallyEq A hfh)

/-- `L_j u` depends only on the germ of `u` at `0`. -/
theorem statL_congr (φ : (Fin n → ℝ) → ℂ) {u v : (Fin n → ℝ) → ℂ} (huv : u =ᶠ[𝓝 0] v)
    (j : ℕ) : statL φ u j = statL φ v j := by
  unfold statL
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : (fun x => phaseRem φ x ^ μ * u x) =ᶠ[𝓝 0] fun x => phaseRem φ x ^ μ * v x :=
    huv.mono fun x hx => by simp only [hx]
  rw [(iterate_lapA_eventuallyEq _ (j + μ) h).eq_of_nhds]

/-- `L_j u = 0` for an amplitude that is flat at `0`. -/
theorem statL_eq_zero_of_flat {φ u : (Fin n → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hflat : ∀ m, iteratedFDeriv ℝ m u 0 = 0) (j : ℕ) :
    statL φ u j = 0 := by
  unfold statL
  refine Finset.sum_eq_zero fun μ _ => ?_
  have hv : Vanish (Set.univ : Set (Fin n → ℝ)) (2 * (j + μ) + 1) (fun _ x => u x) :=
    vanish_of_flat _ hu hflat fun x hx => absurd (Set.mem_univ x) hx
  have hg : Vanish (Set.univ : Set (Fin n → ℝ)) (2 * (j + μ) + 1)
      (fun _ x => phaseRem φ x ^ μ * u x) :=
    vanish_mul (c := fun _ x => phaseRem φ x ^ μ) (((contDiff_phaseRem hφ).pow μ).comp
      contDiff_snd) hv
  rw [iterate_lapA_apply_zero isClosed_univ _ hg (by omega) 0, mul_zero, mul_zero]

/-- `(τ^(n+k+2))⁻¹ ≤ τ^(-n/2-k-1)` for `τ ≥ 1`. -/
theorem inv_pow_le_rpow' {τ : ℝ} {k : ℕ} (hτ : 1 ≤ τ) :
    (τ ^ (n + k + 2))⁻¹ ≤ τ ^ (-((n : ℝ) / 2) - k - 1) := by
  have hτp : 0 < τ := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_neg hτp.le]
  apply Real.rpow_le_rpow_of_exponent_le hτ
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The boundary case to every order: an amplitude near a nondegenerate critical point that is not
an interior point of its support is flat there, and its integral is `O(τ^{-n/2-k-1})`, assuming
`Im φ ≥ 0` only on the support. -/
theorem stationary_phase_local_boundary_expansion {φ : (Fin n → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφ1 : fderiv ℝ φ 0 = 0) (hdet : (hessMat φ 0).det ≠ 0) (k : ℕ) :
    ∃ δ, 0 < δ ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u →
      tsupport u ⊆ Metric.closedBall 0 δ → 0 ∉ interior (tsupport u) →
      (∀ x ∈ tsupport u, 0 ≤ (φ x).im) →
      (fun τ : ℝ => ∫ x, u x * cexp (I * τ * φ x)) =O[atTop]
        fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
  obtain ⟨δ, hδ, -, c, hc, hid⟩ := exists_phase_coeff hφ hφ1 hdet one_pos
  refine ⟨δ, hδ, fun u hu hsu h0 hIm => ?_⟩
  have hflat : ∀ m, iteratedFDeriv ℝ m u 0 = 0 := fun m =>
    iteratedFDeriv_eq_zero_of_mem_closure_compl hu
      (by rwa [closure_compl, mem_compl_iff]) m
  have hKc : IsCompact (tsupport u) :=
    (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport u) hsu
  have hv : Vanish (tsupport u) (2 * n + 2 * k + 4) (fun _ x => u x) :=
    vanish_of_flat _ hu hflat fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hF1 : phaseFamily φ 1 = φ := funext phaseFamily_one
  obtain ⟨C, hC⟩ := exists_bound_vanish hKc (F := fun _ => φ) (fun _ => hφ)
    (fun _ _ x hx => hIm x hx) (c := fun j l _ x => c j l 1 x)
    (fun j l => (hc j l).comp (contDiff_const (c := (1 : ℝ)) |>.prodMk contDiff_snd))
    (fun _ _ x hx j => by
      have := hid 1 ⟨zero_le_one, le_rfl⟩ x (hsu hx) j
      rwa [hF1] at this)
    (2 * n + 2 * k + 4) hv
  have hk : (2 * n + 2 * k + 4) / 2 = n + k + 2 := by omega
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩ 1 le_rfl)
    simpa using this
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with τ hτ
  have := hC 0 ⟨le_rfl, zero_le_one⟩ τ hτ
  rw [hk] at this
  refine this.trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  exact mul_le_mul_of_nonneg_left (inv_pow_le_rpow' hτ) hC0

/-- **Stationary phase to every order** (`Fin n → ℝ` form; Hörmander, Theorem 7.7.5, smooth
data). `φ` smooth with `Im φ ≥ 0` on the support of the smooth, compactly supported amplitude
`a`; the critical points in the support (`Im φ = 0`, `dφ = 0`) form the finite set `K` and are
nondegenerate. Then for every `k`,
`∫ a e^{iτφ} = Σ_{x₀ ∈ K} e^{iτφ(x₀)} (2π/τ)^{n/2} det(−iH(x₀))^{-1/2} Σ_{j ≤ k} τ^{-j} L_j a(x₀)
  + O(τ^{-n/2-k-1})`,
with `L_j a(x₀) = statL (recentre φ x₀) (a(x₀ + ·)) j` Hörmander's operators at `x₀`. Theorem 7.7.5
has one critical point `x_s` and allows `x_s` outside the support (then the integral is
`O(τ^{-∞})` and every `L_j a(x_s) = 0`); here the sum runs over the critical points in the
support, and those on its boundary contribute `0`. The remainder is not uniform in `a`, and `φ`,
`a` are smooth where Hörmander assumes `f ∈ C^{3k+1}`, `u ∈ C_0^{2k}`. -/
theorem stationary_phase_pi_expansion {φ a : (Fin n → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hIm : ∀ x ∈ tsupport a, 0 ≤ (φ x).im)
    (K : Finset (Fin n → ℝ))
    (hK : ∀ x ∈ tsupport a, ((φ x).im = 0 ∧ fderiv ℝ φ x = 0) ↔ x ∈ K)
    (hKs : ∀ x ∈ K, x ∈ tsupport a) (hnd : ∀ x ∈ K, (-I • hessMat φ x).det ≠ 0) (k : ℕ) :
    (fun τ : ℝ => (∫ x, a x * cexp (I * τ * φ x)) -
        ∑ x₀ ∈ K, cexp (I * τ * φ x₀) * ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) *
          invSqrtDet (-I • hessMat φ x₀) *
            ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * statL (recentre φ x₀) (fun y => a (x₀ + y)) j)
      =O[atTop] fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
  have hcrit : ∀ x₀ ∈ K, (φ x₀).im = 0 ∧ fderiv ℝ φ x₀ = 0 := fun x₀ hx =>
    (hK x₀ (hKs x₀ hx)).2 hx
  have hloc : ∀ x₀ ∈ K, ∃ δ, 0 < δ ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u →
      tsupport u ⊆ Metric.closedBall 0 δ → (∀ y ∈ tsupport u, x₀ + y ∈ tsupport a) →
      (fun τ : ℝ => (∫ y, u y * cexp (I * τ * recentre φ x₀ y)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • hessMat φ x₀) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * statL (recentre φ x₀) u j) =O[atTop]
        fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
    intro x₀ hx
    have hdet : (hessMat (recentre φ x₀) 0).det ≠ 0 := by
      rw [hessMat_recentre]
      intro h
      apply hnd x₀ hx
      rw [Matrix.det_smul, h, mul_zero]
    have hφ1 : fderiv ℝ (recentre φ x₀) 0 = 0 := by
      rw [fderiv_recentre, add_zero]
      exact (hcrit x₀ hx).2
    have hImr : ∀ y, x₀ + y ∈ tsupport a → 0 ≤ (recentre φ x₀ y).im := fun y hy => by
      simp only [recentre, sub_im, (hcrit x₀ hx).1, sub_zero]
      exact hIm _ hy
    by_cases hint : x₀ ∈ interior (tsupport a)
    · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hint
      have hIm' : ∀ y ∈ Metric.ball (0 : Fin n → ℝ) r, 0 ≤ (recentre φ x₀ y).im :=
        fun y hy => hImr y (interior_subset (hrU (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          simpa using hy)))
      obtain ⟨δ, hδ, -, hδu⟩ := stationary_phase_local_expansion (contDiff_recentre hφ x₀)
        (recentre_zero φ x₀) hφ1 hr hIm' hdet k
      exact ⟨δ, hδ, fun u hu hsu _ => by simpa only [hessMat_recentre] using hδu u hu hsu⟩
    · obtain ⟨δ, hδ, hδu⟩ := stationary_phase_local_boundary_expansion (contDiff_recentre hφ x₀)
        hφ1 hdet k
      refine ⟨δ, hδ, fun u hu hsu hsa => ?_⟩
      have h0 : 0 ∉ interior (tsupport u) := fun h0 => hint (by
        have h1 := interior_mono
          (show tsupport u ⊆ (Homeomorph.addLeft x₀) ⁻¹' tsupport a from
            fun y hy => by simpa using hsa y hy) h0
        rw [← Homeomorph.preimage_interior] at h1
        simpa using h1)
      have hflat : ∀ m, iteratedFDeriv ℝ m u 0 = 0 := fun m =>
        iteratedFDeriv_eq_zero_of_mem_closure_compl hu
          (by rwa [closure_compl, mem_compl_iff]) m
      refine (hδu u hu hsu h0 fun y hy => hImr y (hsa y hy)).congr_left fun τ => ?_
      simp only [statL_eq_zero_of_flat (contDiff_recentre hφ x₀) hu hflat, mul_zero,
        Finset.sum_const_zero, sub_zero]
  choose! δ hδ hδu using hloc
  obtain ⟨χ, hχs, hχt, hχ1, hχn, hrem⟩ := integral_localise_nhds hφ ha hc hIm K
    (fun x hx h1 h2 => (hK x hx).1 ⟨h1, h2⟩) hKs δ hδ
  obtain ⟨C, hC⟩ := hrem (n + k + 2)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 1 le_rfl)
    simpa using this
  have hR : (fun τ : ℝ => (∫ x, a x * cexp (I * τ * φ x)) -
      ∑ x₀ ∈ K, ∫ x, ((χ x₀ x : ℂ) * a x) * cexp (I * τ * φ x)) =O[atTop]
      fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    refine (hC τ hτ).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (inv_pow_le_rpow' hτ) hC0
  have hP : ∀ x₀ ∈ K, (fun τ : ℝ => (∫ x, ((χ x₀ x : ℂ) * a x) * cexp (I * τ * φ x)) -
      cexp (I * τ * φ x₀) * ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) *
        invSqrtDet (-I • hessMat φ x₀) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * statL (recentre φ x₀) (fun y => a (x₀ + y)) j)
      =O[atTop] fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - k - 1) := by
    intro x₀ hx
    set u : (Fin n → ℝ) → ℂ := fun y => (χ x₀ (x₀ + y) : ℂ) * a (x₀ + y) with hu_def
    have htr : ContDiff ℝ ∞ fun y : Fin n → ℝ => x₀ + y := contDiff_const.add contDiff_id
    have hu : ContDiff ℝ ∞ u :=
      (ofRealCLM.contDiff.comp ((hχs x₀ hx).comp htr)).mul (ha.comp htr)
    have hsu : tsupport u ⊆ Metric.closedBall 0 (δ x₀) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      have hy' : x₀ + y ∈ Function.support (χ x₀) := fun h => hy (by simp [u, h])
      have hb := hχt x₀ hx (subset_tsupport _ hy')
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at hb
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb.le
    have hsa : ∀ y ∈ tsupport u, x₀ + y ∈ tsupport a := by
      intro y hy
      refine closure_minimal (t := (fun y => x₀ + y) ⁻¹' tsupport a) ?_
        ((isClosed_tsupport a).preimage htr.continuous) hy
      intro z hz
      exact subset_tsupport a fun h => hz (by simp [u, h])
    have hgerm : u =ᶠ[𝓝 0] fun y => a (x₀ + y) :=
      ((continuous_const.add continuous_id).tendsto' 0 x₀ (by simp)).eventually (hχn x₀ hx)
    have hstat : ∀ j, statL (recentre φ x₀) u j = statL (recentre φ x₀) (fun y => a (x₀ + y)) j :=
      fun j => statL_congr _ hgerm j
    have hint : ∀ τ : ℝ, (∫ x, ((χ x₀ x : ℂ) * a x) * cexp (I * τ * φ x)) =
        cexp (I * τ * φ x₀) * ∫ y, u y * cexp (I * τ * recentre φ x₀ y) := by
      intro τ
      rw [← integral_const_mul, ← integral_add_left_eq_self _ x₀]
      congr 1
      funext y
      simp only [u, recentre]
      rw [show I * τ * φ (x₀ + y) = I * τ * φ x₀ + I * τ * (φ (x₀ + y) - φ x₀) by ring,
        Complex.exp_add]
      ring
    have hnorm : ∀ τ : ℝ, ‖cexp (I * τ * φ x₀)‖ = 1 := by
      intro τ
      rw [Complex.norm_exp]
      simp [(hcrit x₀ hx).1]
    have hg := (hδu x₀ hx u hu hsu hsa).norm_left
    refine isBigO_norm_left.mp (hg.congr_left fun τ => ?_)
    rw [hint τ]
    simp only [hstat]
    rw [show ∀ e P r L A : ℂ, e * P - e * r * L * A = e * (P - r * L * A) by intros; ring,
      norm_mul, hnorm, one_mul]
  refine (hR.add (IsBigO.fun_sum hP)).congr_left fun τ => ?_
  simp only [Finset.sum_sub_distrib]
  ring



/-- **Stationary phase to every order** (Hörmander, Theorem 7.7.5, smooth data). `φ` smooth on
`ℝⁿ` (as `EuclideanSpace`) with `Im φ ≥ 0` on the support of the smooth, compactly supported
amplitude `a`; the critical points in the support (`Im φ = 0`, `dφ = 0`) form the finite set `K`
and are nondegenerate (`det(−iH) ≠ 0`). Then for every `k`,
`∫ a e^{iλφ} = Σ_{x₀ ∈ K} e^{iλφ(x₀)} (2π/λ)^{n/2} det(−iH(x₀))^{-1/2} Σ_{j ≤ k} λ^{-j} L_j a(x₀)
  + O(λ^{-n/2-k-1})`,
with `L_j a(x₀) = statL (recentre φ x₀) (a(x₀ + ·)) j` in coordinates (`ofEuc`). `L_0 a(x₀) = a(x₀)`
(`statL_zero`), and `k = 0` is `stationary_phase`. See `stationary_phase_pi_expansion` for the
comparison with Theorem 7.7.5. -/
theorem stationary_phase_expansion {φ a : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hIm : ∀ x ∈ tsupport a, 0 ≤ (φ x).im) (K : Finset (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ x ∈ tsupport a, ((φ x).im = 0 ∧ fderiv ℝ φ x = 0) ↔ x ∈ K)
    (hKs : ∀ x ∈ K, x ∈ tsupport a) (hnd : ∀ x ∈ K, (-I • hess φ x).det ≠ 0) (k : ℕ) :
    (fun lam : ℝ => (∫ x, a x * cexp (I * lam * φ x)) -
        ∑ x₀ ∈ K, cexp (I * lam * φ x₀) * ((2 * π / lam) ^ ((n : ℝ) / 2) : ℝ) *
          invSqrtDet (-I • hess φ x₀) *
            ∑ j ∈ range (k + 1), ((lam⁻¹ ^ j : ℝ) : ℂ) *
              statL (recentre (ofEuc φ) x₀.ofLp) (fun y => ofEuc a (x₀.ofLp + y)) j)
      =O[atTop] fun lam : ℝ => lam ^ (-((n : ℝ) / 2) - k - 1) := by
  have h := stationary_phase_pi_expansion (contDiff_ofEuc hφ)
    (contDiff_ofEuc ha) (hasCompactSupport_ofEuc hc) ?_ (K.image WithLp.ofLp) ?_ ?_ ?_ k
  · refine h.congr_left fun τ => ?_
    rw [integral_ofEuc (fun x => a x * cexp (I * τ * φ x)),
      Finset.sum_image (fun x _ y _ hxy => WithLp.ofLp_injective 2 hxy)]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x₀ _ => ?_)
    rw [hessMat_ofEuc]
    simp only [ofEuc, WithLp.toLp_ofLp]
  · intro x hx
    rw [tsupport_ofEuc] at hx
    exact hIm _ hx
  · intro x hx
    rw [tsupport_ofEuc] at hx
    rw [fderiv_ofEuc_eq_zero_iff, mem_image_ofLp]
    exact hK _ hx
  · intro x hx
    rw [mem_image_ofLp] at hx
    rw [tsupport_ofEuc]
    exact hKs _ hx
  · intro x hx
    rw [mem_image_ofLp] at hx
    rw [hessMat_ofEuc]
    exact hnd _ hx

end Lightlike.Oscillatory
