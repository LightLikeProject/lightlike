import Mathlib
import Lightlike.Lorentz.SL2RCasimir
import Lightlike.OperatorAlgebras.Spectral.Stone.Basic

/-!
# The Stone generators of the principal series on smooth compactly supported vectors

For the unitary principal series `P^{ε,iν}` of `SL(2,ℝ)` on `L²(ℝ)` (`piIso`, `piEquiv`) and a
smooth compactly supported function `f` (`TestFunction`), the Stone generators of the
one-parameter unitary groups `π(lower t)`, `π(upper t)`, `π(exp tH)` (`curveU`) exist at the class
of `f` and are `-i` times the pointwise derived actions `F = d/dx`, `E = (iν - 1) x - x² d/dx`,
`H = (1 - iν) + 2x d/dx` of `derivAlong` (Stone's convention `U(t) = e^{itA}`, `A = -i d/dt`). The
Casimir combination of these `L²` generators, `A_H²/4 + (A_E A_F + A_F A_E)/2`, applied to `f`
is `((1 + ν²)/4) f`; this is `-Ω` for the value `Ω = -(1 + ν²)/4` of `casimir_principal`.

## Main results

* `tendsto_eLpNorm_slope`: if `Φ t x` has a jointly continuous `t`-derivative `Φ' s x` and all of
  them are supported in a fixed interval `[-R, R]` for `|t| < δ`, then `t⁻¹ (Φ t - Φ 0) → Φ' 0`
  in `L²(ℝ)` as `t → 0`.
* `tendsto_generatorQuotient_act`: the same statement for the Stone difference quotient
  `(1/i)(π(γ t) f - f)/t` of a curve `γ` through `1`, with limit `-i Φ' 0`.
* `tendsto_generatorQuotient_lower`, `tendsto_generatorQuotient_upper`,
  `tendsto_generatorQuotient_expH`: the Stone quotients of `lower`, `upper` and `expH` converge
  in `L²(ℝ)` to `-i f'`, `-i ((iν - 1) x f - x² f')` and `-i ((1 - iν) f + 2x f')`; for all
  three at once `tendsto_generatorQuotient`, and in terms of `generator` the membership
  `toL2_mem_domain` and the value `generator_toL2`.
* `casimir_principal_L2`: for every test function `f`, the vectors `A_X f` lie in the domains of
  the generators applied to them, and `A_H² f/4 + (A_E A_F + A_F A_E) f/2 = ((1 + ν²)/4) f`
  in `L²(ℝ)`.

## Limits

Only the vectors of `L²(ℝ)` given by smooth compactly supported functions are treated: the
generators are computed on these vectors, which are not shown to form a core, and nothing is
said about the full domains of the generators, their self-adjointness on the test functions, or
the Casimir operator as an operator on a larger domain. The parameter `ν` is real (the unitary
principal series); the discrete series is not treated.
-/

open MeasureTheory Filter Topology Set Lightlike.OperatorAlgebras.Spectral.Stone
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2R

/-! ## A generic `L²` difference-quotient lemma -/

/-- **`L²` convergence of difference quotients with a uniform compact support.** Let
`Φ t x` be differentiable in `t` with derivative `Φ' s x`, jointly continuous in `(s, x)`, and
all supported in `x ∈ [-R, R]` for `|t| < δ`. Then the difference quotients
`t⁻¹ (Φ t - Φ 0)` converge to `Φ' 0` in `L²(ℝ)` as `t → 0`. -/
theorem tendsto_eLpNorm_slope (Φ Φ' : ℝ → ℝ → ℂ) {δ R : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ t, AEStronglyMeasurable (Φ t) volume)
    (hderiv : ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t x) (Φ' s x) s)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ' p.1 p.2) (Icc (-δ) δ ×ˢ Icc (-R) R))
    (hsupp : ∀ x, x ∉ Icc (-R) R → ∀ t, |t| < δ → Φ t x = 0)
    (hsupp' : ∀ x, x ∉ Icc (-R) R → Φ' 0 x = 0) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => (t : ℂ)⁻¹ * (Φ t x - Φ 0 x) - Φ' 0 x) 2 volume)
      (𝓝[≠] 0) (𝓝 0) := by
  set K : Set ℝ := Icc (-R) R with hK
  have hKc : IsCompact (Icc (-δ) δ ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  have hδ0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  set Ft : ℝ → ℝ → ℂ := fun t x => (t : ℂ)⁻¹ * (Φ t x - Φ 0 x) - Φ' 0 x with hFt
  have hΦ'0 : AEStronglyMeasurable (Φ' 0) volume := by
    have h1 : ContinuousOn (Φ' 0) K := by
      have : ContinuousOn (fun x : ℝ => Φ' (0 : ℝ) x) K :=
        hcont.comp (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x)).continuousOn
          (fun x hx => ⟨hδ0, hx⟩)
      exact this
    have h2 : Φ' 0 = K.indicator (Φ' 0) := by
      funext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupp' x hx]
    rw [h2]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      (h1.aestronglyMeasurable measurableSet_Icc)
  have hFt_meas : ∀ t, AEStronglyMeasurable (Ft t) volume := fun t =>
    (((hmeas t).sub (hmeas 0)).const_mul _).sub hΦ'0
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ x, ‖Ft t x‖ ≤ K.indicator (fun _ => 2 * C) x := by
    intro t ht0 htδ x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have ht' : t ∈ Icc (-δ) δ := ⟨by linarith [(abs_lt.1 htδ).1], (abs_lt.1 htδ).2.le⟩
      have hsub : uIcc 0 t ⊆ Icc (-δ) δ := uIcc_subset_Icc hδ0 ht'
      have hmv := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => Φ s x) (f' := fun s => Φ' s x) (C := C)
        (fun s hs => (hderiv x hx s (hsub hs)).hasDerivWithinAt)
        (fun s hs => hC (s, x) ⟨hsub hs, hx⟩) left_mem_uIcc right_mem_uIcc
      have h1 : ‖(t : ℂ)⁻¹ * (Φ t x - Φ 0 x)‖ ≤ C := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hmv' : ‖Φ t x - Φ 0 x‖ ≤ C * |t| := by simpa [Real.norm_eq_abs] using hmv
        calc |t|⁻¹ * ‖Φ t x - Φ 0 x‖ ≤ |t|⁻¹ * (C * |t|) := by gcongr
          _ = C := by field_simp
      calc ‖Ft t x‖ ≤ ‖(t : ℂ)⁻¹ * (Φ t x - Φ 0 x)‖ + ‖Φ' 0 x‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add h1 (hC (0, x) ⟨hδ0, hx⟩)
        _ = 2 * C := by ring
    · rw [indicator_of_notMem hx]
      have h1 := hsupp x hx t htδ
      have h2 := hsupp x hx 0 (by simpa using hδ)
      simp [Ft, h1, h2, hsupp' x hx]
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hlim : Tendsto (fun t => ∫⁻ x, ‖Ft t x‖ₑ ^ (2 : ℝ)) (𝓝[≠] 0) (𝓝 (∫⁻ _ : ℝ, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (K.indicator fun _ => (ENNReal.ofReal (2 * C)) ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun t =>
        (hFt_meas t).enorm.pow_const _
    · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| < δ := by
        have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
        have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ := nhdsWithin_le_nhds (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
          simpa [Real.dist_eq] using ht)
        filter_upwards [h1, h2] with t a b using ⟨a, b⟩
      filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun x => ?_
      have hb := hbound t ht.1 ht.2 x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        rw [indicator_of_mem hx] at hb
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hb
      · rw [indicator_of_notMem hx] at hb ⊢
        have : Ft t x = 0 := norm_le_zero_iff.1 hb
        simp [this]
    · rw [lintegral_indicator_const hK_meas]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (by rw [hK, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    · refine Filter.Eventually.of_forall fun x => ?_
      have hlimx : Tendsto (fun t => Ft t x) (𝓝[≠] 0) (𝓝 0) := by
        by_cases hx : x ∈ K
        · have h := ((hderiv x hx 0 hδ0).tendsto_slope_zero).sub_const (Φ' 0 x)
          rw [sub_self] at h
          refine h.congr fun t => ?_
          simp only [zero_add, hFt, Complex.real_smul, Complex.ofReal_inv]
        · refine tendsto_const_nhds.congr' ?_
          have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ := nhdsWithin_le_nhds (by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
            simpa [Real.dist_eq] using ht)
          filter_upwards [h2] with t ht
          have h1 := hsupp x hx t ht
          have h3 := hsupp x hx 0 (by simpa using hδ)
          simp [Ft, h1, h3, hsupp' x hx]
      have h' := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hlimx)
      rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h'
      exact h'
  rw [lintegral_zero] at hlim
  have hlim2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim2
  refine hlim2.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hFt_meas t)]
  norm_num

/-! ## Smooth compactly supported vectors -/

/-- A **test function**: a smooth complex function on `ℝ` with compact support, the vectors of
`L²(ℝ)` to which the Stone generators of the principal series are applied here. -/
structure TestFunction where
  /-- The underlying function. -/
  toFun : ℝ → ℂ
  /-- It is infinitely differentiable. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- It has compact support. -/
  compact : HasCompactSupport toFun

namespace TestFunction

variable (f : TestFunction)

/-- A test function is continuous. -/
lemma continuous : Continuous f.toFun := f.smooth.continuous

/-- A test function is differentiable. -/
lemma differentiable : Differentiable ℝ f.toFun := f.smooth.differentiable (by simp)

/-- The derivative of a test function is smooth. -/
lemma smooth_deriv : ContDiff ℝ ∞ (deriv f.toFun) := (contDiff_infty_iff_deriv.1 f.smooth).2

/-- The derivative of a test function is continuous. -/
lemma continuous_deriv : Continuous (deriv f.toFun) := f.smooth_deriv.continuous

/-- A test function vanishes off its topological support. -/
lemma eq_zero_of_notMem {x : ℝ} (hx : x ∉ tsupport f.toFun) : f.toFun x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

/-- The derivative of a test function vanishes off its topological support. -/
lemma deriv_eq_zero_of_notMem {x : ℝ} (hx : x ∉ tsupport f.toFun) : deriv f.toFun x = 0 :=
  deriv_of_notMem_tsupport hx

/-- The support of a test function lies in a symmetric interval `[-R, R]`, `R > 0`. -/
lemma exists_tsupport_subset : ∃ R : ℝ, 0 < R ∧ tsupport f.toFun ⊆ Icc (-R) R := by
  obtain ⟨C, hC⟩ := f.compact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have := hC hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  exact ⟨by linarith [(abs_le.1 this).1, le_max_left C 1], by linarith [(abs_le.1 this).2, le_max_left C 1]⟩

/-- The class of a test function in `L²(ℝ)`. -/
lemma memLp : MemLp f.toFun 2 volume := f.continuous.memLp_of_hasCompactSupport f.compact

/-- The vector of `L²(ℝ)` represented by a test function. -/
def toL2 : L2R := f.memLp.toLp f.toFun

/-- The class `f.toL2` is represented by `f`. -/
lemma coeFn_toL2 : (f.toL2 : ℝ → ℂ) =ᵐ[volume] f.toFun := f.memLp.coeFn_toLp

end TestFunction

/-- The derivative `F = d/dx` of a test function. -/
def TestFunction.dF (f : TestFunction) : TestFunction where
  toFun := deriv f.toFun
  smooth := f.smooth_deriv
  compact := f.compact.deriv

/-- The derived action `E = (iν - 1) x - x² d/dx` on a test function. -/
def TestFunction.dE (ν : ℝ) (f : TestFunction) : TestFunction where
  toFun := fun x : ℝ => (Complex.I * ν - 1) * x * f.toFun x - (x : ℂ) ^ 2 * deriv f.toFun x
  smooth := by
    have h1 := f.smooth
    have h2 := f.smooth_deriv
    have h3 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  compact := HasCompactSupport.intro f.compact fun x hx => by
    rw [f.eq_zero_of_notMem hx, f.deriv_eq_zero_of_notMem hx]; simp

/-- The derived action `H = (1 - iν) + 2x d/dx` on a test function. -/
def TestFunction.dH (ν : ℝ) (f : TestFunction) : TestFunction where
  toFun := fun x : ℝ => (1 - Complex.I * ν) * f.toFun x + 2 * x * deriv f.toFun x
  smooth := by
    have h1 := f.smooth
    have h2 := f.smooth_deriv
    have h3 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  compact := HasCompactSupport.intro f.compact fun x hx => by
    rw [f.eq_zero_of_notMem hx, f.deriv_eq_zero_of_notMem hx]; simp


/-! ## The one-parameter unitary groups -/

/-- The operator `π(g)` of the principal series as a unitary operator of `L²(ℝ)`. -/
def piEquiv (ε : ℤ) (ν : ℝ) (g : SL2R) : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective (piIso ε ν g) fun f =>
    ⟨piIso ε ν g⁻¹ f, by rw [← piIso_mul, mul_inv_cancel, piIso_one]⟩

/-- `piEquiv` is `piIso` on vectors. -/
lemma piEquiv_apply (ε : ℤ) (ν : ℝ) (g : SL2R) (f : L2R) : piEquiv ε ν g f = piIso ε ν g f := rfl

/-! ## The generator quotient on a vector with a uniform compact support -/

/-- **The Stone difference quotient of a one-parameter curve converges in `L²`** to `-i` times the
`t`-derivative at `0`. Let `Φ t` be representatives of `π(γ(t)) ψ`, differentiable in `t` with
derivative `Φ' s x`, jointly continuous, and supported in `[-R, R]` for `|t| < δ`; if `χ` is
represented by `-i Φ' 0`, then `(1/i)(π(γ(t)) ψ - ψ)/t → χ` as `t → 0`. -/
theorem tendsto_generatorQuotient_of_slope (ε : ℤ) (ν : ℝ) (γ : ℝ → SL2R) (ψ χ : L2R)
    (Φ Φ' : ℝ → ℝ → ℂ) {δ R : ℝ} (hδ : 0 < δ)
    (hψ : (ψ : ℝ → ℂ) =ᵐ[volume] Φ 0)
    (hU : ∀ t, (piEquiv ε ν (γ t) ψ : ℝ → ℂ) =ᵐ[volume] Φ t)
    (hχ : (χ : ℝ → ℂ) =ᵐ[volume] fun x => -Complex.I * Φ' 0 x)
    (hderiv : ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t x) (Φ' s x) s)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ' p.1 p.2) (Icc (-δ) δ ×ˢ Icc (-R) R))
    (hsupp : ∀ x, x ∉ Icc (-R) R → ∀ t, |t| < δ → Φ t x = 0)
    (hsupp' : ∀ x, x ∉ Icc (-R) R → Φ' 0 x = 0) :
    Tendsto (generatorQuotient (fun t => piEquiv ε ν (γ t)) ψ) (𝓝[≠] 0) (𝓝 χ) := by
  have hmeas : ∀ t, AEStronglyMeasurable (Φ t) volume := fun t =>
    (Lp.aestronglyMeasurable (piEquiv ε ν (γ t) ψ)).congr (hU t)
  have key := tendsto_eLpNorm_slope Φ Φ' hδ hmeas hderiv hcont hsupp hsupp'
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine key.congr fun t => ?_
  have hrep : (((generatorQuotient (fun t => piEquiv ε ν (γ t)) ψ t : L2R) : ℝ → ℂ) -
      (χ : ℝ → ℂ))
      =ᵐ[volume] (-Complex.I) • fun x => (t : ℂ)⁻¹ * (Φ t x - Φ 0 x) - Φ' 0 x := by
    filter_upwards [Lp.coeFn_smul (Complex.I * (t : ℂ))⁻¹ (piEquiv ε ν (γ t) ψ - ψ),
      Lp.coeFn_sub (piEquiv ε ν (γ t) ψ) ψ, hU t, hψ, hχ] with x e2 e3 e4 e5 e6
    rw [Pi.sub_apply]
    simp only [generatorQuotient]
    rw [e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, e6, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_inv, Complex.inv_I]
    ring
  rw [eLpNorm_congr_ae hrep, eLpNorm_const_smul, enorm_neg, ← ofReal_norm, Complex.norm_I]
  simp

/-! ## The generator quotient of `act` on a test function -/

/-- The identity of `SL(2,ℝ)` acts as the identity on functions. -/
lemma act_one (ε : ℤ) (ν : ℝ) (f : ℝ → ℂ) : act ε ν 1 f = f := by
  funext x; simp [act, mob, num, den]

/-- `lower 0` is the identity. -/
lemma lower_zero : lower 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [lower]

/-- `upper 0` is the identity. -/
lemma upper_zero : upper 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [upper]

/-- `expH 0` is the identity. -/
lemma expH_zero : expH 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [expH, diagSL]

/-- `π(g)` of the class of a test function is represented by `act g f`. -/
lemma coeFn_piEquiv_toL2 (ε : ℤ) (ν : ℝ) (g : SL2R) (f : TestFunction) :
    (piEquiv ε ν g f.toL2 : ℝ → ℂ) =ᵐ[volume] act ε ν g f.toFun := by
  have h1 := coeFn_piIso ε ν g f.toL2
  have h2 := ae_eq_comp_mob g f.coeFn_toL2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [piEquiv_apply, hx1]
  simp only [act]
  simp only [Function.comp_apply] at hx2
  rw [hx2]

/-- The class `c • g.toL2` is represented by `c · g`. -/
lemma coeFn_smul_toL2 (c : ℂ) (g : TestFunction) :
    ((c • g.toL2 : L2R) : ℝ → ℂ) =ᵐ[volume] fun x => c * g.toFun x := by
  filter_upwards [Lp.coeFn_smul c g.toL2, g.coeFn_toL2] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- **The `L²` generator quotient of a curve acting on a test function**: if `x ↦ act (γ t) f x`
is differentiable in `t` with a jointly continuous derivative `Φ' s x`, all supported in
`[-R, R]` for `|t| < δ`, and `χ` is represented by `-i Φ' 0`, then the Stone quotients of
`f` along `γ` converge to `χ` in `L²`. -/
theorem tendsto_generatorQuotient_act (ε : ℤ) (ν : ℝ) (γ : ℝ → SL2R) (hγ0 : γ 0 = 1)
    (f : TestFunction) (χ : L2R) (Φ' : ℝ → ℝ → ℂ) {δ R : ℝ} (hδ : 0 < δ)
    (hχ : (χ : ℝ → ℂ) =ᵐ[volume] fun x => -Complex.I * Φ' 0 x)
    (hderiv : ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc (-δ) δ,
      HasDerivAt (fun t => act ε ν (γ t) f.toFun x) (Φ' s x) s)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ' p.1 p.2) (Icc (-δ) δ ×ˢ Icc (-R) R))
    (hsupp : ∀ x, x ∉ Icc (-R) R → ∀ t, |t| < δ → act ε ν (γ t) f.toFun x = 0)
    (hsupp' : ∀ x, x ∉ Icc (-R) R → Φ' 0 x = 0) :
    Tendsto (generatorQuotient (fun t => piEquiv ε ν (γ t)) f.toL2) (𝓝[≠] 0) (𝓝 χ) :=
  tendsto_generatorQuotient_of_slope ε ν γ f.toL2 χ (fun t x => act ε ν (γ t) f.toFun x) Φ' hδ
    (by simpa [hγ0, act_one] using f.coeFn_toL2) (fun t => coeFn_piEquiv_toL2 ε ν (γ t) f)
    hχ hderiv hcont hsupp hsupp'

/-! ## The curve `lower` -/

/-- **The Stone generator of `lower`** on a test function: the quotients
`(1/i)(π(lower t) f - f)/t` converge in `L²` to `-i f'`. -/
theorem tendsto_generatorQuotient_lower (ε : ℤ) (ν : ℝ) (f : TestFunction) :
    Tendsto (generatorQuotient (fun t => piEquiv ε ν (lower t)) f.toL2) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • f.dF.toL2)) := by
  obtain ⟨R0, hR0, hsub⟩ := f.exists_tsupport_subset
  have hact : ∀ t x, act ε ν (lower t) f.toFun x = f.toFun (x + t) := by
    intro t x; simp [act, den_lower, mob_lower]
  refine tendsto_generatorQuotient_act ε ν lower lower_zero f _ (fun s x => deriv f.toFun (x + s))
    (δ := 1) (R := R0 + 1) one_pos ?_ ?_ ?_ ?_ ?_
  · refine (coeFn_smul_toL2 _ f.dF).trans (Filter.Eventually.of_forall fun x => ?_)
    simp [TestFunction.dF]
  · intro x _ s _
    simp only [hact]
    have h := (f.differentiable (x + s)).hasDerivAt.comp_const_add x s
    simpa using h
  · exact (f.continuous_deriv.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + p.1)).continuousOn
  · intro x hx t ht
    rw [hact]
    refine f.eq_zero_of_notMem fun h => hx ?_
    have h1 := hsub h
    have h2 := abs_lt.1 ht
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro x hx
    refine f.deriv_eq_zero_of_notMem fun h => hx ?_
    have h1 := hsub h
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-! ## The curve `expH` -/

/-- The action of `exp(tH)` is `e^{t(1 - iν)} f(e^{2t} x)`. -/
lemma act_expH (ε : ℤ) (ν : ℝ) (f : ℝ → ℂ) (t x : ℝ) :
    act ε ν (expH t) f x =
      Complex.exp (t * (1 - Complex.I * ν)) * f (Real.exp t * x * Real.exp t) := by
  rw [act, den_expH, mob_expH, mult_of_pos ε (ν : ℂ) (inv_pos.2 (Real.exp_pos t)), Real.log_inv,
    Real.log_exp]
  congr 2
  push_cast; ring

/-- **The Stone generator of `expH`** on a test function: the quotients
`(1/i)(π(exp(tH)) f - f)/t` converge in `L²` to `-i ((1 - iν) f + 2x f')`. -/
theorem tendsto_generatorQuotient_expH (ε : ℤ) (ν : ℝ) (f : TestFunction) :
    Tendsto (generatorQuotient (fun t => piEquiv ε ν (expH t)) f.toL2) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • (f.dH ν).toL2)) := by
  obtain ⟨R0, hR0, hsub⟩ := f.exists_tsupport_subset
  set E : ℝ := Real.exp 1 * Real.exp 1 with hE
  have hE1 : 1 ≤ E := by
    have := Real.one_le_exp (zero_le_one' ℝ)
    nlinarith
  have hf := f.continuous
  have hd := f.continuous_deriv
  set Φ' : ℝ → ℝ → ℂ := fun s x =>
    Complex.exp (s * (1 - Complex.I * ν)) *
      ((1 - Complex.I * ν) * f.toFun (Real.exp s * x * Real.exp s) +
        2 * ((Real.exp s * x * Real.exp s : ℝ) : ℂ) * deriv f.toFun (Real.exp s * x * Real.exp s))
    with hΦ'
  refine tendsto_generatorQuotient_act ε ν expH expH_zero f _ Φ'
    (δ := 1) (R := R0 * E) one_pos ?_ ?_ ?_ ?_ ?_
  · refine (coeFn_smul_toL2 _ (f.dH ν)).trans (Filter.Eventually.of_forall fun x => ?_)
    simp [TestFunction.dH, hΦ']
  · intro x _ s _
    simp only [act_expH]
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * (1 - Complex.I * ν)))
        (Complex.exp (s * (1 - Complex.I * ν)) * (1 - Complex.I * ν)) s := by
      have := (((hasDerivAt_id' s).ofReal_comp).mul_const (1 - Complex.I * ν)).cexp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t * x * Real.exp t)
        (2 * (Real.exp s * x * Real.exp s)) s :=
      (((Real.hasDerivAt_exp s).mul_const x).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
    have h3 := (f.differentiable (Real.exp s * x * Real.exp s)).hasDerivAt.scomp s h2
    refine (h1.mul h3).congr_deriv ?_
    simp only [hΦ', Complex.real_smul, Function.comp_apply]
    push_cast
    ring
  · have : Continuous fun p : ℝ × ℝ => Φ' p.1 p.2 := by
      simp only [hΦ']
      fun_prop
    exact this.continuousOn
  · intro x hx t ht
    rw [act_expH]
    have ht' := abs_lt.1 ht
    have hm : Real.exp t * x * Real.exp t ∉ tsupport f.toFun := by
      intro h
      apply hx
      have h1 := hsub h
      have ha : 0 < Real.exp (-t) * Real.exp (-t) := by positivity
      have haE : Real.exp (-t) * Real.exp (-t) ≤ E := by
        have : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        have h0 := (Real.exp_pos (-t)).le
        exact mul_le_mul this this h0 (Real.exp_pos 1).le
      have hxe : x = (Real.exp t * x * Real.exp t) * (Real.exp (-t) * Real.exp (-t)) := by
        have h5 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        calc x = x * (Real.exp t * Real.exp (-t)) * (Real.exp t * Real.exp (-t)) := by rw [h5]; ring
          _ = _ := by ring
      constructor
      · rw [hxe]; nlinarith [h1.1, h1.2]
      · rw [hxe]; nlinarith [h1.1, h1.2]
    rw [f.eq_zero_of_notMem hm]; simp
  · intro x hx
    have hm : x ∉ tsupport f.toFun := fun h => hx (by
      have h1 := hsub h
      constructor <;> nlinarith [h1.1, h1.2])
    simp [hΦ', f.eq_zero_of_notMem hm, f.deriv_eq_zero_of_notMem hm]

/-! ## The curve `upper` -/

/-- The multiplier of the unitary principal series vanishes at `0`. -/
lemma mult_zero_of_real (ε : ℤ) (ν : ℝ) : mult ε ν 0 = 0 := by
  have h : (Complex.I * ν - 1 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  simp [mult, Complex.zero_cpow h]

/-- The action of `upper t` at a point where `t x + 1 > 0`. -/
lemma act_upper_of_pos (ε : ℤ) (ν : ℝ) (f : ℝ → ℂ) {t x : ℝ} (h : 0 < t * x + 1) :
    act ε ν (upper t) f x =
      Complex.exp ((Real.log (t * x + 1) : ℝ) * (Complex.I * ν - 1)) * f (x / (t * x + 1)) := by
  rw [act, den_upper, mob_upper, mult_of_pos ε (ν : ℂ) h]

/-- For `|s| ≤ 1/(4R)` and `|x| ≤ 2R` one has `s x + 1 ≥ 1/2`. -/
lemma one_half_le_of_mem {R0 s x : ℝ} (hR0 : 0 < R0) (hs : s ∈ Icc (-(1 / (4 * R0))) (1 / (4 * R0)))
    (hx : x ∈ Icc (-(2 * R0)) (2 * R0)) : 1 / 2 ≤ s * x + 1 := by
  have h : |s * x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |s| * |x| ≤ (1 / (4 * R0)) * (2 * R0) :=
          mul_le_mul (abs_le.2 hs) (abs_le.2 hx) (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp; ring
  linarith [(abs_le.1 h).1]

/-- **The Stone generator of `upper`** on a test function: the quotients
`(1/i)(π(upper t) f - f)/t` converge in `L²` to `-i ((iν - 1) x f - x² f')`. -/
theorem tendsto_generatorQuotient_upper (ε : ℤ) (ν : ℝ) (f : TestFunction) :
    Tendsto (generatorQuotient (fun t => piEquiv ε ν (upper t)) f.toL2) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • (f.dE ν).toL2)) := by
  obtain ⟨R0, hR0, hsub⟩ := f.exists_tsupport_subset
  set δ : ℝ := 1 / (4 * R0) with hδ
  have hδpos : 0 < δ := by positivity
  set Φ' : ℝ → ℝ → ℂ := fun s x =>
    Complex.exp ((Real.log (s * x + 1) : ℝ) * (Complex.I * ν - 1)) *
      (f.dE ν).toFun (x / (s * x + 1)) with hΦ'
  have hpos : ∀ s ∈ Icc (-δ) δ, ∀ x ∈ Icc (-(2 * R0)) (2 * R0), 0 < s * x + 1 := fun s hs x hx =>
    lt_of_lt_of_le (by norm_num) (one_half_le_of_mem hR0 hs hx)
  refine tendsto_generatorQuotient_act ε ν upper upper_zero f _ Φ'
    (δ := δ) (R := 2 * R0) hδpos ?_ ?_ ?_ ?_ ?_
  · refine (coeFn_smul_toL2 _ (f.dE ν)).trans (Filter.Eventually.of_forall fun x => ?_)
    simp [hΦ']
  · intro x hx s hs
    have hu := hpos s hs x hx
    have hne : s * x + 1 ≠ 0 := hu.ne'
    have hL : HasDerivAt (fun t : ℝ => Real.log (t * x + 1)) (x / (s * x + 1)) s := by
      have := (((hasDerivAt_id' s).mul_const x).add_const 1).log hne
      simpa using this
    have hEx := (hL.ofReal_comp.mul_const (Complex.I * ν - 1)).cexp
    have hY : HasDerivAt (fun t : ℝ => x / (t * x + 1)) (-(x / (s * x + 1)) ^ 2) s := by
      have := (hasDerivAt_const s x).div (((hasDerivAt_id' s).mul_const x).add_const 1) hne
      refine this.congr_deriv ?_
      field_simp
      ring
    have hF := (f.differentiable (x / (s * x + 1))).hasDerivAt.scomp s hY
    have hprod := hEx.mul hF
    have hev : (fun t : ℝ => act ε ν (upper t) f.toFun x) =ᶠ[𝓝 s]
        fun t : ℝ => Complex.exp ((Real.log (t * x + 1) : ℝ) * (Complex.I * ν - 1)) *
          (f.toFun ∘ fun t : ℝ => x / (t * x + 1)) t := by
      have hopen : IsOpen {t : ℝ | 0 < t * x + 1} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hu] with t ht
      rw [act_upper_of_pos ε ν f.toFun ht]
      rfl
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [hΦ', Complex.real_smul, TestFunction.dE, Function.comp_apply]
    push_cast
    ring
  · have hpos' : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (-(2 * R0)) (2 * R0), p.1 * p.2 + 1 ≠ 0 :=
      fun p hp => (hpos p.1 hp.1 p.2 hp.2).ne'
    have hq : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2 + 1)
        (Icc (-δ) δ ×ˢ Icc (-(2 * R0)) (2 * R0)) := by fun_prop
    have hlog := hq.log hpos'
    have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.2 / (p.1 * p.2 + 1))
        (Icc (-δ) δ ×ˢ Icc (-(2 * R0)) (2 * R0)) := continuousOn_snd.div hq hpos'
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)).mul
        ((f.dE ν).continuous.comp_continuousOn hdiv)
  · intro x hx t ht
    have hx' : 2 * R0 < |x| := by
      by_contra hcon
      exact hx (abs_le.1 (not_lt.1 hcon) |> fun h => ⟨h.1, h.2⟩)
    by_cases h0 : t * x + 1 = 0
    · simp [act, den_upper, h0, mult_zero_of_real]
    · rw [act, den_upper, mob_upper]
      have hy : x / (t * x + 1) ∉ tsupport f.toFun := by
        intro hy
        have h1 := abs_le.2 (hsub hy)
        have hxy : x = x / (t * x + 1) * (t * x + 1) := (div_mul_cancel₀ x h0).symm
        have h2 : |x| ≤ R0 * (|t| * |x| + 1) := by
          calc |x| = |x / (t * x + 1)| * |t * x + 1| := by rw [← abs_mul, ← hxy]
            _ ≤ R0 * (|t| * |x| + 1) := by
              refine mul_le_mul h1 ?_ (abs_nonneg _) hR0.le
              calc |t * x + 1| ≤ |t * x| + |1| := abs_add_le _ _
                _ = |t| * |x| + 1 := by rw [abs_mul, abs_one]
        have h3 : |t| * |x| ≤ |x| / (4 * R0) := by
          calc |t| * |x| ≤ δ * |x| := by gcongr
            _ = |x| / (4 * R0) := by rw [hδ]; ring
        have h4 : R0 * (|t| * |x| + 1) ≤ |x| / 4 + R0 := by
          calc R0 * (|t| * |x| + 1) ≤ R0 * (|x| / (4 * R0) + 1) := by gcongr
            _ = |x| / 4 + R0 := by field_simp
        linarith
      rw [f.eq_zero_of_notMem hy]; simp
  · intro x hx
    have hm : x ∉ tsupport f.toFun := fun h => hx (by
      have h1 := hsub h
      constructor <;> linarith [h1.1, h1.2])
    simp [hΦ', TestFunction.dE, f.eq_zero_of_notMem hm, f.deriv_eq_zero_of_notMem hm]

/-! ## The three generators and the Casimir identity on `L²` -/

/-- The three basis elements of `sl(2,ℝ)`: `F` (the subgroup `lower`), `E` (`upper`) and `H`
(`expH`). -/
inductive Gen
  /-- The lower unipotent subgroup. -/
  | F
  /-- The upper unipotent subgroup. -/
  | E
  /-- The diagonal subgroup. -/
  | H

namespace Gen

/-- The one-parameter subgroup of `SL(2,ℝ)` generated by `F`, `E`, `H`. -/
def curve : Gen → ℝ → SL2R
  | .F => lower
  | .E => upper
  | .H => expH

/-- The derived action of `F`, `E`, `H` on test functions (`F = d/dx`,
`E = (iν - 1) x - x² d/dx`, `H = (1 - iν) + 2x d/dx`). -/
def apply (ν : ℝ) : Gen → TestFunction → TestFunction
  | .F => TestFunction.dF
  | .E => TestFunction.dE ν
  | .H => TestFunction.dH ν

end Gen

/-- **The one-parameter unitary group** `t ↦ π(γ(t))` of the principal series along the
subgroup of the generator `g`. -/
def curveU (ε : ℤ) (ν : ℝ) (g : Gen) : ℝ → (L2R ≃ₗᵢ[ℂ] L2R) := fun t => piEquiv ε ν (g.curve t)

/-- **The pointwise derived action** `d/dt|₀ (act (γ t) f)(x)` of `derivAlong` is the explicit
differential operator `g.apply ν`. -/
theorem derivAlong_apply (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction) (x : ℝ) :
    derivAlong (act ε ν) g.curve f.toFun x = (g.apply ν f).toFun x := by
  cases g
  · exact derivAlong_lower ε (ν : ℂ) (f.differentiable x)
  · exact derivAlong_upper ε (ν : ℂ) (f.differentiable x)
  · exact derivAlong_expH ε (ν : ℂ) (f.differentiable x)

/-- **The Stone generators of the principal series on a test function.** The quotients
`(1/i)(π(γ(t)) f - f)/t` along `lower`, `upper` and `expH` converge in `L²(ℝ)`, as `t → 0`, to
`-i` times the class of the pointwise derived action of `F`, `E`, `H` on `f`. -/
theorem tendsto_generatorQuotient (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction) :
    Tendsto (generatorQuotient (curveU ε ν g) f.toL2) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • (g.apply ν f).toL2)) := by
  cases g
  · exact tendsto_generatorQuotient_lower ε ν f
  · exact tendsto_generatorQuotient_upper ε ν f
  · exact tendsto_generatorQuotient_expH ε ν f

/-- **A test function lies in the domain of each Stone generator**, and the generator is
`-i` times the derived action: `A_γ f = -i (dπ(X) f)`. -/
theorem generator_toL2 (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction)
    (h : f.toL2 ∈ (generator (curveU ε ν g)).domain) :
    generator (curveU ε ν g) ⟨f.toL2, h⟩ = (-Complex.I) • (g.apply ν f).toL2 := by
  obtain ⟨h', hh'⟩ := (exists_generator_eq_iff (curveU ε ν g) f.toL2 _).2
    (tendsto_generatorQuotient ε ν g f)
  exact hh'

/-- Every test function lies in the domain of each Stone generator. -/
theorem toL2_mem_domain (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction) :
    f.toL2 ∈ (generator (curveU ε ν g)).domain :=
  ((exists_generator_eq_iff (curveU ε ν g) f.toL2 _).2 (tendsto_generatorQuotient ε ν g f)).1

/-- The generator is linear: it maps `c • f` to `c • (-i) (g f)`. -/
theorem generator_smul_toL2 (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction) (c : ℂ)
    (h : c • f.toL2 ∈ (generator (curveU ε ν g)).domain) :
    generator (curveU ε ν g) ⟨c • f.toL2, h⟩ = c • (-Complex.I) • (g.apply ν f).toL2 := by
  have hq : generatorQuotient (curveU ε ν g) (c • f.toL2) =
      fun t => c • generatorQuotient (curveU ε ν g) f.toL2 t :=
    funext fun t => generatorQuotient_smul _ c _ t
  obtain ⟨h', hh'⟩ := (exists_generator_eq_iff (curveU ε ν g) (c • f.toL2) _).2
    (by rw [hq]; exact (tendsto_generatorQuotient ε ν g f).const_smul c)
  exact hh'

/-- Every scalar multiple of a test function lies in the domain of each Stone generator. -/
lemma smul_toL2_mem_domain (ε : ℤ) (ν : ℝ) (g : Gen) (f : TestFunction) (c : ℂ) :
    c • f.toL2 ∈ (generator (curveU ε ν g)).domain :=
  Submodule.smul_mem _ c (toL2_mem_domain ε ν g f)

/-- The generator of a unitary group does not depend on the proof of domain membership: it
respects equality of the vectors. -/
lemma generator_congr (U : ℝ → (L2R ≃ₗᵢ[ℂ] L2R)) {v w : L2R} (hvw : v = w)
    (hv : v ∈ (generator U).domain) (hw : w ∈ (generator U).domain) :
    generator U ⟨v, hv⟩ = generator U ⟨w, hw⟩ := by
  subst hvw; rfl

/-- **The Casimir combination of the pointwise actions, on `L²`.** -/
lemma casimir_toL2 (ε : ℤ) (ν : ℝ) (f : TestFunction) :
    (1 / 4 : ℂ) • (Gen.H.apply ν (Gen.H.apply ν f)).toL2 +
        (1 / 2 : ℂ) • ((Gen.E.apply ν (Gen.F.apply ν f)).toL2 +
          (Gen.F.apply ν (Gen.E.apply ν f)).toL2) =
      (-(1 + (ν : ℂ) ^ 2) / 4) • f.toL2 := by
  refine Lp.ext ?_
  have hcas := fun x => casimir_principal (ε := ε) (ν := (ν : ℂ)) f.differentiable
    (f.smooth_deriv.differentiable (by simp)) x
  filter_upwards [Lp.coeFn_add ((1 / 4 : ℂ) • (Gen.H.apply ν (Gen.H.apply ν f)).toL2)
      ((1 / 2 : ℂ) • ((Gen.E.apply ν (Gen.F.apply ν f)).toL2 +
        (Gen.F.apply ν (Gen.E.apply ν f)).toL2)),
    Lp.coeFn_smul (1 / 4 : ℂ) (Gen.H.apply ν (Gen.H.apply ν f)).toL2,
    Lp.coeFn_smul (1 / 2 : ℂ) ((Gen.E.apply ν (Gen.F.apply ν f)).toL2 +
        (Gen.F.apply ν (Gen.E.apply ν f)).toL2),
    Lp.coeFn_add (Gen.E.apply ν (Gen.F.apply ν f)).toL2 (Gen.F.apply ν (Gen.E.apply ν f)).toL2,
    Lp.coeFn_smul (-(1 + (ν : ℂ) ^ 2) / 4) f.toL2,
    (Gen.H.apply ν (Gen.H.apply ν f)).coeFn_toL2, (Gen.E.apply ν (Gen.F.apply ν f)).coeFn_toL2,
    (Gen.F.apply ν (Gen.E.apply ν f)).coeFn_toL2, f.coeFn_toL2]
    with x e1 e2 e3 e4 e5 e6 e7 e8 e9
  rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4, Pi.add_apply, e5, Pi.smul_apply,
    e6, e7, e8, e9, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have eH : derivAlong (act ε ν) expH f.toFun = (Gen.H.apply ν f).toFun :=
    funext (derivAlong_apply ε ν Gen.H f)
  have eE : derivAlong (act ε ν) upper f.toFun = (Gen.E.apply ν f).toFun :=
    funext (derivAlong_apply ε ν Gen.E f)
  have eF : derivAlong (act ε ν) lower f.toFun = (Gen.F.apply ν f).toFun :=
    funext (derivAlong_apply ε ν Gen.F f)
  have hc := hcas x
  simp only [casimir, eH, eE, eF] at hc
  have hH : derivAlong (act ε ν) expH (Gen.H.apply ν f).toFun x =
      (Gen.H.apply ν (Gen.H.apply ν f)).toFun x := derivAlong_apply ε ν Gen.H _ x
  have hEF : derivAlong (act ε ν) upper (Gen.F.apply ν f).toFun x =
      (Gen.E.apply ν (Gen.F.apply ν f)).toFun x := derivAlong_apply ε ν Gen.E _ x
  have hFE : derivAlong (act ε ν) lower (Gen.E.apply ν f).toFun x =
      (Gen.F.apply ν (Gen.E.apply ν f)).toFun x := derivAlong_apply ε ν Gen.F _ x
  rw [hH, hEF, hFE] at hc
  linear_combination hc

/-- **The Casimir values of the principal series, on `L²(ℝ)`.** Let `A_H`, `A_E`, `A_F` be the
Stone generators (`A = -i d/dt`, `U(t) = e^{itA}`) of the one-parameter unitary groups
`π(exp tH)`, `π(upper t)`, `π(lower t)` of the principal series `P^{ε,iν}` on `L²(ℝ)`. For
every smooth compactly supported `f`, the vectors `f`, `A_H f`, `A_F f`, `A_E f` lie in the
domains in which they are used below, and
`A_H² f / 4 + (A_E A_F + A_F A_E) f / 2 = ((1 + ν²)/4) f`.
Since `A = -i dπ(X)`, this is `Ω = -(1 + ν²)/4` of `casimir_principal` for `Ω = H²/4 +
(EF + FE)/2` (the sign flips because `A_X A_Y = -dπ(X) dπ(Y)`). -/
theorem casimir_principal_L2 (ε : ℤ) (ν : ℝ) (f : TestFunction) :
    ∃ (hH : f.toL2 ∈ (generator (curveU ε ν .H)).domain)
      (hF : f.toL2 ∈ (generator (curveU ε ν .F)).domain)
      (hE : f.toL2 ∈ (generator (curveU ε ν .E)).domain)
      (hHH : generator (curveU ε ν .H) ⟨f.toL2, hH⟩ ∈ (generator (curveU ε ν .H)).domain)
      (hEF : generator (curveU ε ν .F) ⟨f.toL2, hF⟩ ∈ (generator (curveU ε ν .E)).domain)
      (hFE : generator (curveU ε ν .E) ⟨f.toL2, hE⟩ ∈ (generator (curveU ε ν .F)).domain),
      (1 / 4 : ℂ) • generator (curveU ε ν .H) ⟨generator (curveU ε ν .H) ⟨f.toL2, hH⟩, hHH⟩ +
          (1 / 2 : ℂ) • (generator (curveU ε ν .E) ⟨generator (curveU ε ν .F) ⟨f.toL2, hF⟩, hEF⟩ +
            generator (curveU ε ν .F) ⟨generator (curveU ε ν .E) ⟨f.toL2, hE⟩, hFE⟩) =
        ((1 + (ν : ℂ) ^ 2) / 4) • f.toL2 := by
  have hH := toL2_mem_domain ε ν .H f
  have hF := toL2_mem_domain ε ν .F f
  have hE := toL2_mem_domain ε ν .E f
  have gH := generator_toL2 ε ν .H f hH
  have gF := generator_toL2 ε ν .F f hF
  have gE := generator_toL2 ε ν .E f hE
  have hHH : generator (curveU ε ν .H) ⟨f.toL2, hH⟩ ∈ (generator (curveU ε ν .H)).domain := by
    rw [gH]; exact smul_toL2_mem_domain ε ν .H _ _
  have hEF : generator (curveU ε ν .F) ⟨f.toL2, hF⟩ ∈ (generator (curveU ε ν .E)).domain := by
    rw [gF]; exact smul_toL2_mem_domain ε ν .E _ _
  have hFE : generator (curveU ε ν .E) ⟨f.toL2, hE⟩ ∈ (generator (curveU ε ν .F)).domain := by
    rw [gE]; exact smul_toL2_mem_domain ε ν .F _ _
  refine ⟨hH, hF, hE, hHH, hEF, hFE, ?_⟩
  have e1 : generator (curveU ε ν .H) ⟨generator (curveU ε ν .H) ⟨f.toL2, hH⟩, hHH⟩ =
      (-Complex.I) • (-Complex.I) • (Gen.H.apply ν (Gen.H.apply ν f)).toL2 :=
    (generator_congr _ gH hHH (smul_toL2_mem_domain ε ν .H _ _)).trans
      (generator_smul_toL2 ε ν .H _ _ _)
  have e2 : generator (curveU ε ν .E) ⟨generator (curveU ε ν .F) ⟨f.toL2, hF⟩, hEF⟩ =
      (-Complex.I) • (-Complex.I) • (Gen.E.apply ν (Gen.F.apply ν f)).toL2 :=
    (generator_congr _ gF hEF (smul_toL2_mem_domain ε ν .E _ _)).trans
      (generator_smul_toL2 ε ν .E _ _ _)
  have e3 : generator (curveU ε ν .F) ⟨generator (curveU ε ν .E) ⟨f.toL2, hE⟩, hFE⟩ =
      (-Complex.I) • (-Complex.I) • (Gen.F.apply ν (Gen.E.apply ν f)).toL2 :=
    (generator_congr _ gE hFE (smul_toL2_mem_domain ε ν .F _ _)).trans
      (generator_smul_toL2 ε ν .F _ _ _)
  rw [e1, e2, e3]
  have hC := casimir_toL2 ε ν f
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
  simp only [smul_smul, hI]
  linear_combination (norm := module) (-1 : ℂ) • hC

end Lightlike.Lorentz.SL2R

end
