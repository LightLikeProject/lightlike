import Lightlike.FieldTheory.Legendre.FormalLegendre
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The first-order generating function of the quartic model from Gaussian moments

For the standard Gaussian measure `γ = N(0, 1)` and a source `J`, the quartic partition function
`Z(g, J) = ∫ exp(J x − g x⁴/4!) dγ(x)` has, to first order in `g`,
`Z(g, J) = Z₀(J) − g Z₁(J) + O(g²)` with `Z₀(J) = ∫ e^{Jx} dγ = e^{J²/2}` (`integral_exp_mul_gaussian`) and
`Z₁(J) = ∫ x⁴/4! e^{Jx} dγ = (J⁴ + 6J² + 3) e^{J²/2}/24` (`integral_pow_four_mul_exp_gaussian`, the fourth derivative of
the moment generating function `e^{J²/2}`). Hence `W = log Z = log Z₀ − g Z₁/Z₀ + O(g²)`:
`log Z₀(J) = J²/2` and `Z₁(J)/Z₀(J) = (J⁴ + 6J² + 3)/24`.

These are the two components of the dual-number generating function `quarticW = J²/2 − ε (J⁴ + 6J² + 3)/24`
of `FormalLegendre.lean`, `ε` the coupling with `ε² = 0`: evaluated at a real source `J`, its real part is `log Z₀(J)`
(`quarticW_fst_eval`) and its `ε`-part is `−Z₁(J)/Z₀(J)` (`quarticW_snd_eval`); its coefficients vanish beyond `J⁴`
(`coeff_quarticW_eq_zero`). So `quarticW` is `log Z` of the quartic integral to first order in the coupling, normalised
by the free Gaussian, and `legendre_quartic` computes the Legendre transform of this `W`.

The expansion of `Z(g, J)` itself is `quarticZ_first_order`: for `g ≥ 0`,
`|Z(g, J) − e^{J²/2} (1 − g (J⁴ + 6J² + 3)/24)| ≤ g² ∫ (x⁴/4!)² e^{Jx} dN(0, 1)`, from `0 ≤ e^{−a} − 1 + a ≤ a²` for
`a ≥ 0`. The integral diverges for `g < 0`, so the expansion is one-sided.
-/

open MeasureTheory ProbabilityTheory PowerSeries Real

namespace Lightlike.FieldTheory

/-- `t ↦ e^{t²/2}`, the moment generating function of `N(0, 1)`. -/
lemma mgf_id_gaussianReal_zero_one : mgf id (gaussianReal 0 1) = fun t => rexp (t ^ 2 / 2) := by
  rw [mgf_id_gaussianReal]
  funext t
  simp

/-- The derivative of `q(t) e^{t²/2}` is `(q′(t) + t q(t)) e^{t²/2}`. -/
lemma hasDerivAt_mul_exp_sq_half {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => q s * rexp (s ^ 2 / 2)) ((q' + t * q t) * rexp (t ^ 2 / 2)) t := by
  have h2 : HasDerivAt (fun s : ℝ => rexp (s ^ 2 / 2)) (rexp (t ^ 2 / 2) * (t * 2 / 2)) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 2
    norm_num
  convert hq.mul h2 using 1
  ring

/-- The fourth derivative of `e^{t²/2}` is `(t⁴ + 6t² + 3) e^{t²/2}`. -/
lemma iteratedDeriv_four_exp_sq_half (t : ℝ) :
    iteratedDeriv 4 (fun s : ℝ => rexp (s ^ 2 / 2)) t = (t ^ 4 + 6 * t ^ 2 + 3) * rexp (t ^ 2 / 2) := by
  have e1 : iteratedDeriv 1 (fun s : ℝ => rexp (s ^ 2 / 2)) = fun s => s * rexp (s ^ 2 / 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    funext s
    have := hasDerivAt_mul_exp_sq_half (q := fun _ => (1 : ℝ)) (t := s) (hasDerivAt_const s 1)
    simp only [one_mul, zero_add, mul_one] at this
    exact this.deriv
  have e2 : iteratedDeriv 2 (fun s : ℝ => rexp (s ^ 2 / 2)) = fun s => (s ^ 2 + 1) * rexp (s ^ 2 / 2) := by
    rw [iteratedDeriv_succ, e1]
    funext s
    have := hasDerivAt_mul_exp_sq_half (q := fun s : ℝ => s) (hasDerivAt_id' s)
    rw [this.deriv]
    ring
  have e3 : iteratedDeriv 3 (fun s : ℝ => rexp (s ^ 2 / 2)) =
      fun s => (s ^ 3 + 3 * s) * rexp (s ^ 2 / 2) := by
    rw [iteratedDeriv_succ, e2]
    funext s
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const 1
    rw [(hasDerivAt_mul_exp_sq_half hq).deriv]
    ring
  rw [iteratedDeriv_succ, e3]
  have hq : HasDerivAt (fun s : ℝ => s ^ 3 + 3 * s) (3 * t ^ 2 + 3) t := by
    convert (hasDerivAt_pow 3 t).add ((hasDerivAt_id' t).const_mul (3 : ℝ)) using 1
    norm_num
  rw [(hasDerivAt_mul_exp_sq_half hq).deriv]
  ring

/-- **The free generating function with a source**: `∫ e^{Jx} dN(0, 1)(x) = e^{J²/2}`. -/
theorem integral_exp_mul_gaussian (J : ℝ) : ∫ x, rexp (J * x) ∂(gaussianReal 0 1) = rexp (J ^ 2 / 2) := by
  have := congrFun mgf_id_gaussianReal_zero_one J
  simpa [mgf] using this

/-- **The fourth moment with a source**: `∫ x⁴ e^{Jx} dN(0, 1)(x) = (J⁴ + 6J² + 3) e^{J²/2}`, the fourth derivative of
the moment generating function. -/
theorem integral_pow_four_mul_exp_gaussian (J : ℝ) :
    ∫ x, x ^ 4 * rexp (J * x) ∂(gaussianReal 0 1) = (J ^ 4 + 6 * J ^ 2 + 3) * rexp (J ^ 2 / 2) := by
  have h := iteratedDeriv_mgf (X := id) (μ := gaussianReal 0 1) (t := J) (by simp) 4
  rw [mgf_id_gaussianReal_zero_one, iteratedDeriv_four_exp_sq_half] at h
  simpa using h.symm

/-- `q ε = inr q` in the dual numbers. -/
lemma qd_mul_gε (a : ℚ) : qd a * gε = TrivSqZeroExt.inr a := by
  show TrivSqZeroExt.inl a * TrivSqZeroExt.inr 1 = _
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

/-- The constant coefficient of `quarticW`: `−ε/8`. -/
lemma coeff_quarticW_zero : coeff 0 quarticW = -TrivSqZeroExt.inr (1 / 8 : ℚ) := by
  have h : coeff 0 quarticW = -(3 * e24) := by
    simp only [quarticW, map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
    ring
  rw [h, three_mul_e24, qd_mul_gε]

/-- The `J²` coefficient of `quarticW`: `1/2 − ε/4`. -/
lemma coeff_quarticW_two' :
    coeff 2 quarticW = TrivSqZeroExt.inl (1 / 2 : ℚ) - TrivSqZeroExt.inr (1 / 4 : ℚ) := by
  rw [coeff_quarticW_two, mul_comm, e24, ← mul_assoc, ofNat_mul_qd, qd_mul_gε]
  norm_num
  rfl

/-- The `J³` coefficient of `quarticW` vanishes. -/
lemma coeff_quarticW_three : coeff 3 quarticW = 0 := by
  simp only [quarticW, map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

/-- The `J⁴` coefficient of `quarticW`: `−ε/24`. -/
lemma coeff_quarticW_four : coeff 4 quarticW = -TrivSqZeroExt.inr (1 / 24 : ℚ) := by
  have h : coeff 4 quarticW = -e24 := by
    simp only [quarticW, map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
  rw [h, e24, qd_mul_gε]

/-- The coefficients of `quarticW` vanish beyond `J⁴`. -/
lemma coeff_quarticW_eq_zero {k : ℕ} (hk : 5 ≤ k) : coeff k quarticW = 0 := by
  simp only [quarticW, map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_C]
  simp [show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 4 by omega]

/-- **The real part of `quarticW` is the free `log Z`**: `Σₖ Re[Jᵏ]W · Jᵏ = J²/2 = log ∫ e^{Jx} dN(0, 1)`. -/
theorem quarticW_fst_eval (J : ℝ) :
    ∑ k ∈ Finset.range 5, (((coeff k quarticW).fst : ℚ) : ℝ) * J ^ k =
      Real.log (∫ x, rexp (J * x) ∂(gaussianReal 0 1)) := by
  rw [integral_exp_mul_gaussian, Real.log_exp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_quarticW_zero, coeff_quarticW_one,
    coeff_quarticW_two', coeff_quarticW_three, coeff_quarticW_four, TrivSqZeroExt.fst_neg,
    TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_zero]
  push_cast
  ring

/-- **The first-order part of `quarticW` is the quartic correction to `log Z`**: the `ε`-part of `quarticW` at `J` is
`−Z₁(J)/Z₀(J)`, `Z₁(J) = ∫ x⁴/4! e^{Jx} dN(0, 1)` and `Z₀(J) = ∫ e^{Jx} dN(0, 1)`: the coefficient of `g` in
`log ∫ e^{Jx − g x⁴/4!} dN(0, 1)` from the first-order expansion of `e^{−g x⁴/4!}`. -/
theorem quarticW_snd_eval (J : ℝ) :
    ∑ k ∈ Finset.range 5, (((coeff k quarticW).snd : ℚ) : ℝ) * J ^ k =
      -(∫ x, x ^ 4 / 24 * rexp (J * x) ∂(gaussianReal 0 1)) / ∫ x, rexp (J * x) ∂(gaussianReal 0 1) := by
  have h4 : ∫ x, x ^ 4 / 24 * rexp (J * x) ∂(gaussianReal 0 1) =
      (J ^ 4 + 6 * J ^ 2 + 3) * rexp (J ^ 2 / 2) / 24 := by
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, integral_pow_four_mul_exp_gaussian]
  rw [h4, integral_exp_mul_gaussian]
  have hpos := (Real.exp_pos (J ^ 2 / 2)).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_quarticW_zero, coeff_quarticW_one,
    coeff_quarticW_two', coeff_quarticW_three, coeff_quarticW_four, TrivSqZeroExt.snd_neg,
    TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero]
  field_simp
  push_cast
  ring

/-! ### The quartic integral to first order in the coupling -/

/-- `0 ≤ e^{-a} − 1 + a ≤ a²` for `a ≥ 0`. -/
lemma abs_exp_neg_sub_one_add_le {a : ℝ} (ha : 0 ≤ a) : |rexp (-a) - 1 + a| ≤ a ^ 2 := by
  rcases le_or_gt a 1 with h1 | h1
  · have := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rw [abs_neg, abs_of_nonneg ha]; exact h1)
    simpa [sub_neg_eq_add, neg_sq] using this
  · have h0 : 0 ≤ rexp (-a) - 1 + a := by linarith [Real.add_one_le_exp (-a)]
    rw [abs_of_nonneg h0]
    have : rexp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- Integrability of `xⁿ e^{Jx}` under `N(0, 1)`. -/
lemma integrable_pow_mul_exp_gaussian (n : ℕ) (J : ℝ) :
    Integrable (fun x => x ^ n * rexp (J * x)) (gaussianReal 0 1) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id) (μ := gaussianReal 0 1)
    (v := J) (by simp) n

/-- **The quartic partition function to first order in the coupling**: for `g ≥ 0`,
`|∫ e^{Jx − g x⁴/4!} dN(0, 1) − e^{J²/2} (1 − g (J⁴ + 6J² + 3)/24)| ≤ g² ∫ (x⁴/4!)² e^{Jx} dN(0, 1)`.
So `Z(g, J) = e^{W₀(J)} (1 + g W₁(J)) + O(g²)` as `g → 0⁺`, with `W₀ = J²/2` and `W₁ = −(J⁴ + 6J² + 3)/24` the real and
`ε`-parts of `quarticW` (`quarticW_fst_eval`, `quarticW_snd_eval`); `Z(g, J)` diverges for `g < 0`. -/
theorem quarticZ_first_order {g : ℝ} (hg : 0 ≤ g) (J : ℝ) :
    |∫ x, rexp (J * x - g * (x ^ 4 / 24)) ∂(gaussianReal 0 1) -
        rexp (J ^ 2 / 2) * (1 - g * ((J ^ 4 + 6 * J ^ 2 + 3) / 24))| ≤
      g ^ 2 * ∫ x, x ^ 8 / 576 * rexp (J * x) ∂(gaussianReal 0 1) := by
  have i0 := integrable_pow_mul_exp_gaussian 0 J
  have i4 := integrable_pow_mul_exp_gaussian 4 J
  have i8 := integrable_pow_mul_exp_gaussian 8 J
  simp only [pow_zero, one_mul] at i0
  have iZ : Integrable (fun x => rexp (J * x - g * (x ^ 4 / 24))) (gaussianReal 0 1) := by
    refine i0.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by nlinarith [pow_nonneg (sq_nonneg x) 2, sq_nonneg (x ^ 2)])
  have hlin : rexp (J ^ 2 / 2) * (1 - g * ((J ^ 4 + 6 * J ^ 2 + 3) / 24)) =
      ∫ x, (rexp (J * x) - g * (x ^ 4 / 24 * rexp (J * x))) ∂(gaussianReal 0 1) := by
    rw [integral_sub i0 ((i4.div_const 24).const_mul g |>.congr (Filter.Eventually.of_forall fun x => by
      simp only; ring)), integral_const_mul, integral_exp_mul_gaussian]
    have h4 : ∫ x, x ^ 4 / 24 * rexp (J * x) ∂(gaussianReal 0 1) =
        (J ^ 4 + 6 * J ^ 2 + 3) * rexp (J ^ 2 / 2) / 24 := by
      simp_rw [div_mul_eq_mul_div]
      rw [integral_div, integral_pow_four_mul_exp_gaussian]
    rw [h4]
    ring
  have iL : Integrable (fun x => rexp (J * x) - g * (x ^ 4 / 24 * rexp (J * x))) (gaussianReal 0 1) := by
    refine i0.sub ?_
    exact ((i4.div_const 24).const_mul g).congr (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [hlin, ← integral_sub iZ iL, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg _) ((i8.div_const 576).const_mul (g ^ 2) |>.congr
      (Filter.Eventually.of_forall fun x => by simp only; ring)) (Filter.Eventually.of_forall fun x => ?_))
  have ha : 0 ≤ g * (x ^ 4 / 24) := mul_nonneg hg (by positivity)
  have key := abs_exp_neg_sub_one_add_le ha
  have e : rexp (J * x - g * (x ^ 4 / 24)) - (rexp (J * x) - g * (x ^ 4 / 24 * rexp (J * x))) =
      rexp (J * x) * (rexp (-(g * (x ^ 4 / 24))) - 1 + g * (x ^ 4 / 24)) := by
    rw [sub_eq_add_neg (J * x), Real.exp_add]
    ring
  simp only
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc rexp (J * x) * |rexp (-(g * (x ^ 4 / 24))) - 1 + g * (x ^ 4 / 24)|
      ≤ rexp (J * x) * (g * (x ^ 4 / 24)) ^ 2 := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = g ^ 2 * (x ^ 8 / 576 * rexp (J * x)) := by ring


end Lightlike.FieldTheory
