import Mathlib

/-!
# The Euclidean one-loop master integral in integer dimension

For `ν > 0`, `q ∈ ℝ^d` and `M > |q|²`, in every integer dimension `0 < d < 2ν`,

`∫ dᵈk (k² + 2k·q + M)^{-ν} = π^{d/2} Γ(ν - d/2)/Γ(ν) · (M - |q|²)^{d/2 - ν}`,

and the integrand is integrable (`integral_oneLoop`). The proof completes the square,
`k² + 2k·q + M = |k + q|² + (M - |q|²)`, writes the power by Schwinger's representation
`X^{-ν} = Γ(ν)⁻¹ ∫_0^∞ t^{ν-1} e^{-Xt} dt` (`schwinger_rpow_neg`), exchanges the two integrals for the nonnegative
integrand (Tonelli, as lower Lebesgue integrals, which also gives the integrability), uses the translation invariance of
Lebesgue measure and the Gaussian integral `∫ e^{-t|k|²} dᵈk = (π/t)^{d/2}`, and ends with the Gamma integral
(`lintegral_oneLoop`). This is the integral of Weinzierl, *The art of computing loop integrals*, arXiv:hep-ph/0604068,
§2.2, in integer dimension; its comparison with the cited equations is pending.
-/

open Real MeasureTheory Set

namespace Lightlike.FieldTheory.DimReg

/-- **Schwinger's representation**: for `X > 0` and `ν > 0`, `X^{-ν} = Γ(ν)⁻¹ ∫_0^∞ t^{ν-1} e^{-Xt} dt`. -/
lemma schwinger_rpow_neg {X ν : ℝ} (hX : 0 < X) (hν : 0 < ν) :
    X ^ (-ν) = (Gamma ν)⁻¹ * ∫ t in Ioi 0, t ^ (ν - 1) * exp (-(X * t)) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi hν hX, one_div, inv_rpow hX.le, ← rpow_neg hX.le, ← mul_assoc,
    mul_comm (Gamma ν)⁻¹, mul_assoc, inv_mul_cancel₀ (Gamma_pos_of_pos hν).ne', mul_one]

lemma integrableOn_rpow_mul_exp_neg {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * exp (-(r * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := r) (by linarith) one_pos hr
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [rpow_one, neg_mul]

/-- `∫⁻_0^∞ t^{s-1} e^{-rt} = Γ(s) r^{-s}`. -/
lemma lintegral_rpow_mul_exp_neg {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (s - 1) * exp (-(r * t))) = ENNReal.ofReal ((1 / r) ^ s * Gamma s) := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi hs hr, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_rpow_mul_exp_neg hs hr)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le

variable {d : ℕ}

lemma integrable_gaussian_euclidean {b : ℝ} (hb : 0 < b) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) => exp (-b * ‖k‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d)) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun k => ?_)
  simp only [zero_mul, add_zero]
  rw [show (-(b : ℂ) * (‖k‖ : ℂ) ^ 2) = ((-b * ‖k‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

/-- The Gaussian integral `∫ e^{-t‖k + q‖²} dᵈk = (π/t)^{d/2}`, as a lower Lebesgue integral. -/
lemma lintegral_gaussian_shift {t : ℝ} (ht : 0 < t) (q : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (exp (-t * ‖k + q‖ ^ 2)) =
      ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2)) := by
  rw [lintegral_add_right_eq_self (fun k : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (exp (-t * ‖k‖ ^ 2))) q,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_euclidean ht)
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le),
    GaussianFourier.integral_rexp_neg_mul_sq_norm ht, finrank_euclideanSpace_fin]

/-- **The one-loop integral as a lower Lebesgue integral**: for `ν > 0`, `a > 0` and `d < 2ν`,
`∫⁻ (‖k + q‖² + a)^{-ν} dᵈk = π^{d/2} Γ(ν - d/2)/Γ(ν) · a^{d/2 - ν}` (Schwinger's representation, Tonelli, the
Gaussian integral and the Gamma integral). -/
lemma lintegral_oneLoop {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (hd : (d : ℝ) < 2 * ν) (q : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((‖k + q‖ ^ 2 + a) ^ (-ν)) =
      ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma (ν - d / 2) / Gamma ν * a ^ ((d : ℝ) / 2 - ν)) := by
  have hG : 0 < Gamma ν := Gamma_pos_of_pos hν
  have hX : ∀ k : EuclideanSpace ℝ (Fin d), 0 < ‖k + q‖ ^ 2 + a := fun k => by positivity
  have hs : 0 < ν - d / 2 := by linarith
  have hmeas : Measurable (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (t : ℝ) =>
      ENNReal.ofReal ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((‖k + q‖ ^ 2 + a) * t))))) := by
    unfold Function.uncurry; fun_prop
  calc ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((‖k + q‖ ^ 2 + a) ^ (-ν))
      = ∫⁻ k : EuclideanSpace ℝ (Fin d), ∫⁻ t in Ioi 0,
          ENNReal.ofReal ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((‖k + q‖ ^ 2 + a) * t)))) := by
        refine lintegral_congr fun k => ?_
        rw [schwinger_rpow_neg (hX k) hν, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_rpow_mul_exp_neg hν (hX k)).const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (inv_nonneg.mpr hG.le) (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
    _ = ∫⁻ t in Ioi 0, ∫⁻ k : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((‖k + q‖ ^ 2 + a) * t)))) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-(a * t)))) *
          ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [← lintegral_gaussian_shift ht q, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun k => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
          (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le))]
        congr 1
        rw [show -((‖k + q‖ ^ 2 + a) * t) = -(a * t) + -t * ‖k + q‖ ^ 2 by ring, exp_add]
        ring
    _ = ENNReal.ofReal ((Gamma ν)⁻¹ * π ^ ((d : ℝ) / 2)) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((ν - d / 2) - 1) * exp (-(a * t))) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
            (mul_nonneg (rpow_nonneg ht'.le _) (exp_pos _).le)),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le) (rpow_nonneg pi_pos.le _))]
        congr 1
        rw [div_rpow pi_pos.le ht'.le, show ν - d / 2 - 1 = (ν - 1) - d / 2 by ring, rpow_sub ht' (ν - 1) ((d : ℝ) / 2)]
        ring
    _ = ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma (ν - d / 2) / Gamma ν * a ^ ((d : ℝ) / 2 - ν)) := by
        rw [lintegral_rpow_mul_exp_neg hs ha, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
          (rpow_nonneg pi_pos.le _))]
        congr 1
        rw [one_div, inv_rpow ha.le, ← rpow_neg ha.le, show -(ν - d / 2) = (d : ℝ) / 2 - ν by ring]
        field_simp

/-- **The Euclidean one-loop master integral (m1).** For `ν > 0`, `q ∈ ℝ^d` and `M > |q|²`, in every integer
dimension `0 < d < 2ν`, the integrand `(k² + 2k·q + M)^{-ν}` is integrable and
`∫ dᵈk (k² + 2k·q + M)^{-ν} = π^{d/2} Γ(ν - d/2)/Γ(ν) · (M - |q|²)^{d/2 - ν}`. -/
theorem integral_oneLoop {ν M : ℝ} (hd0 : 0 < d) (hd : (d : ℝ) < 2 * ν) (q : EuclideanSpace ℝ (Fin d))
    (hM : ‖q‖ ^ 2 < M) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2 + 2 * inner ℝ k q + M) ^ (-ν)) ∧
      ∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2 + 2 * inner ℝ k q + M) ^ (-ν) =
        π ^ ((d : ℝ) / 2) * Gamma (ν - d / 2) / Gamma ν * (M - ‖q‖ ^ 2) ^ ((d : ℝ) / 2 - ν) := by
  have hν : 0 < ν := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                        linarith
  have ha : 0 < M - ‖q‖ ^ 2 := by linarith
  have e : ∀ k : EuclideanSpace ℝ (Fin d), ‖k‖ ^ 2 + 2 * inner ℝ k q + M = ‖k + q‖ ^ 2 + (M - ‖q‖ ^ 2) := by
    intro k; rw [norm_add_sq_real]; ring
  simp only [e]
  have hL := lintegral_oneLoop (d := d) hν ha hd q
  have hnn : 0 ≤ᵐ[volume] fun k : EuclideanSpace ℝ (Fin d) => (‖k + q‖ ^ 2 + (M - ‖q‖ ^ 2)) ^ (-ν) :=
    Filter.Eventually.of_forall fun k => rpow_nonneg (by positivity) _
  have hm : AEStronglyMeasurable (fun k : EuclideanSpace ℝ (Fin d) => (‖k + q‖ ^ 2 + (M - ‖q‖ ^ 2)) ^ (-ν)) :=
    (by fun_prop : Measurable fun k : EuclideanSpace ℝ (Fin d) => (‖k + q‖ ^ 2 + (M - ‖q‖ ^ 2)) ^ (-ν)).aestronglyMeasurable
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hL]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hL, ENNReal.toReal_ofReal]
    have := Gamma_pos_of_pos (show 0 < ν - d / 2 by linarith)
    have := Gamma_pos_of_pos hν
    positivity

end Lightlike.FieldTheory.DimReg
