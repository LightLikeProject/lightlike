import Lightlike.FieldTheory.DimReg.OneLoop

/-!
# The Euclidean one-loop master integral with a numerator power

Weinzierl, *The art of computing loop integrals*, arXiv:hep-ph/0604068, eq. (2.63), after the Wick rotation
(2.40): for `U > 0`, `F > 0`, a real power `b` (Weinzierl's `a`) and `ν` with `-d/2 < b < ν - d/2`, in every
integer dimension `d ≥ 1`,

`∫ dᵈk (k²)^b (U k² + F)^{-ν} = π^{d/2} Γ(d/2 + b) Γ(ν - b - d/2) / (Γ(d/2) Γ(ν)) · U^{-d/2-b} F^{d/2+b-ν}`,

and the integrand is integrable (`integral_oneLoop_general`). The case `b = 0`, `U = 1` is `integral_oneLoop`.

The proof: the radial moments of the Gaussian, `∫ (k²)^b e^{-t k²} dᵈk = π^{d/2} Γ(d/2 + b)/Γ(d/2) · t^{-d/2-b}`
(`integral_gaussian_moment`), from integration in polar coordinates (`integral_fun_norm_addHaar`), whose constant
is fixed by the Gaussian integral; then Schwinger's representation, Tonelli and the Gamma integral, as for
`lintegral_oneLoop`.
-/

open Real MeasureTheory Set Module

namespace Lightlike.FieldTheory.DimReg

variable {d : ℕ}

/-- The radial integral `∫_0^∞ y^{d-1} (y²)^b e^{-t y²} dy = t^{-(d/2 + b)} Γ(d/2 + b)/2`. -/
lemma integral_radial_moment {b t : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b) (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((y ^ 2) ^ b * exp (-t * y ^ 2)) =
      t ^ (-((d : ℝ) / 2 + b)) * (1 / 2) * Gamma ((d : ℝ) / 2 + b) := by
  have hq : -1 < ((d : ℝ) - 1 + 2 * b) := by linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (d : ℝ) - 1 + 2 * b) (b := t) two_pos hq ht
  have e1 : -((d : ℝ) - 1 + 2 * b + 1) / 2 = -((d : ℝ) / 2 + b) := by ring
  have e2 : ((d : ℝ) - 1 + 2 * b + 1) / 2 = (d : ℝ) / 2 + b := by ring
  rw [e1, e2] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
  rw [← rpow_natCast, hd1, ← rpow_natCast y 2, ← rpow_mul hy.le, ← mul_assoc, ← rpow_add hy]
  norm_num

/-- The radial moment as an integrable function on `(0, ∞)`. -/
lemma integrableOn_radial_moment {b t : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b) (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) * ((y ^ 2) ^ b * exp (-t * y ^ 2))) (Ioi 0) := by
  have hq : -1 < ((d : ℝ) - 1 + 2 * b) := by linarith
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hq two_pos ht).congr_fun (fun y (hy : 0 < y) => ?_)
    measurableSet_Ioi
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
  simp only
  rw [← rpow_natCast y (d - 1), hd1, ← rpow_natCast y 2, ← rpow_mul hy.le, ← mul_assoc, ← rpow_add hy]
  norm_num

/-- Integration of a radial function in `ℝ^d`, `d ≥ 1`, in polar coordinates. -/
lemma integral_radial (hd : 0 < d) (f : ℝ → ℝ) :
    ∫ k : EuclideanSpace ℝ (Fin d), f ‖k‖ =
      ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
    mul_assoc]
  rfl

/-- The constant of polar coordinates in `ℝ^d`: `d · vol(B₁) = 2 π^{d/2}/Γ(d/2)`. -/
lemma polar_const (hd : 0 < d) :
    (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      2 * π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) := by
  have hG := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) one_pos
  rw [finrank_euclideanSpace_fin, div_one] at hG
  have hR := integral_radial hd (fun y => exp (-1 * y ^ 2))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm := integral_radial_moment (b := 0) (t := 1) hd (by linarith) one_pos
  simp only [rpow_zero, one_mul, one_rpow, add_zero] at hm
  rw [hm] at hR
  rw [hG] at hR
  have hΓ : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  field_simp
  linear_combination -2 * hR

/-- **The radial moments of the Gaussian** in `ℝ^d`, `d ≥ 1`: for `b > -d/2` and `t > 0`,
`∫ (k²)^b e^{-t k²} dᵈk = π^{d/2} Γ(d/2 + b)/Γ(d/2) · t^{-(d/2 + b)}`. -/
theorem integral_gaussian_moment {b t : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b) (ht : 0 < t) :
    ∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2) ^ b * exp (-t * ‖k‖ ^ 2) =
      π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) / Gamma ((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2 + b)) := by
  rw [integral_radial hd (fun y => (y ^ 2) ^ b * exp (-t * y ^ 2)), polar_const hd,
    integral_radial_moment hd hb ht]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hΓ : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  field_simp

/-- The radial moments of the Gaussian are integrable. -/
lemma integrable_gaussian_moment {b t : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b) (ht : 0 < t) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2) ^ b * exp (-t * ‖k‖ ^ 2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (f := fun y : ℝ => (y ^ 2) ^ b * exp (-t * y ^ 2))).2
  rw [finrank_euclideanSpace_fin] at this
  exact this (by simpa [smul_eq_mul] using integrableOn_radial_moment hd hb ht)

/-- The Gaussian moment as a lower Lebesgue integral. -/
lemma lintegral_gaussian_moment {b t : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b) (ht : 0 < t) :
    ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((‖k‖ ^ 2) ^ b * exp (-t * ‖k‖ ^ 2)) =
      ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) / Gamma ((d : ℝ) / 2) *
        t ^ (-((d : ℝ) / 2 + b))) := by
  rw [← integral_gaussian_moment hd hb ht, ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussian_moment hd hb ht)
    (Filter.Eventually.of_forall fun k => mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le)]

/-- **The one-loop integral with a numerator power, as a lower Lebesgue integral**: for `U, F > 0` and
`-d/2 < b < ν - d/2`, `∫⁻ (k²)^b (U k² + F)^{-ν} dᵈk = π^{d/2} Γ(d/2+b) Γ(ν-b-d/2)/(Γ(d/2) Γ(ν)) U^{-d/2-b}
F^{d/2+b-ν}`. -/
lemma lintegral_oneLoop_general {ν b U F : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b)
    (hbν : b < ν - d / 2) (hU : 0 < U) (hF : 0 < F) :
    ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν)) =
      ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) * Gamma (ν - b - d / 2) /
        (Gamma ((d : ℝ) / 2) * Gamma ν) * U ^ (-((d : ℝ) / 2 + b)) * F ^ ((d : ℝ) / 2 + b - ν)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hν : 0 < ν := by linarith
  have hG : 0 < Gamma ν := Gamma_pos_of_pos hν
  have hGd : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hGb : 0 < Gamma ((d : ℝ) / 2 + b) := Gamma_pos_of_pos (by linarith)
  have hX : ∀ k : EuclideanSpace ℝ (Fin d), 0 < U * ‖k‖ ^ 2 + F := fun k => by positivity
  have hs : 0 < ν - b - d / 2 := by linarith
  have hmeas : Measurable (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (t : ℝ) =>
      ENNReal.ofReal ((‖k‖ ^ 2) ^ b * ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((U * ‖k‖ ^ 2 + F) * t)))))) := by
    unfold Function.uncurry; fun_prop
  have hnn : ∀ (k : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
      0 ≤ (Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((U * ‖k‖ ^ 2 + F) * t))) := fun k t ht =>
    mul_nonneg (inv_nonneg.mpr hG.le) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
  calc ∫⁻ k : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν))
      = ∫⁻ k : EuclideanSpace ℝ (Fin d), ∫⁻ t in Ioi 0,
          ENNReal.ofReal ((‖k‖ ^ 2) ^ b * ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((U * ‖k‖ ^ 2 + F) * t))))) := by
        refine lintegral_congr fun k => ?_
        rw [schwinger_rpow_neg (hX k) hν, ← integral_const_mul, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal
            (((integrableOn_rpow_mul_exp_neg hν (hX k)).const_mul _).const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (rpow_nonneg (by positivity) _) (hnn k ht)
    _ = ∫⁻ t in Ioi 0, ∫⁻ k : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((‖k‖ ^ 2) ^ b * ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-((U * ‖k‖ ^ 2 + F) * t))))) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal ((Gamma ν)⁻¹ * (t ^ (ν - 1) * exp (-(F * t)))) *
          ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) / Gamma ((d : ℝ) / 2) *
            (U * t) ^ (-((d : ℝ) / 2 + b))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        rw [← lintegral_gaussian_moment hd hb (mul_pos hU ht'), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun k => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
          (mul_nonneg (rpow_nonneg ht'.le _) (exp_pos _).le))]
        congr 1
        rw [show -((U * ‖k‖ ^ 2 + F) * t) = -(F * t) + -(U * t) * ‖k‖ ^ 2 by ring, exp_add]
        ring
    _ = ENNReal.ofReal ((Gamma ν)⁻¹ * (π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) / Gamma ((d : ℝ) / 2) *
          U ^ (-((d : ℝ) / 2 + b)))) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((ν - b - d / 2) - 1) * exp (-(F * t))) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
            (mul_nonneg (rpow_nonneg ht'.le _) (exp_pos _).le)),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le) (by positivity))]
        congr 1
        rw [mul_rpow hU.le ht'.le, show ν - b - d / 2 - 1 = (ν - 1) + -((d : ℝ) / 2 + b) by ring,
          rpow_add ht']
        ring
    _ = ENNReal.ofReal (π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) * Gamma (ν - b - d / 2) /
        (Gamma ((d : ℝ) / 2) * Gamma ν) * U ^ (-((d : ℝ) / 2 + b)) * F ^ ((d : ℝ) / 2 + b - ν)) := by
        rw [lintegral_rpow_mul_exp_neg hs hF, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hG.le)
          (by positivity))]
        congr 1
        rw [one_div, inv_rpow hF.le, ← rpow_neg hF.le, show -(ν - b - d / 2) = (d : ℝ) / 2 + b - ν by ring]
        field_simp

/-- **The Euclidean one-loop master integral with a numerator power** (Weinzierl (2.63) after the Wick
rotation (2.40), with Weinzierl's `a` the real power `b`): for `U, F > 0` and `-d/2 < b < ν - d/2`, in every integer
dimension `d ≥ 1`, `(k²)^b (U k² + F)^{-ν}` is integrable and
`∫ dᵈk (k²)^b (U k² + F)^{-ν} = π^{d/2} Γ(d/2 + b) Γ(ν - b - d/2)/(Γ(d/2) Γ(ν)) · U^{-d/2-b} F^{d/2+b-ν}`. -/
theorem integral_oneLoop_general {ν b U F : ℝ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b)
    (hbν : b < ν - d / 2) (hU : 0 < U) (hF : 0 < F) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν)) ∧
      ∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν) =
        π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) * Gamma (ν - b - d / 2) /
          (Gamma ((d : ℝ) / 2) * Gamma ν) * U ^ (-((d : ℝ) / 2 + b)) * F ^ ((d : ℝ) / 2 + b - ν) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := lintegral_oneLoop_general hd hb hbν hU hF
  have hnn : 0 ≤ᵐ[volume] fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν) :=
    Filter.Eventually.of_forall fun k => mul_nonneg (rpow_nonneg (by positivity) _)
      (rpow_nonneg (by positivity) _)
  have hm : AEStronglyMeasurable (fun k : EuclideanSpace ℝ (Fin d) => (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν)) :=
    (by fun_prop : Measurable fun k : EuclideanSpace ℝ (Fin d) =>
      (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν)).aestronglyMeasurable
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hL]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hL, ENNReal.toReal_ofReal]
    have := Gamma_pos_of_pos (show 0 < ν - b - d / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < ν by linarith)
    have := Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + b by linarith)
    have := Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 by positivity)
    positivity

end Lightlike.FieldTheory.DimReg
