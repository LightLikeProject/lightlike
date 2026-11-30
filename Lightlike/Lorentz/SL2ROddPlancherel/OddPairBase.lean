import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairSteps
import Lightlike.Lorentz.SL2ROddPlancherel.OddMehler
import Lightlike.Lorentz.SL2ROddPlancherel.OddCasimir

/-!
# The pairing of the base profile with the base coefficient

`oddCoeff ν = Φ_{0,0}` is real (Mehler's formula has a symmetric real kernel), and by the radial transform of the odd base
coefficient (`integral_sinh_mul_oddCoeff`)
`pairO 0 0 (prof0 G) = ∫_{ξ>0} 2cosh(ξ/2) G(cosh ξ) Φ_{0,0}(ξ) sinh ξ dξ = (1/2) ĥ[G](ν/2)`,
`ĥ[G] = oddHat (𝒜 G)` (`pairO_base`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

lemma mcoefO_one_zero_zero (ν : ℝ) : mcoefO 1 ν 0 0 = oddCoeff ν := rfl

lemma conj_oddKernel (ν ξ t : ℝ) : (starRingEnd ℂ) (oddKernel ν ξ t) = oddKernel ν ξ (-t) := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : (starRingEnd ℂ) (Complex.exp (Complex.I * ν * t / 2)) = Complex.exp (Complex.I * ν * ((-t : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, h2]
    push_cast
    ring
  unfold oddKernel mehlerKernel
  rw [map_mul, map_div₀, e1, Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [Real.cosh_neg, neg_div]

/-- **The odd base coefficient is real** (for `ξ > 0`). -/
lemma conj_oddCoeff (ν : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : (starRingEnd ℂ) (oddCoeff ν ξ) = oddCoeff ν ξ := by
  have hc : ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.cosh (ξ / 2)) ≠ 0)
  apply mul_left_cancel₀ hc
  have h := oddCoeff_mehler ν hξ
  have h2 := congrArg (starRingEnd ℂ) h
  rw [map_mul, Complex.conj_ofReal] at h2
  rw [h2, h]
  rw [← integral_conj]
  simp only [conj_oddKernel]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -ξ ≤ ξ),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -ξ ≤ ξ)]
  rw [intervalIntegral.integral_comp_neg (fun t => oddKernel ν ξ t)]
  simp

lemma two_cosh_half_eq_sqrt (ξ : ℝ) : 2 * Real.cosh (ξ / 2) = Real.sqrt (2 * (1 + Real.cosh ξ)) := by
  have hc2 : (2 * Real.cosh (ξ / 2)) ^ 2 = 2 * (1 + Real.cosh ξ) := by
    have hc : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2 := by
      conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
      exact Real.cosh_two_mul _
    have hpq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    rw [hc]; linear_combination (2 : ℝ) * hpq
  rw [← hc2, Real.sqrt_sq (by positivity)]

lemma oddG_phiG (G : ℝ → ℂ) {v : ℝ} (hv : 0 ≤ v) :
    oddG (fun v => ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) * G v) v = G v := by
  have hs : ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [oddG, abs_of_nonneg hv]
  field_simp

/-- **The pairing of the base profile with the base coefficient**: `pairO 0 0 (prof0 G) = (1/2) ĥ[G](ν/2)`. -/
theorem pairO_base {G : ℝ → ℂ} (hG : IsGen G) (ν : ℝ) :
    pairO 1 ν 0 0 (prof0 G) = (1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2) := by
  set F : ℝ → ℂ := fun v => ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) * G v with hFdef
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.add continuous_id)))).mul hG.1.continuous
  have hFs : HasCompactSupport F := hG.2.mul_left
  have hg1 : ContDiff ℝ ∞ (abelTransform G) := contDiff_abelTransform G hG.1 hG.2
  have hgc := hasCompactSupport_abelTransform G hG.2
  have hab : abelTransform (oddG F) = abelTransform G := by
    funext t
    unfold abelTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have hv : 0 ≤ Real.cosh t + w ^ 2 / 2 := by linarith [Real.one_le_cosh t, sq_nonneg w]
    exact oddG_phiG G hv
  have h1 : pairO 1 ν 0 0 (prof0 G) =
      ∫ ξ in Ioi (0 : ℝ), (Real.sinh ξ : ℂ) * F (Real.cosh ξ) * oddCoeff ν ξ := by
    unfold pairO
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    rw [mcoefO_one_zero_zero, conj_oddCoeff ν hξ]
    simp only [prof0, hFdef, two_cosh_half_eq_sqrt]
    ring
  rw [h1, integral_sinh_mul_oddCoeff ν hFc hFs]
  congr 1
  unfold oddTransform oddAbel
  rw [hab]
  exact integral_two_cosh_half hg1.continuous hgc (ν / 2)

end Lightlike.Lorentz.SL2ROddPlancherel
