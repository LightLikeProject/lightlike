import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffRot

/-!
# Reflection and conjugation of the matrix coefficients of the principal series

The weight vectors satisfy `e_k(-x) = (-1)^ε e_{-k-ε}(x)` and `conj e^ν_k = e^{-ν}_{-k-ε}`, pointwise.  The radial matrix
coefficients `Φ^ν_{m,n}(ξ) = ∫ conj e_m(x) e^{-t(iν-1)} e_n(e^{2t} x) dx` (`t = ξ/2`) therefore satisfy
`Φ_{-ε-m,-ε-n} = Φ_{m,n}` (`mcoefO_reflect`: the substitution `x ↦ -x`) and `conj Φ^ν_{m,n} = Φ^{-ν}_{m,n}`
(`conj_mcoefO`).
-/

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

variable (ε : ℤ) (ν : ℝ)

lemma neg_zpow_aux (z : ℂ) (n : ℤ) : (-z) ^ n = (-1 : ℂ) ^ n * z ^ n := by
  rw [← neg_one_mul, mul_zpow]

/-- **Reflection of the weight vectors**: `e_k(-x) = (-1)^ε e_{-k-ε}(x)`. -/
lemma weightVec_neg_arg (k : ℤ) (x : ℝ) :
    weightVec ε ν k (-x) = (-1 : ℂ) ^ ε * weightVec ε ν (-k - ε) x := by
  unfold weightVec
  have h1 : Real.log (1 + (-x) ^ 2) = Real.log (1 + x ^ 2) := by rw [neg_sq]
  have hA : ((-x : ℝ) : ℂ) - Complex.I = -((x : ℂ) + Complex.I) := by push_cast; ring
  have hB : ((-x : ℝ) : ℂ) + Complex.I = -((x : ℂ) - Complex.I) := by push_cast; ring
  rw [h1, hA, hB, neg_zpow_aux ((x : ℂ) + Complex.I) (k + ε), neg_zpow_aux ((x : ℂ) - Complex.I) (-k),
    show -k - ε + ε = -k by ring, show -(-k - ε) = k + ε by ring]
  have hm : (-1 : ℂ) ^ (k + ε) * (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ ε := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1; ring
  rw [← hm]
  ring

/-- **Conjugation of the weight vectors**: `conj e^ν_k = e^{-ν}_{-k-ε}`. -/
lemma conj_weightVec (k : ℤ) (x : ℝ) :
    (starRingEnd ℂ) (weightVec ε ν k x) = weightVec ε (-ν) (-k - ε) x := by
  unfold weightVec
  have hx1 : (starRingEnd ℂ) ((x : ℂ) - Complex.I) = (x : ℂ) + Complex.I := by
    rw [map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  have hx2 : (starRingEnd ℂ) ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := by
    rw [map_add, Complex.conj_ofReal, Complex.conj_I]; ring
  have he : (starRingEnd ℂ) (Complex.exp (weightExp ε ν * (Real.log (1 + x ^ 2) : ℝ))) =
      Complex.exp (weightExp ε (-ν) * (Real.log (1 + x ^ 2) : ℝ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    congr 2
    unfold weightExp
    simp only [map_div₀, map_sub, map_mul, map_one, map_intCast, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    push_cast
    ring
  rw [map_mul, map_mul, he, map_zpow₀, map_zpow₀, hx1, hx2, show -k - ε + ε = -k by ring,
    show -(-k - ε) = k + ε by ring]
  ring

lemma neg_one_zpow_mul_self (ε : ℤ) : (-1 : ℂ) ^ ε * (-1 : ℂ) ^ ε = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

lemma conj_neg_one_zpow (ε : ℤ) : (starRingEnd ℂ) ((-1 : ℂ) ^ ε) = (-1 : ℂ) ^ ε := by
  rw [map_zpow₀, map_neg, map_one]

/-- **Reflection of the matrix coefficients**: `Φ_{-m-ε,-n-ε} = Φ_{m,n}`. -/
theorem mcoefO_reflect (m n : ℤ) (ξ : ℝ) :
    mcoefO ε ν (-m - ε) (-n - ε) ξ = mcoefO ε ν m n ξ := by
  rw [mcoefO_eq_diagPairing, mcoefO_eq_diagPairing, diagPairing_eq_integral, diagPairing_eq_integral]
  rw [← integral_neg_eq_self (fun x => (starRingEnd ℂ) (weightVec ε ν m x) * diagPhase ε ν n (ξ / 2) x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [diagPhase]
  rw [weightVec_neg_arg ε ν m x, show Real.exp (2 * (ξ / 2)) * -x = -(Real.exp (2 * (ξ / 2)) * x) by ring,
    weightVec_neg_arg ε ν n, map_mul, conj_neg_one_zpow]
  have := neg_one_zpow_mul_self ε
  linear_combination (-1 : ℂ) *
    ((starRingEnd ℂ) (weightVec ε ν (-m - ε) x) * (Complex.exp (-(((ξ / 2 : ℝ) : ℂ)) * (Complex.I * ν - 1)) *
      weightVec ε ν (-n - ε) (Real.exp (2 * (ξ / 2)) * x))) * this

/-- **Conjugation of the matrix coefficients**: `conj Φ^ν_{m,n} = Φ^{-ν}_{-m-ε,-n-ε}`. -/
theorem conj_mcoefO_aux (m n : ℤ) (ξ : ℝ) :
    (starRingEnd ℂ) (mcoefO ε ν m n ξ) = mcoefO ε (-ν) (-m - ε) (-n - ε) ξ := by
  rw [mcoefO_eq_diagPairing, mcoefO_eq_diagPairing, diagPairing_eq_integral, diagPairing_eq_integral,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [diagPhase]
  have h1 : (starRingEnd ℂ) (weightVec ε (-ν) (-m - ε) x) = weightVec ε ν m x := by
    rw [conj_weightVec]; congr 1 <;> simp
  have h2 : (starRingEnd ℂ) (weightVec ε ν n (Real.exp (2 * (ξ / 2)) * x)) =
      weightVec ε (-ν) (-n - ε) (Real.exp (2 * (ξ / 2)) * x) := conj_weightVec ε ν n _
  have h3 : (starRingEnd ℂ) (Complex.exp (-(((ξ / 2 : ℝ) : ℂ)) * (Complex.I * ν - 1))) =
      Complex.exp (-(((ξ / 2 : ℝ) : ℂ)) * (Complex.I * ((-ν : ℝ) : ℂ) - 1)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp only [map_mul, Complex.conj_conj]
  rw [h2, h3, ← h1]

/-- **`conj Φ^ν_{m,n} = Φ^{-ν}_{m,n}`.** -/
theorem conj_mcoefO (m n : ℤ) (ξ : ℝ) :
    (starRingEnd ℂ) (mcoefO ε ν m n ξ) = mcoefO ε (-ν) m n ξ := by
  rw [conj_mcoefO_aux, mcoefO_reflect]

end Lightlike.Lorentz.SL2ROddPlancherel
