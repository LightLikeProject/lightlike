import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffSym

/-!
# The lowest radial coefficient of the odd principal series is even in the parameter

For the odd principal series `P^{1,iν}` in the line model, the coefficient `Φ^ν_{0,0}(ξ) = ⟪e_0, π_ν(a(ξ)) e_0⟫` does not
change under `ν ↦ -ν` (`mcoefO_zero_zero_neg`). With `λ = e^ξ` the integrand of `Φ^ν_{0,0}` at `x = 1/(λy)`, times the
Jacobian `1/(λy²)`, is the integrand of `Φ^{-ν}_{0,0}` at `y` (`integral_comp_inv_mul`, the substitution `x = 1/(λy)` on
`ℝ ∖ {0}`): the exponents `s = (iν - 2)/2` and `s̄` of the two weight vectors are exchanged, and `s + s̄ = -2` absorbs the
powers of `y` and `λ`. This is the base case of the `K`-diagonal intertwiner between `π_ν` and `π_{-ν}`.
-/

open MeasureTheory Complex Set
open scoped ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R

/-- **The substitution `x = 1/(λy)` on the line**: `∫ (1/(λy²)) h(1/(λy)) dy = ∫ h(x) dx` for `λ > 0`. -/
theorem integral_comp_inv_mul (h : ℝ → ℂ) {l : ℝ} (hl : 0 < l) :
    ∫ y, (l⁻¹ * (y ^ 2)⁻¹ : ℝ) • h (l⁻¹ * y⁻¹) = ∫ x, h x := by
  have hs : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have himg : (fun y : ℝ => l⁻¹ * y⁻¹) '' {0}ᶜ = {0}ᶜ := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mul_ne_zero (inv_ne_zero hl.ne') (inv_ne_zero hy)
    · intro hx
      refine ⟨l⁻¹ * x⁻¹, mul_ne_zero (inv_ne_zero hl.ne') (inv_ne_zero hx), ?_⟩
      field_simp
  have hderiv : ∀ y ∈ ({0}ᶜ : Set ℝ),
      HasDerivWithinAt (fun y : ℝ => l⁻¹ * y⁻¹) (l⁻¹ * (-(y ^ 2)⁻¹)) {0}ᶜ y := fun y hy =>
    ((hasDerivAt_inv (by simpa using hy)).const_mul l⁻¹).hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ => l⁻¹ * y⁻¹) {0}ᶜ := fun a _ b _ hab => by
    simpa [hl.ne'] using hab
  have key := integral_image_eq_integral_abs_deriv_smul hs hderiv hinj h
  rw [himg, MeasureTheory.restrict_compl_singleton] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  congr 1
  rw [mul_neg, abs_neg, abs_of_nonneg (by positivity)]

/-- The conjugate of the exponent of the weight vectors is the exponent at `-ν`. -/
lemma conj_weightExp (ε : ℤ) (ν : ℝ) : conj (weightExp ε ν) = weightExp ε (-ν) := by
  simp only [weightExp, map_div₀, map_sub, map_mul, conj_I, conj_ofReal, map_one, map_intCast, map_ofNat]
  push_cast
  ring

/-- **The lowest radial coefficient of the odd principal series is even in `ν`**: `Φ^{-ν}_{0,0} = Φ^ν_{0,0}`. -/
theorem mcoefO_zero_zero_neg (ν ξ : ℝ) : mcoefO 1 (-ν) 0 0 ξ = mcoefO 1 ν 0 0 ξ := by
  rw [mcoefO_eq_diagPairing, mcoefO_eq_diagPairing, diagPairing_eq_integral, diagPairing_eq_integral]
  set t := ξ / 2
  set l := Real.exp (2 * t) with hl_def
  have hl : 0 < l := Real.exp_pos _
  rw [← integral_comp_inv_mul _ hl]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  have hy0 : y ≠ 0 := by simpa using hy
  have hy2 : 0 < y ^ 2 := by positivity
  have hA : Real.log (1 + (l⁻¹ * y⁻¹) ^ 2) = Real.log (1 + (l * y) ^ 2) - 2 * (2 * t) - Real.log (y ^ 2) := by
    rw [show 1 + (l⁻¹ * y⁻¹) ^ 2 = (1 + (l * y) ^ 2) / (l ^ 2 * y ^ 2) by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hy2.ne', Real.log_pow, hl_def,
      Real.log_exp]
    push_cast; ring
  have hB : Real.log (1 + (l * (l⁻¹ * y⁻¹)) ^ 2) = Real.log (1 + y ^ 2) - Real.log (y ^ 2) := by
    rw [show 1 + (l * (l⁻¹ * y⁻¹)) ^ 2 = (1 + y ^ 2) / y ^ 2 by field_simp; ring,
      Real.log_div (by positivity) hy2.ne']
  simp only [diagPhase, weightVec, ← hl_def, hA, hB, zero_add, neg_zero, zpow_one, zpow_zero, mul_one]
  simp only [map_mul, ← Complex.exp_conj, conj_ofReal, conj_weightExp, neg_neg, map_sub, conj_I, sub_neg_eq_add,
    Complex.real_smul]
  push_cast
  have hC : cexp (↑(Real.log (y ^ 2))) = (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log hy2]; push_cast; ring
  have hL : cexp (2 * (t : ℂ)) = (l : ℂ) := by rw [hl_def]; push_cast; ring_nf
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hy0' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0
  set A := (↑(Real.log (1 + (l * y) ^ 2)) : ℂ)
  set B := (↑(Real.log (1 + y ^ 2)) : ℂ)
  set C := (↑(Real.log (y ^ 2)) : ℂ)
  set s := weightExp 1 ν with hs
  set s' := weightExp 1 (-ν) with hs'
  have e : cexp (s * (A - 2 * (2 * ↑t) - C)) * cexp (-↑t * (I * -↑ν - 1)) * cexp (s' * (B - C)) =
      cexp (s' * B) * cexp (-↑t * (I * ↑ν - 1)) * cexp (s * A) * cexp C ^ 2 * cexp (2 * (t : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]
    congr 1
    simp only [hs, hs', weightExp]
    push_cast
    ring
  rw [hC, hL] at e
  calc _ = (↑l)⁻¹ * (↑y ^ 2)⁻¹ * ((↑l)⁻¹ * (↑y)⁻¹ + I) * (↑l * ((↑l)⁻¹ * (↑y)⁻¹) - I) *
        (cexp (s * (A - 2 * (2 * ↑t) - C)) * cexp (-↑t * (I * -↑ν - 1)) * cexp (s' * (B - C))) := by ring
    _ = (↑l)⁻¹ * (↑y ^ 2)⁻¹ * ((↑l)⁻¹ * (↑y)⁻¹ + I) * (↑l * ((↑l)⁻¹ * (↑y)⁻¹) - I) *
        (cexp (s' * B) * cexp (-↑t * (I * ↑ν - 1)) * cexp (s * A) * ((y : ℂ) ^ 2) ^ 2 * (l : ℂ) ^ 2) := by rw [e]
    _ = _ := by
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring

end Lightlike.Lorentz.SL2ROddPlancherel
