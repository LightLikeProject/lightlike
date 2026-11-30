import Mathlib
import Lightlike.Lorentz.SL2RIrreducible.PrincipalLadder
import Lightlike.Lorentz.SL2RPrincipal
import Lightlike.Lorentz.SL2RPlancherel.PrincipalCoeff

/-!
# The weight vectors under a group element, in smooth form

For `g ∈ SL(2,ℝ)` and `x` off the pole, `num g x = a x + c`, `den g x = b x + d`,
`(π(g) e_n)(x) = Q(num g x, den g x)` with the smooth form
`Q(N, D) = (N² + D²)^s (N - iD)^{n+ε} (N + iD)^{-n}` (`act_weightVec_eq`): the singularities of the multiplier
`|D|^{iν-1} sgn(D)^ε` and of `e_n ∘ mob` cancel.  The matrix coefficient against any vector is the integral of
`conj f · Q` (`inner_principalSeries_weightL2`).
-/

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz Lightlike.Lorentz.SL2RPlancherel

variable (ε : ℤ) (ν : ℝ)

/-- The smooth form `Q(N, D) = exp(s log(N² + D²)) (N - iD)^{n+ε} (N + iD)^{-n}` of `π(g) e_n`. -/
def qF (n : ℤ) (N D : ℝ) : ℂ :=
  Complex.exp (weightExp ε ν * (Real.log (N ^ 2 + D ^ 2) : ℝ)) * ((N : ℂ) - I * (D : ℂ)) ^ (n + ε) *
    ((N : ℂ) + I * (D : ℂ)) ^ (-n)

lemma qF_one (n : ℤ) (x : ℝ) : qF ε ν n x 1 = weightVec ε ν n x := by
  simp only [qF, weightVec, Complex.ofReal_one, mul_one, one_pow]
  rw [add_comm (x ^ 2) 1]

lemma num_sq_add_den_sq_pos' (g : SL2R) (x : ℝ) : 0 < num g x ^ 2 + den g x ^ 2 := by
  by_contra h
  push Not at h
  have h1 : num g x = 0 := by nlinarith [sq_nonneg (num g x), sq_nonneg (den g x)]
  have h2 : den g x = 0 := by nlinarith [sq_nonneg (num g x), sq_nonneg (den g x)]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rw [Matrix.det_fin_two] at this; linarith
  simp only [num, den] at h1 h2
  have : (1 : ℝ) = g 0 0 * (g 0 1 * x + g 1 1) - g 0 1 * (g 0 0 * x + g 1 0) := by
    linear_combination -hdet
  rw [h1, h2] at this
  simp at this

/-- **The weight vectors under any group element, in smooth form**: off the pole,
`(π(g) e_n)(x) = Q(num g x, den g x)`. -/
theorem act_weightVec_eq (n : ℤ) (g : SL2R) (x : ℝ) (hx : den g x ≠ 0) :
    act ε ν g (weightVec ε ν n) x = qF ε ν n (num g x) (den g x) := by
  set D := den g x with hD
  set N := num g x with hN
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hx
  have hApos : 0 < N ^ 2 + D ^ 2 := num_sq_add_den_sq_pos' g x
  have habs : 0 < |D| := abs_pos.mpr hx
  have hy : mob g x = N / D := rfl
  have hlog : Real.log (1 + (N / D) ^ 2) = Real.log (N ^ 2 + D ^ 2) - 2 * Real.log |D| := by
    have h1 : 1 + (N / D) ^ 2 = (N ^ 2 + D ^ 2) / D ^ 2 := by field_simp; ring
    rw [h1, Real.log_div hApos.ne' (pow_ne_zero 2 hx), Real.log_pow, Real.log_abs]
    push_cast; ring
  -- the modulus and the multiplier
  have hAC : (((|D| : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast habs.ne'
  have hlogC : Complex.log ((|D| : ℝ) : ℂ) = ((Real.log |D| : ℝ) : ℂ) :=
    (Complex.ofReal_log habs.le).symm
  have hmult : ((|D| : ℝ) : ℂ) ^ (I * (ν : ℂ) - 1) * (((D / |D| : ℝ)) : ℂ) ^ ε *
      Complex.exp (weightExp ε ν * ((Real.log (1 + (N / D) ^ 2) : ℝ) : ℂ)) =
      (D : ℂ) ^ ε * Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ)) := by
    rw [hlog, Complex.cpow_def_of_ne_zero hAC, hlogC]
    have e1 : Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) - 2 * Real.log |D| : ℝ) : ℂ)) =
        Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ)) *
          Complex.exp (-(2 * weightExp ε ν * ((Real.log |D| : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((Real.log |D| : ℝ) : ℂ) * (I * (ν : ℂ) - 1)) *
        Complex.exp (-(2 * weightExp ε ν * ((Real.log |D| : ℝ) : ℂ))) =
        ((|D| : ℝ) : ℂ) ^ ε := by
      rw [← Complex.exp_add]
      have : ((Real.log |D| : ℝ) : ℂ) * (I * (ν : ℂ) - 1) +
          -(2 * weightExp ε ν * ((Real.log |D| : ℝ) : ℂ)) = (ε : ℂ) * ((Real.log |D| : ℝ) : ℂ) := by
        unfold weightExp; ring
      rw [this, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log habs]
    have e3 : ((|D| : ℝ) : ℂ) ^ ε * (((D / |D| : ℝ)) : ℂ) ^ ε = (D : ℂ) ^ ε := by
      rw [← mul_zpow, ← Complex.ofReal_mul, mul_div_cancel₀ _ habs.ne']
    rw [e1]
    calc _ = (Complex.exp (((Real.log |D| : ℝ) : ℂ) * (I * (ν : ℂ) - 1)) *
            Complex.exp (-(2 * weightExp ε ν * ((Real.log |D| : ℝ) : ℂ)))) *
          (((D / |D| : ℝ)) : ℂ) ^ ε * Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [e2, e3]
  have hP : (((N / D : ℝ)) : ℂ) - I = ((N : ℂ) - I * (D : ℂ)) / (D : ℂ) := by
    push_cast; field_simp
  have hQ : (((N / D : ℝ)) : ℂ) + I = ((N : ℂ) + I * (D : ℂ)) / (D : ℂ) := by
    push_cast; field_simp
  have key : (D : ℂ) ^ ε / ((D : ℂ) ^ (n + ε) * (D : ℂ) ^ (-n)) = 1 := by
    rw [← zpow_add₀ hDC, show n + ε + -n = ε by ring]
    exact div_self (zpow_ne_zero _ hDC)
  unfold act mult weightVec qF
  rw [hy]
  calc _ = (((|D| : ℝ) : ℂ) ^ (I * (ν : ℂ) - 1) * (((D / |D| : ℝ)) : ℂ) ^ ε *
          Complex.exp (weightExp ε ν * ((Real.log (1 + (N / D) ^ 2) : ℝ) : ℂ))) *
        ((((N / D : ℝ)) : ℂ) - I) ^ (n + ε) * ((((N / D : ℝ)) : ℂ) + I) ^ (-n) := by ring
    _ = ((D : ℂ) ^ ε * Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ))) *
        ((((N / D : ℝ)) : ℂ) - I) ^ (n + ε) * ((((N / D : ℝ)) : ℂ) + I) ^ (-n) := by rw [hmult]
    _ = ((D : ℂ) ^ ε / ((D : ℂ) ^ (n + ε) * (D : ℂ) ^ (-n))) *
        (Complex.exp (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ)) *
          ((N : ℂ) - I * (D : ℂ)) ^ (n + ε) * ((N : ℂ) + I * (D : ℂ)) ^ (-n)) := by
        rw [hP, hQ, div_zpow, div_zpow]; ring
    _ = _ := by rw [key, one_mul]

/-- **Matrix coefficients against an arbitrary vector**:
`⟪f, π(g) e_n⟫ = ∫ conj(f(x)) Q(num g x, den g x) dx`. -/
theorem inner_principalSeries_weightL2 (n : ℤ) (f : L2R) (g : SL2R) :
    inner ℂ f (principalSeries ε ν g (weightL2 ε ν n)) =
      ∫ x, (starRingEnd ℂ) (f x) * qF ε ν n (num g x) (den g x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have h2 := coeFn_principalSeries ε ν g (weightL2 ε ν n)
  have h3 := ae_eq_comp_mob g (weightL2_ae ε ν n)
  filter_upwards [h2, h3, ae_den_ne_zero g] with x e2 e3 hx
  simp only [Function.comp_apply] at e3
  rw [e2, RCLike.inner_apply']
  congr 1
  have := act_weightVec_eq ε ν n g x hx
  rw [act] at this
  rw [show (weightL2 ε ν n : ℝ → ℂ) (mob g x) = weightVec ε ν n (mob g x) from e3, this]

lemma ofReal_sub_I_mul_ne_zero {N D : ℝ} (h : 0 < N ^ 2 + D ^ 2) : (N : ℂ) - I * (D : ℂ) ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp at hr hi
  rw [hr, hi] at h; simp at h

lemma ofReal_add_I_mul_ne_zero {N D : ℝ} (h : 0 < N ^ 2 + D ^ 2) : (N : ℂ) + I * (D : ℂ) ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp at hr hi
  rw [hr, hi] at h; simp at h

/-- **The derivative of the smooth form along a curve**: for differentiable `N, D` with `N² + D² > 0`,
`d/dt Q(N, D) = Q · (s · 2(N N' + D D')/(N² + D²) + (n + ε) (N' - i D')/(N - i D) - n (N' + i D')/(N + i D))`. -/
theorem hasDerivAt_qF_comp (n : ℤ) {N D : ℝ → ℝ} {N' D' t : ℝ}
    (hN : HasDerivAt N N' t) (hD : HasDerivAt D D' t) (hpos : 0 < N t ^ 2 + D t ^ 2) :
    HasDerivAt (fun t => qF ε ν n (N t) (D t))
      (qF ε ν n (N t) (D t) * (weightExp ε ν * (((2 * (N t * N' + D t * D') : ℝ) : ℂ) /
          ((N t ^ 2 + D t ^ 2 : ℝ) : ℂ)) +
        ((n + ε : ℤ) : ℂ) * (((N' : ℂ) - I * (D' : ℂ)) / ((N t : ℂ) - I * (D t : ℂ))) -
        (n : ℂ) * (((N' : ℂ) + I * (D' : ℂ)) / ((N t : ℂ) + I * (D t : ℂ))))) t := by
  set A : ℝ := N t ^ 2 + D t ^ 2 with hA
  have hAd : HasDerivAt (fun s => N s ^ 2 + D s ^ 2) (2 * (N t * N' + D t * D')) t := by
    have := (hN.pow 2).add (hD.pow 2)
    convert this using 1; push_cast; ring
  have hlog := (hAd.log hpos.ne').ofReal_comp.const_mul (weightExp ε ν)
  have e1 := hlog.cexp
  have hPne := ofReal_sub_I_mul_ne_zero hpos
  have hQne := ofReal_add_I_mul_ne_zero hpos
  have hNc : HasDerivAt (fun s => ((N s : ℝ) : ℂ)) ((N' : ℝ) : ℂ) t := hN.ofReal_comp
  have hDc : HasDerivAt (fun s => ((D s : ℝ) : ℂ)) ((D' : ℝ) : ℂ) t := hD.ofReal_comp
  have hP : HasDerivAt (fun s => ((N s : ℂ) - I * (D s : ℂ))) ((N' : ℂ) - I * (D' : ℂ)) t :=
    hNc.sub (hDc.const_mul I)
  have hQ : HasDerivAt (fun s => ((N s : ℂ) + I * (D s : ℂ))) ((N' : ℂ) + I * (D' : ℂ)) t :=
    hNc.add (hDc.const_mul I)
  have p1 := (hasDerivAt_zpow (n + ε) _ (Or.inl hPne)).comp t hP
  have q1 := (hasDerivAt_zpow (-n) _ (Or.inl hQne)).comp t hQ
  have h := (e1.mul p1).mul q1
  refine h.congr_deriv ?_
  simp only [qF, Function.comp_apply, Pi.mul_apply]
  rw [zpow_sub_one₀ hPne, zpow_sub_one₀ hQne]
  have hAC : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hAeq : ((A : ℝ) : ℂ) = (N t : ℂ) ^ 2 + (D t : ℂ) ^ 2 := by rw [hA]; push_cast; ring
  push_cast
  rw [hAeq] at hAC ⊢
  field_simp
  ring

lemma weightVec_succ_eq (n : ℤ) (x : ℝ) :
    weightVec ε ν (n + 1) x = weightVec ε ν n x * (((x : ℂ) - I) / ((x : ℂ) + I)) := by
  have hm := ofReal_sub_I_ne_zero' x
  have hp := ofReal_add_I_ne_zero' x
  simp only [weightVec]
  rw [show n + 1 + ε = (n + ε) + 1 by ring, show -(n + 1) = (-n) - 1 by ring, zpow_add_one₀ hm,
    zpow_sub_one₀ hp]
  field_simp

lemma weightVec_pred_eq (n : ℤ) (x : ℝ) :
    weightVec ε ν (n - 1) x = weightVec ε ν n x * (((x : ℂ) + I) / ((x : ℂ) - I)) := by
  have hm := ofReal_sub_I_ne_zero' x
  have hp := ofReal_add_I_ne_zero' x
  simp only [weightVec]
  rw [show n - 1 + ε = (n + ε) - 1 by ring, show -(n - 1) = (-n) + 1 by ring, zpow_sub_one₀ hm,
    zpow_add_one₀ hp]
  field_simp

/-- **The derivative along `c(t) = a(-ξ) k_t a(ξ)` at `t = 0`, in `K`-types**:
`d/dt|₀ (π(c(t)) e_n)(x) = -i(2n + ε) cosh ξ e_n(x) - i sinh ξ (s - n) e_{n+1}(x) + i sinh ξ (s + n + ε) e_{n-1}(x)`. -/
theorem hasDerivAt_qF_cT_zero (n : ℤ) (ξ x : ℝ) :
    HasDerivAt (fun t => qF ε ν n (num (cT ξ t) x) (den (cT ξ t) x))
      (-(I * (2 * n + ε) * Real.cosh ξ) * weightVec ε ν n x -
        I * Real.sinh ξ * (weightExp ε ν - n) * weightVec ε ν (n + 1) x +
        I * Real.sinh ξ * (weightExp ε ν + n + ε) * weightVec ε ν (n - 1) x) 0 := by
  have hpos := num_sq_add_den_sq_pos (cT ξ 0) x
  have h := hasDerivAt_qF_comp ε ν n (hasDerivAt_num_cT ξ x 0) (hasDerivAt_den_cT ξ x 0) hpos
  refine h.congr_deriv ?_
  have hN : num (cT ξ 0) x = x := by rw [num_cT]; simp
  have hD : den (cT ξ 0) x = 1 := by rw [den_cT]; simp
  rw [hN, hD, qF_one, weightVec_succ_eq, weightVec_pred_eq]
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, mul_one, zero_sub, sub_zero]
  have hp := ofReal_add_I_ne_zero' x
  have hm := ofReal_sub_I_ne_zero' x
  have hx2 : (((x ^ 2 + 1 ^ 2 : ℝ)) : ℂ) = ((x : ℂ) - I) * ((x : ℂ) + I) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hE : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq, Real.sinh_eq]
  rw [hx2]
  have hEC : ((Real.exp ξ : ℝ) : ℂ) * ((Real.exp (-ξ) : ℝ) : ℂ) = 1 := by exact_mod_cast hE
  push_cast
  field_simp
  linear_combination (weightVec ε ν n x * (-2) * (Complex.exp ξ * I * ε + 2 * Complex.exp ξ * I * n +
    Complex.exp ξ * ε * x + 2 * Complex.exp ξ * weightExp ε ν * x -
    2 * Complex.exp (-ξ) * weightExp ε ν * x)) * Complex.I_sq

/-- The logarithmic derivative of `π(c(t)) e_n` in `t`, for the smooth form. -/
def rotLogF (n : ℤ) (ξ t x : ℝ) : ℂ :=
  weightExp ε ν * (((2 * (num (cT ξ t) x * (-(Real.sin t) * x - Real.exp ξ * Real.cos t) +
      den (cT ξ t) x * (Real.exp (-ξ) * Real.cos t * x - Real.sin t)) : ℝ) : ℂ) /
      ((num (cT ξ t) x ^ 2 + den (cT ξ t) x ^ 2 : ℝ) : ℂ)) +
    ((n + ε : ℤ) : ℂ) * ((((-(Real.sin t) * x - Real.exp ξ * Real.cos t : ℝ) : ℂ) -
        I * ((Real.exp (-ξ) * Real.cos t * x - Real.sin t : ℝ) : ℂ)) /
      ((num (cT ξ t) x : ℂ) - I * (den (cT ξ t) x : ℂ))) -
    (n : ℂ) * ((((-(Real.sin t) * x - Real.exp ξ * Real.cos t : ℝ) : ℂ) +
        I * ((Real.exp (-ξ) * Real.cos t * x - Real.sin t : ℝ) : ℂ)) /
      ((num (cT ξ t) x : ℂ) + I * (den (cT ξ t) x : ℂ)))

set_option maxHeartbeats 800000 in
/-- **The logarithmic derivative is bounded** uniformly in `t` and `x`. -/
lemma norm_rotLogF_le (n : ℤ) (ξ t x : ℝ) :
    ‖rotLogF ε ν n ξ t x‖ ≤ ‖weightExp ε ν‖ * (16 * (1 + Real.exp ξ + Real.exp (-ξ)) ^ 2 *
        (2 + Real.exp ξ ^ 2 + Real.exp (-ξ) ^ 2)) +
      (|((n + ε : ℤ) : ℝ)| + |(n : ℝ)|) * Real.sqrt (8 * (1 + Real.exp ξ + Real.exp (-ξ)) ^ 2 *
        (2 + Real.exp ξ ^ 2 + Real.exp (-ξ) ^ 2)) := by
  set E := 1 + Real.exp ξ + Real.exp (-ξ) with hE
  set S := 2 + Real.exp ξ ^ 2 + Real.exp (-ξ) ^ 2 with hS
  set N := num (cT ξ t) x with hN
  set D := den (cT ξ t) x with hD
  set N' := -(Real.sin t) * x - Real.exp ξ * Real.cos t with hN'
  set D' := Real.exp (-ξ) * Real.cos t * x - Real.sin t with hD'
  set A := N ^ 2 + D ^ 2 with hA
  have hApos : 0 < A := num_sq_add_den_sq_pos _ _
  have hE1 : 1 ≤ E := by have := Real.exp_pos ξ; have := Real.exp_pos (-ξ); linarith
  have he1 : |Real.exp ξ| ≤ E := by rw [abs_of_pos (Real.exp_pos ξ)]; linarith [Real.exp_pos (-ξ)]
  have he2 : |Real.exp (-ξ)| ≤ E := by rw [abs_of_pos (Real.exp_pos _)]; linarith [Real.exp_pos ξ]
  have h1E : |(1 : ℝ)| ≤ E := by rw [abs_one]; exact hE1
  have hs := Real.abs_sin_le_one t
  have hc := Real.abs_cos_le_one t
  have hsn : |-(Real.sin t)| ≤ 1 := by rw [abs_neg]; exact hs
  have hcn : |-(Real.cos t)| ≤ 1 := by rw [abs_neg]; exact hc
  have bN : |N| ≤ E * (1 + |x|) := by
    have := abs_lin_le hE1 h1E he1 hc hsn (x := x)
    rw [hN, num_cT]; convert this using 2; ring
  have bD : |D| ≤ E * (1 + |x|) := by
    have := abs_lin_le hE1 he2 h1E hs hc (x := x)
    rw [hD, den_cT]; convert this using 2; ring
  have bN' : |N'| ≤ E * (1 + |x|) := by
    have := abs_lin_le hE1 h1E he1 hsn hcn (x := x)
    rw [hN']; convert this using 2; ring
  have bD' : |D'| ≤ E * (1 + |x|) := by
    have := abs_lin_le hE1 he2 h1E hc hsn (x := x)
    rw [hD']; convert this using 2; ring
  -- `1 + x² ≤ S A`
  have hSA : 1 + x ^ 2 ≤ S * A := by
    have h := one_add_sq_le_num_den (cT ξ t) x
    have h2 := cT_sq_le ξ t
    calc 1 + x ^ 2 ≤ _ := h
      _ ≤ S * A := mul_le_mul_of_nonneg_right h2 hApos.le
  have hx1 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (1 - |x|)]
  have hP : (|N| + |D|) * (|N'| + |D'|) ≤ 8 * E ^ 2 * (S * A) := by
    have hp1 : |N| + |D| ≤ 2 * E * (1 + |x|) := by linarith
    have hp2 : |N'| + |D'| ≤ 2 * E * (1 + |x|) := by linarith
    have h0 : 0 ≤ 2 * E * (1 + |x|) := by positivity
    calc (|N| + |D|) * (|N'| + |D'|) ≤ (2 * E * (1 + |x|)) * (2 * E * (1 + |x|)) :=
          mul_le_mul hp1 hp2 (by positivity) h0
      _ = 4 * E ^ 2 * (1 + |x|) ^ 2 := by ring
      _ ≤ 4 * E ^ 2 * (2 * (1 + x ^ 2)) := by gcongr
      _ ≤ 8 * E ^ 2 * (S * A) := by nlinarith [sq_nonneg E]
  have hq1 : |N * N' + D * D'| ≤ (|N| + |D|) * (|N'| + |D'|) := by
    calc |N * N' + D * D'| ≤ |N| * |N'| + |D| * |D'| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := by nlinarith [abs_nonneg N, abs_nonneg D, abs_nonneg N', abs_nonneg D']
  have hq2 : |N' * D - N * D'| ≤ (|N| + |D|) * (|N'| + |D'|) := by
    calc |N' * D - N * D'| ≤ |N'| * |D| + |N| * |D'| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ _ := by nlinarith [abs_nonneg N, abs_nonneg D, abs_nonneg N', abs_nonneg D']
  have hAC : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
  have hp2 : |N'| + |D'| ≤ 2 * E * (1 + |x|) := by linarith
  have hsq2 : (|N'| + |D'|) ^ 2 ≤ 8 * E ^ 2 * S * A := by
    have h0 : 0 ≤ |N'| + |D'| := by positivity
    calc (|N'| + |D'|) ^ 2 ≤ (2 * E * (1 + |x|)) ^ 2 := pow_le_pow_left₀ h0 hp2 2
      _ = 4 * E ^ 2 * (1 + |x|) ^ 2 := by ring
      _ ≤ 4 * E ^ 2 * (2 * (1 + x ^ 2)) := by gcongr
      _ ≤ 8 * E ^ 2 * (S * A) := by nlinarith [sq_nonneg E]
      _ = 8 * E ^ 2 * S * A := by ring
  have t1 : ‖weightExp ε ν * (((2 * (N * N' + D * D') : ℝ) : ℂ) / ((A : ℝ) : ℂ))‖ ≤
      ‖weightExp ε ν‖ * (16 * E ^ 2 * S) := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hApos]
    gcongr
    rw [div_le_iff₀ hApos, abs_mul, abs_two]
    have := hq1.trans hP
    linarith
  -- the two extra terms
  have hnorm_sub : ‖(N : ℂ) - I * (D : ℂ)‖ = Real.sqrt A := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [hA]; ring
  have hnorm_add : ‖(N : ℂ) + I * (D : ℂ)‖ = Real.sqrt A := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [hA]; ring
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hratio : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ‖((N' : ℂ) + σ * I * (D' : ℂ))‖ / Real.sqrt A ≤ Real.sqrt (8 * E ^ 2 * S) := by
    intro σ hσ
    have hn : ‖((N' : ℂ) + σ * I * (D' : ℂ))‖ ≤ |N'| + |D'| := by
      calc _ ≤ ‖(N' : ℂ)‖ + ‖σ * I * (D' : ℂ)‖ := norm_add_le _ _
        _ = |N'| + |D'| := by
          rcases hσ with h | h <;> simp [h, norm_mul]
    rw [div_le_iff₀ hsA]
    refine le_trans hn ?_
    have hrhs : 0 ≤ 8 * E ^ 2 * S := by positivity
    calc |N'| + |D'| ≤ Real.sqrt ((|N'| + |D'|) ^ 2) := by rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt ((8 * E ^ 2 * S) * A) := Real.sqrt_le_sqrt (by linarith [hsq2])
      _ = Real.sqrt (8 * E ^ 2 * S) * Real.sqrt A := Real.sqrt_mul hrhs A
  have t2 : ‖((n + ε : ℤ) : ℂ) * (((N' : ℂ) - I * (D' : ℂ)) / ((N : ℂ) - I * (D : ℂ)))‖ ≤
      |((n + ε : ℤ) : ℝ)| * Real.sqrt (8 * E ^ 2 * S) := by
    rw [norm_mul, norm_div, hnorm_sub, Complex.norm_intCast]
    gcongr
    have := hratio (-1) (Or.inr rfl)
    simpa [sub_eq_add_neg, neg_mul] using this
  have t3 : ‖(n : ℂ) * (((N' : ℂ) + I * (D' : ℂ)) / ((N : ℂ) + I * (D : ℂ)))‖ ≤
      |(n : ℝ)| * Real.sqrt (8 * E ^ 2 * S) := by
    rw [norm_mul, norm_div, hnorm_add, Complex.norm_intCast]
    gcongr
    have := hratio 1 (Or.inl rfl)
    simpa using this
  calc ‖rotLogF ε ν n ξ t x‖
      = ‖weightExp ε ν * (((2 * (N * N' + D * D') : ℝ) : ℂ) / ((A : ℝ) : ℂ)) +
          ((n + ε : ℤ) : ℂ) * (((N' : ℂ) - I * (D' : ℂ)) / ((N : ℂ) - I * (D : ℂ))) -
          (n : ℂ) * (((N' : ℂ) + I * (D' : ℂ)) / ((N : ℂ) + I * (D : ℂ)))‖ := rfl
    _ ≤ ‖weightExp ε ν * (((2 * (N * N' + D * D') : ℝ) : ℂ) / ((A : ℝ) : ℂ))‖ +
          ‖((n + ε : ℤ) : ℂ) * (((N' : ℂ) - I * (D' : ℂ)) / ((N : ℂ) - I * (D : ℂ)))‖ +
          ‖(n : ℂ) * (((N' : ℂ) + I * (D' : ℂ)) / ((N : ℂ) + I * (D : ℂ)))‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖weightExp ε ν‖ * (16 * E ^ 2 * S) + |((n + ε : ℤ) : ℝ)| * Real.sqrt (8 * E ^ 2 * S) +
          |(n : ℝ)| * Real.sqrt (8 * E ^ 2 * S) := by gcongr
    _ = _ := by ring

lemma norm_ofReal_sub_I_mul {N D : ℝ} : ‖(N : ℂ) - I * (D : ℂ)‖ = Real.sqrt (N ^ 2 + D ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring

lemma norm_ofReal_add_I_mul {N D : ℝ} : ‖(N : ℂ) + I * (D : ℂ)‖ = Real.sqrt (N ^ 2 + D ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring

/-- **The modulus of the smooth form**: `‖Q(N, D)‖ = (N² + D²)^{-1/2}`. -/
lemma norm_qF (n : ℤ) {N D : ℝ} (h : 0 < N ^ 2 + D ^ 2) :
    ‖qF ε ν n N D‖ = (N ^ 2 + D ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hr : Real.sqrt (N ^ 2 + D ^ 2) = Real.exp (Real.log (N ^ 2 + D ^ 2) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h]; congr 1; ring
  unfold qF
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_ofReal_sub_I_mul, norm_ofReal_add_I_mul,
    Complex.norm_exp, hr]
  have hre : (weightExp ε ν * ((Real.log (N ^ 2 + D ^ 2) : ℝ) : ℂ)).re =
      (-1 - (ε : ℝ)) / 2 * Real.log (N ^ 2 + D ^ 2) := by
    simp [weightExp, Complex.mul_re]
  rw [hre, exp_zpow, exp_zpow, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos h]
  congr 1
  push_cast
  ring

/-- **The size of `π(g) e_n`**: `‖Q(num g x, den g x)‖ ≤ (Σ g_ij²)^{1/2} (1 + x²)^{-1/2}`. -/
lemma norm_qF_le (n : ℤ) (g : SL2R) (x : ℝ) :
    ‖qF ε ν n (num g x) (den g x)‖ ≤
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hpos := num_sq_add_den_sq_pos g x
  have hS : 0 < g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 := by
    by_contra h; push Not at h
    have := one_add_sq_le_num_den g x
    nlinarith [sq_nonneg x]
  rw [norm_qF ε ν n hpos]
  exact rpow_neg_half_le_of_le hS (one_add_sq_le_num_den g x)

end Lightlike.Lorentz.SL2ROddPlancherel
