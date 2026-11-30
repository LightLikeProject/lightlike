import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffDeriv
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffForm

/-!
# The matrix coefficients of the principal series and their ladder relations

`Φ^{ε,ν}_{m,n}(ξ) = ⟪e_m, π(a(ξ)) e_n⟫` for the weight vectors `e_k` of `P^{ε,iν}` (`mcoefO`; `a(ξ) = diag(e^{ξ/2}, e^{-ξ/2})`).
Its `KAK` form is `⟪e_m, π(k_α a(ξ) k_θ) e_n⟫ = e^{-i((2m+ε)α + (2n+ε)θ)} Φ_{m,n}(ξ)` (`inner_weightL2_kak`), its
derivative is `Φ' = ((s - n)/2) Φ_{m,n+1} + ((s + n + ε)/2) Φ_{m,n-1}` (`hasDerivAt_mcoefO`), and the rotation relation
`2 ((n + ε/2) cosh ξ - (m + ε/2)) Φ_{m,n} = - sinh ξ ((s - n) Φ_{m,n+1} - (s + n + ε) Φ_{m,n-1})` (`mcoefO_rot_rel`),
from the derivative of `t ↦ ⟪π(a(-ξ)) e_m, π(c(t)) e_n⟫ = e^{-i(2m+ε)t} Φ_{m,n}(ξ)` along `c(t) = a(-ξ) k_t a(ξ)`,
give the ladder relations of the radial Casimir equation (`ladUp_mcoefO`, `ladDown_mcoefO`).
-/

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz Lightlike.Lorentz.SL2RPlancherel

variable (ε : ℤ) (ν : ℝ)

/-- **The radial matrix coefficient** `Φ_{m,n}(ξ) = ⟪e_m, π(a(ξ)) e_n⟫`. -/
def mcoefO (m n : ℤ) (ξ : ℝ) : ℂ :=
  inner ℂ (weightL2 ε ν m) (principalSeries ε ν (aR ξ) (weightL2 ε ν n))

lemma mcoefO_eq_diagPairing (m n : ℤ) (ξ : ℝ) : mcoefO ε ν m n ξ = diagPairing ε ν m n (ξ / 2) := rfl

/-- **The derivative of the radial matrix coefficients.** -/
theorem hasDerivAt_mcoefO (m n : ℤ) (ξ : ℝ) :
    HasDerivAt (mcoefO ε ν m n)
      (((weightExp ε ν - n) / 2) * mcoefO ε ν m (n + 1) ξ +
        ((weightExp ε ν + n + ε) / 2) * mcoefO ε ν m (n - 1) ξ) ξ := by
  have h := hasDerivAt_diagPairing_at ε ν m n (ξ / 2)
  have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) ξ := by simpa using (hasDerivAt_id ξ).div_const 2
  have h2 := h.scomp ξ hh
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [mcoefO_eq_diagPairing, Complex.real_smul]
  push_cast
  ring

/-- **The `KAK` form of the matrix coefficients.** -/
theorem inner_weightL2_kak (α ξ θ : ℝ) (m n : ℤ) :
    inner ℂ (weightL2 ε ν m) (principalSeries ε ν (rot α * aR ξ * rot θ) (weightL2 ε ν n)) =
      Complex.exp (-(((2 * m + ε : ℤ) : ℂ) * (α : ℂ) * I + ((2 * n + ε : ℤ) : ℂ) * (θ : ℂ) * I)) *
        mcoefO ε ν m n ξ := by
  have hadj : ∀ v : L2R, inner ℂ (weightL2 ε ν m) (principalSeries ε ν (rot α) v) =
      inner ℂ (principalSeries ε ν (rot (-α)) (weightL2 ε ν m)) v := by
    intro v
    have h := principalSeries_inner ε ν (rot (-α)) (weightL2 ε ν m) (principalSeries ε ν (rot α) v)
    rw [← h]
    congr 1
    rw [← mul_apply_eq_comp, ← principalSeries_mul, ← rot_add, neg_add_cancel, rot_zero,
      principalSeries_one, one_apply_eq_self]
  rw [principalSeries_mul, principalSeries_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, principalSeries_rot_weightL2, map_smul, hadj,
    principalSeries_rot_weightL2, inner_smul_left, inner_smul_right, mcoefO, ← mul_assoc,
    ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- **The exact rotation identity**: `⟪π(a(-ξ)) e_m, π(c(t)) e_n⟫ = e^{-i(2m+ε)t} Φ_{m,n}(ξ)`. -/
theorem inner_cT_eq (ξ t : ℝ) (m n : ℤ) :
    inner ℂ (principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m))
        (principalSeries ε ν (cT ξ t) (weightL2 ε ν n)) =
      Complex.exp (-(((2 * m + ε : ℤ) : ℂ) * (t : ℂ) * I)) * mcoefO ε ν m n ξ := by
  have hu := principalSeries_inner ε ν (aR ξ) (principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m))
    (principalSeries ε ν (cT ξ t) (weightL2 ε ν n))
  rw [← hu, ← mul_apply_eq_comp, ← principalSeries_mul, aR_mul_aR_neg,
    principalSeries_one, one_apply_eq_self, ← mul_apply_eq_comp,
    ← principalSeries_mul, aR_mul_cT]
  have h := inner_weightL2_kak ε ν t ξ 0 m n
  rw [rot_zero, mul_one] at h
  rw [h]
  congr 1
  push_cast
  ring_nf

/-- `⟪π(a(-ξ)) e_m, e_k⟫ = Φ_{m,k}(ξ)`. -/
lemma inner_aR_neg_weightL2 (ξ : ℝ) (m k : ℤ) :
    inner ℂ (principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m)) (weightL2 ε ν k) = mcoefO ε ν m k ξ := by
  have hu := principalSeries_inner ε ν (aR ξ) (principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m))
    (weightL2 ε ν k)
  rw [← hu, ← mul_apply_eq_comp, ← principalSeries_mul, aR_mul_aR_neg,
    principalSeries_one, one_apply_eq_self, mcoefO]

/-- `∫ conj(f x) e_k(x) dx = ⟪f, e_k⟫`. -/
lemma integral_conj_mul_weightVec (k : ℤ) (f : L2R) :
    ∫ x, (starRingEnd ℂ) (f x) * weightVec ε ν k x = inner ℂ f (weightL2 ε ν k) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weightL2_ae ε ν k] with x hx
  rw [RCLike.inner_apply', hx]

/-- `π(g) e_n` agrees almost everywhere with its smooth form. -/
lemma coeFn_principalSeries_weightL2 (n : ℤ) (g : SL2R) :
    (principalSeries ε ν g (weightL2 ε ν n) : ℝ → ℂ) =ᵐ[volume]
      fun x => qF ε ν n (num g x) (den g x) := by
  have h2 := coeFn_principalSeries ε ν g (weightL2 ε ν n)
  have h3 := ae_eq_comp_mob g (weightL2_ae ε ν n)
  filter_upwards [h2, h3, ae_den_ne_zero g] with x e2 e3 hx
  simp only [Function.comp_apply] at e3
  rw [e2]
  have := act_weightVec_eq ε ν n g x hx
  rw [act] at this
  rw [show (weightL2 ε ν n : ℝ → ℂ) (mob g x) = weightVec ε ν n (mob g x) from e3, this]

set_option maxHeartbeats 800000 in
/-- **The rotation relation of the matrix coefficients**:
`((2n + ε) cosh ξ - (2m + ε)) Φ_{m,n}(ξ) = - sinh ξ ((s - n) Φ_{m,n+1}(ξ) - (s + n + ε) Φ_{m,n-1}(ξ))`. -/
theorem mcoefO_rot_rel (ξ : ℝ) (m n : ℤ) :
    (((2 * n + ε : ℤ) : ℂ) * Real.cosh ξ - ((2 * m + ε : ℤ) : ℂ)) * mcoefO ε ν m n ξ =
      -(Real.sinh ξ : ℂ) * ((weightExp ε ν - n) * mcoefO ε ν m (n + 1) ξ -
        (weightExp ε ν + n + ε) * mcoefO ε ν m (n - 1) ξ) := by
  set f : L2R := principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m) with hf
  set Q : ℝ → ℝ → ℂ := fun t x => qF ε ν n (num (cT ξ t) x) (den (cT ξ t) x) with hQ
  set F : ℝ → ℝ → ℂ := fun t x => (starRingEnd ℂ) (f x) * Q t x with hF
  set F' : ℝ → ℝ → ℂ := fun t x => (starRingEnd ℂ) (f x) * (Q t x * rotLogF ε ν n ξ t x) with hF'
  set K : ℝ → ℂ := fun x => -(I * (2 * n + ε) * Real.cosh ξ) * weightVec ε ν n x -
      I * Real.sinh ξ * (weightExp ε ν - n) * weightVec ε ν (n + 1) x +
      I * Real.sinh ξ * (weightExp ε ν + n + ε) * weightVec ε ν (n - 1) x with hK
  set S : ℝ := 2 + Real.exp ξ ^ 2 + Real.exp (-ξ) ^ 2 with hS
  set M : ℝ := ‖weightExp ε ν‖ * (16 * (1 + Real.exp ξ + Real.exp (-ξ)) ^ 2 * S) +
      (|((n + ε : ℤ) : ℝ)| + |(n : ℝ)|) * Real.sqrt (8 * (1 + Real.exp ξ + Real.exp (-ξ)) ^ 2 * S) with hM
  have hQd : ∀ t x, HasDerivAt (fun t => Q t x) (Q t x * rotLogF ε ν n ξ t x) t := fun t x =>
    hasDerivAt_qF_comp ε ν n (hasDerivAt_num_cT ξ x t) (hasDerivAt_den_cT ξ x t)
      (num_sq_add_den_sq_pos _ _)
  have hK0 : ∀ x, Q 0 x * rotLogF ε ν n ξ 0 x = K x := fun x =>
    (hQd 0 x).unique (hasDerivAt_qF_cT_zero ε ν n ξ x)
  have hQae : ∀ t, (principalSeries ε ν (cT ξ t) (weightL2 ε ν n) : ℝ → ℂ) =ᵐ[volume] Q t := fun t =>
    coeFn_principalSeries_weightL2 ε ν n (cT ξ t)
  set r : L2R := memLp_rpow_neg_half.toLp _ with hr
  have hrae : (r : ℝ → ℂ) =ᵐ[volume] fun x => (((1 + x ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) :=
    MemLp.coeFn_toLp _
  set bound : ℝ → ℝ := fun x => S ^ ((1 : ℝ) / 2) * M * ‖(starRingEnd ℂ) (f x) * r x‖ with hbound
  have hbi : Integrable bound := (integrable_conj_mul f r).norm.const_mul _
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hrae] with x hx t _
    have hq := norm_qF_le ε ν n (cT ξ t) x
    have hsq : ((cT ξ t) 0 0 ^ 2 + (cT ξ t) 0 1 ^ 2 + (cT ξ t) 1 0 ^ 2 + (cT ξ t) 1 1 ^ 2) ^ ((1 : ℝ) / 2) ≤
        S ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (cT_sq_le ξ t) (by norm_num)
    have hR := norm_rotLogF_le ε ν n ξ t x
    have hrx : ‖r x‖ = (1 + x ^ 2) ^ (-(1 : ℝ) / 2) := by
      rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [hF', hbound, norm_mul, Complex.norm_conj, hrx]
    have h1 : ‖Q t x‖ ≤ S ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-(1 : ℝ) / 2) :=
      hq.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
    calc ‖f x‖ * (‖Q t x‖ * ‖rotLogF ε ν n ξ t x‖)
        ≤ ‖f x‖ * ((S ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-(1 : ℝ) / 2)) * M) := by
          gcongr
      _ = S ^ ((1 : ℝ) / 2) * M * (‖f x‖ * (1 + x ^ 2) ^ (-(1 : ℝ) / 2)) := by ring
  have hFm : ∀ t, AEStronglyMeasurable (F t) volume := fun t =>
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      (Lp.aestronglyMeasurable (principalSeries ε ν (cT ξ t) (weightL2 ε ν n)))).congr
      (by filter_upwards [hQae t] with x hx; simp only [hF, Pi.mul_apply, hx])
  have hFi : Integrable (F 0) :=
    (integrable_conj_mul f (principalSeries ε ν (cT ξ 0) (weightL2 ε ν n))).congr
      (by filter_upwards [hQae 0] with x hx; simp only [hF, hx])
  have hF'0 : F' 0 = fun x => (starRingEnd ℂ) (f x) * K x := by
    funext x; simp only [hF', hK0]
  have hKc : Continuous K := by
    simp only [hK]
    exact (((continuous_const.mul (continuous_weightVec ε ν n)).sub
      (continuous_const.mul (continuous_weightVec ε ν (n + 1)))).add
      (continuous_const.mul (continuous_weightVec ε ν (n - 1))))
  have hF'm : AEStronglyMeasurable (F' 0) volume := by
    rw [hF'0]
    exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      hKc.aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := 0)
    (bound := bound) (Metric.ball_mem_nhds 0 one_pos) (Filter.Eventually.of_forall hFm) hFi hF'm
    hb hbi (Filter.Eventually.of_forall fun x t _ => (hQd t x).const_mul _)
  have hfun : (fun t : ℝ => ∫ x, F t x) =
      fun t : ℝ => Complex.exp (-(((2 * m + ε : ℤ) : ℂ) * (t : ℂ) * I)) * mcoefO ε ν m n ξ := by
    funext t
    rw [← inner_cT_eq ε ν ξ t m n, inner_principalSeries_weightL2]
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(((2 * m + ε : ℤ) : ℂ) * (t : ℂ) * I)) *
      mcoefO ε ν m n ξ) (-(((2 * m + ε : ℤ) : ℂ) * I) * mcoefO ε ν m n ξ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(((2 * m + ε : ℤ) : ℂ) * (t : ℂ) * I))
        (-(((2 * m + ε : ℤ) : ℂ) * I)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-(((2 * m + ε : ℤ) : ℂ) * I)))
      convert this using 1
      · funext t; simp; ring
      · simp
    have := h1.cexp.mul_const (mcoefO ε ν m n ξ)
    convert this using 1
    simp
  rw [hfun] at h
  have huniq := h.2.unique hexp
  rw [hF'0] at huniq
  have hint : ∀ k : ℤ, Integrable (fun x => (starRingEnd ℂ) (f x) * weightVec ε ν k x) := fun k =>
    (integrable_conj_mul f (weightL2 ε ν k)).congr
      (by filter_upwards [weightL2_ae ε ν k] with x hx
          rw [hx])
  have hev : ∀ k : ℤ, ∫ x, (starRingEnd ℂ) (f x) * weightVec ε ν k x = mcoefO ε ν m k ξ := fun k => by
    rw [integral_conj_mul_weightVec, hf, inner_aR_neg_weightL2]
  have hsplit : ∫ x, (starRingEnd ℂ) (f x) * K x =
      -(I * (2 * n + ε) * Real.cosh ξ) * mcoefO ε ν m n ξ -
        I * Real.sinh ξ * (weightExp ε ν - n) * mcoefO ε ν m (n + 1) ξ +
        I * Real.sinh ξ * (weightExp ε ν + n + ε) * mcoefO ε ν m (n - 1) ξ := by
    have e : (fun x => (starRingEnd ℂ) (f x) * K x) = fun x =>
        (-(I * (2 * n + ε) * Real.cosh ξ) * ((starRingEnd ℂ) (f x) * weightVec ε ν n x) -
          I * Real.sinh ξ * (weightExp ε ν - n) * ((starRingEnd ℂ) (f x) * weightVec ε ν (n + 1) x)) +
        I * Real.sinh ξ * (weightExp ε ν + n + ε) * ((starRingEnd ℂ) (f x) * weightVec ε ν (n - 1) x) := by
      funext x; simp only [hK]; ring
    rw [e, integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
      hev, hev, hev]
    all_goals first
      | exact ((hint n).const_mul _).sub ((hint (n + 1)).const_mul _)
      | exact (hint _).const_mul _
  rw [hsplit] at huniq
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at huniq ⊢
  linear_combination I * huniq + (((2 * (n : ℂ) + ε) * (Real.cosh ξ : ℂ) - (2 * (m : ℂ) + ε)) *
    mcoefO ε ν m n ξ + (Real.sinh ξ : ℂ) * ((weightExp ε ν - n) * mcoefO ε ν m (n + 1) ξ -
      (weightExp ε ν + n + ε) * mcoefO ε ν m (n - 1) ξ)) * Complex.I_sq

/-- **The raising operator on the matrix coefficients**, in the ladder type `(n + ε/2, -(m + ε/2))`:
`ladUp_{n + ε/2, -(m + ε/2)} Φ_{m,n} = (s - n) Φ_{m,n+1}` for `ξ ≠ 0`. -/
theorem ladUp_mcoefO (m n : ℤ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ladUp ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ =
      (weightExp ε ν - n) * mcoefO ε ν m (n + 1) ξ := by
  have hs : (Real.sinh ξ : ℂ) ≠ 0 := by exact_mod_cast fun h => hξ (Real.sinh_eq_zero.1 h)
  have e := sinh_mul_ladCoeff ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) hξ
  have R := mcoefO_rot_rel ε ν ξ m n
  apply mul_left_cancel₀ hs
  rw [ladUp, (hasDerivAt_mcoefO ε ν m n ξ).deriv]
  push_cast at e R ⊢
  linear_combination (-1 / 2 : ℂ) * R - mcoefO ε ν m n ξ * e

/-- **The lowering operator on the matrix coefficients**:
`ladDown_{n + ε/2, -(m + ε/2)} Φ_{m,n} = -(s + n + ε) Φ_{m,n-1}` for `ξ ≠ 0`. -/
theorem ladDown_mcoefO (m n : ℤ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ladDown ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ =
      -(weightExp ε ν + n + ε) * mcoefO ε ν m (n - 1) ξ := by
  have hs : (Real.sinh ξ : ℂ) ≠ 0 := by exact_mod_cast fun h => hξ (Real.sinh_eq_zero.1 h)
  have e := sinh_mul_ladCoeff ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) hξ
  have R := mcoefO_rot_rel ε ν ξ m n
  apply mul_left_cancel₀ hs
  rw [ladDown, (hasDerivAt_mcoefO ε ν m n ξ).deriv]
  push_cast at e R ⊢
  linear_combination (-1 / 2 : ℂ) * R - mcoefO ε ν m n ξ * e

end Lightlike.Lorentz.SL2ROddPlancherel
