import Mathlib
import Lightlike.Lorentz.SL2RIrreducible.PrincipalLadder

/-!
# The derivative of the diagonal matrix coefficients at every point

For the principal series `P^{ε,iν}` and its weight vectors `e_k` (`weightL2 ε ν k`),
`t ↦ Φ_{j,k}(t) = ⟪e_j, π(exp(tH)) e_k⟫` is differentiable at every `t₀` with
`Φ_{j,k}'(t₀) = (s - k) Φ_{j,k+1}(t₀) + (s + k + ε) Φ_{j,k-1}(t₀)`, `s = (iν - 1 - ε)/2`
(`hasDerivAt_diagPairing_at`): the generator of the diagonal subgroup acts by the ladder relation
`x e_k' - w e_k = ((s - k)/2) e_{k+1} + ((s + k + ε)/2) e_{k-1}` and the dilation by `e^{2t₀}` is controlled by
`norm_weightVec_scale_le`.  The case `t₀ = 0` is `hasDerivAt_diagPairing`.
-/

open MeasureTheory Complex Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R

variable (ε : ℤ) (ν : ℝ)

/-- **Scaling by `e^{2t}`, `|t| < R`, costs at most the factor `e^{2R}`** in the modulus of a weight vector. -/
lemma norm_weightVec_scale_le (m j : ℤ) {R t : ℝ} (ht : |t| < R) (x : ℝ) :
    ‖weightVec ε ν m (Real.exp (2 * t) * x)‖ ≤ Real.exp (2 * R) * ‖weightVec ε ν j x‖ := by
  have hx := one_add_sq_pos x
  have hy : 0 < 1 + (Real.exp (2 * t) * x) ^ 2 := one_add_sq_pos _
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, norm_weightVec_sq,
    mul_pow (Real.exp (2 * R)), norm_weightVec_sq, show Real.exp (2 * R) ^ 2 = Real.exp (4 * R) by
      rw [sq, ← Real.exp_add]; ring_nf]
  have h1 : 1 ≤ Real.exp (4 * R) := Real.one_le_exp (by linarith [abs_nonneg t, (abs_lt.mp ht).2])
  have h2 : 1 ≤ Real.exp (4 * R) * Real.exp (4 * t) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [(abs_lt.mp ht).1])
  have h3 : (Real.exp (2 * t) * x) ^ 2 = Real.exp (4 * t) * x ^ 2 := by
    rw [mul_pow, sq (Real.exp (2 * t)), ← Real.exp_add]; ring_nf
  have key : 1 + x ^ 2 ≤ Real.exp (4 * R) * (1 + (Real.exp (2 * t) * x) ^ 2) := by
    rw [h3]
    nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  calc (1 + (Real.exp (2 * t) * x) ^ 2)⁻¹
      = (1 + x ^ 2) / (1 + (Real.exp (2 * t) * x) ^ 2) * (1 + x ^ 2)⁻¹ := by field_simp
    _ ≤ Real.exp (4 * R) * (1 + x ^ 2)⁻¹ := by
      gcongr
      rw [div_le_iff₀ hy]; exact key

/-- The integrand of the matrix coefficient `⟪e_j, π(exp(tH)) e_m⟫` is integrable. -/
lemma integrable_conj_mul_diagPhase (j m : ℤ) (t : ℝ) :
    Integrable (fun x => conj (weightVec ε ν j x) * diagPhase ε ν m t x) := by
  have hc : ∀ m, Continuous (weightVec ε ν m) := continuous_weightVec ε ν
  have hcont : Continuous fun x => conj (weightVec ε ν j x) * diagPhase ε ν m t x := by
    unfold diagPhase
    have := hc j
    have := hc m
    fun_prop
  set R : ℝ := |t| + 1 with hR
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (Real.exp R * Real.exp (2 * R)))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hn1 : ‖Complex.exp (-(t : ℂ) * (I * ν - 1))‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    simp [Complex.mul_re]
    linarith [le_abs_self t]
  have hp := norm_weightVec_scale_le ε ν m j (show |t| < R by rw [hR]; linarith) x
  calc ‖conj (weightVec ε ν j x) * diagPhase ε ν m t x‖
      = ‖weightVec ε ν j x‖ * (‖Complex.exp (-(t : ℂ) * (I * ν - 1))‖ *
          ‖weightVec ε ν m (Real.exp (2 * t) * x)‖) := by
        unfold diagPhase
        rw [norm_mul, RCLike.norm_conj, norm_mul]
    _ ≤ ‖weightVec ε ν j x‖ * (Real.exp R * (Real.exp (2 * R) * ‖weightVec ε ν j x‖)) := by
        gcongr
    _ = Real.exp R * Real.exp (2 * R) * ‖weightVec ε ν j x‖ ^ 2 := by ring
    _ = Real.exp R * Real.exp (2 * R) * (1 + x ^ 2)⁻¹ := by rw [norm_weightVec_sq ε ν j x]

/-- **The derivative of the diagonal matrix coefficient at every point**:
`Φ_{j,k}'(t₀) = (s - k) Φ_{j,k+1}(t₀) + (s + k + ε) Φ_{j,k-1}(t₀)`. -/
theorem hasDerivAt_diagPairing_at (j k : ℤ) (t₀ : ℝ) :
    HasDerivAt (diagPairing ε ν j k)
      ((weightExp ε ν - k) * diagPairing ε ν j (k + 1) t₀ +
        (weightExp ε ν + k + ε) * diagPairing ε ν j (k - 1) t₀) t₀ := by
  have hc : ∀ m, Continuous (weightVec ε ν m) := continuous_weightVec ε ν
  set R : ℝ := |t₀| + 1 with hR
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 2 * Real.exp R * ((‖ladderUp ε ν k‖ + ‖ladderDown ε ν k‖) * Real.exp (2 * R)) := ⟨_, rfl⟩
  have hfun : diagPairing ε ν j k = fun t => ∫ x, conj (weightVec ε ν j x) * diagPhase ε ν k t x :=
    funext (diagPairing_eq_integral ε ν k j)
  have hcont : ∀ t, Continuous fun x => conj (weightVec ε ν j x) * diagPhase ε ν k t x := by
    intro t
    unfold diagPhase
    have := hc j
    have := hc k
    fun_prop
  have hcontD : ∀ t, Continuous fun x => diagPairingDeriv ε ν k j t x := by
    intro t
    unfold diagPairingDeriv
    have := hc j
    have := hc (k + 1)
    have := hc (k - 1)
    fun_prop
  have hsq := norm_weightVec_sq ε ν j
  have hint0 := integrable_conj_mul_diagPhase ε ν j k t₀
  have hbound : ∀ x, ∀ t ∈ Metric.ball t₀ 1, ‖diagPairingDeriv ε ν k j t x‖ ≤
      C * (1 + x ^ 2)⁻¹ := by
    intro x t ht
    have ht1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    have htR : |t| < R := by
      have := abs_le.mp ht1.le
      rw [hR]
      calc |t| = |(t - t₀) + t₀| := by ring_nf
        _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
        _ < 1 + |t₀| := by linarith
        _ = |t₀| + 1 := by ring
    have hn1 : ‖Complex.exp (-(t : ℂ) * (I * ν - 1))‖ ≤ Real.exp R := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      simp [Complex.mul_re]
      linarith [le_abs_self t]
    have hp := norm_weightVec_scale_le ε ν (k + 1) j htR x
    have hm := norm_weightVec_scale_le ε ν (k - 1) j htR x
    have hn2 : ‖ladderUp ε ν k * weightVec ε ν (k + 1) (Real.exp (2 * t) * x) +
        ladderDown ε ν k * weightVec ε ν (k - 1) (Real.exp (2 * t) * x)‖ ≤
        (‖ladderUp ε ν k‖ + ‖ladderDown ε ν k‖) * (Real.exp (2 * R) * ‖weightVec ε ν j x‖) := by
      calc _ ≤ ‖ladderUp ε ν k * weightVec ε ν (k + 1) (Real.exp (2 * t) * x)‖ +
            ‖ladderDown ε ν k * weightVec ε ν (k - 1) (Real.exp (2 * t) * x)‖ := norm_add_le _ _
        _ = ‖ladderUp ε ν k‖ * ‖weightVec ε ν (k + 1) (Real.exp (2 * t) * x)‖ +
            ‖ladderDown ε ν k‖ * ‖weightVec ε ν (k - 1) (Real.exp (2 * t) * x)‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ ‖ladderUp ε ν k‖ * (Real.exp (2 * R) * ‖weightVec ε ν j x‖) +
            ‖ladderDown ε ν k‖ * (Real.exp (2 * R) * ‖weightVec ε ν j x‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
        _ = _ := by ring
    calc ‖diagPairingDeriv ε ν k j t x‖
        = ‖weightVec ε ν j x‖ * (2 * ‖Complex.exp (-(t : ℂ) * (I * ν - 1))‖ *
            ‖ladderUp ε ν k * weightVec ε ν (k + 1) (Real.exp (2 * t) * x) +
              ladderDown ε ν k * weightVec ε ν (k - 1) (Real.exp (2 * t) * x)‖) := by
          unfold diagPairingDeriv
          rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      _ ≤ ‖weightVec ε ν j x‖ * (2 * Real.exp R *
            ((‖ladderUp ε ν k‖ + ‖ladderDown ε ν k‖) * (Real.exp (2 * R) * ‖weightVec ε ν j x‖))) := by
          gcongr
      _ = C * ‖weightVec ε ν j x‖ ^ 2 := by rw [hC]; ring
      _ = C * (1 + x ^ 2)⁻¹ := by rw [hsq x]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => conj (weightVec ε ν j x) * diagPhase ε ν k t x)
    (F' := fun t x => diagPairingDeriv ε ν k j t x) (x₀ := t₀)
    (bound := fun x => C * (1 + x ^ 2)⁻¹) (s := Metric.ball t₀ 1)
    (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable) hint0
    (hcontD t₀).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) (integrable_inv_one_add_sq.const_mul C)
    (Filter.Eventually.of_forall fun x t _ => by
      exact (hasDerivAt_diagPhase ε ν k t x).const_mul (conj (weightVec ε ν j x)))
  rw [hfun]
  refine hmain.2.congr_deriv ?_
  have e0 : ∀ x, diagPairingDeriv ε ν k j t₀ x =
      (2 * ladderUp ε ν k) * (conj (weightVec ε ν j x) * diagPhase ε ν (k + 1) t₀ x) +
      (2 * ladderDown ε ν k) * (conj (weightVec ε ν j x) * diagPhase ε ν (k - 1) t₀ x) := by
    intro x; simp [diagPairingDeriv, diagPhase]; ring
  simp_rw [e0]
  rw [integral_add ((integrable_conj_mul_diagPhase ε ν j (k + 1) t₀).const_mul _)
    ((integrable_conj_mul_diagPhase ε ν j (k - 1) t₀).const_mul _), integral_const_mul,
    integral_const_mul, ← diagPairing_eq_integral, ← diagPairing_eq_integral]
  unfold ladderUp ladderDown
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
