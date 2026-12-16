import Lightlike.HarmonicAnalysis.CompactBoson

/-!
# The momentum sum of the compact boson is not `S`-invariant, at every radius

`bosonMomentumZ_not_S` (in `CompactBoson.lean`) shows that, without the winding sum, the partition function fails to
be invariant under `τ ↦ -1/τ` at the single radius `r = 1/√2`. Here the failure is proved for **every** radius
`r > 0`: for `τ = i t` with `t > 8 r²` and `2 r² t ≥ 1` (for instance `t = 8 r² + 1/r²`),
`Z_mom(r, -1/τ) ≠ Z_mom(r, τ)`.

With the winding sum the partition function `compactBosonZ` is invariant under `τ ↦ τ + 1` (`compactBosonZ_add_one`),
under `τ ↦ -1/τ` (`compactBosonZ_S`) and under `r ↦ 1/(2r)` (`compactBosonZ_dual`), as in Ginsparg, *Applied conformal
field theory*, arXiv:hep-th/9108028, §8, eqs. (8.6) and (8.7).

The proof compares sizes. `Z_mom(r, τ) = θ₃(i t/(2r²)) / |η(τ)|²`, and `|η(-1/τ)|² = |τ| |η(τ)|²`, so equality would
give `‖θ₃(i/(2r² t))‖ = t ‖θ₃(i t/(2r²))‖`. By `θ₃(i/s) = √s θ₃(i s)` the left side is
`√(2r²t) ‖θ₃(2r² t i)‖ ≤ 2 √(2r²t)` (as `θ₃(i s) ≤ 2` for `s ≥ 1`), while the right side is `≥ t`
(as `θ₃(i u) ≥ 1`). Hence `t ≤ 2 √(2r²t)`, i.e. `t ≤ 8 r²`.
-/

open Complex Real

noncomputable section

namespace Lightlike.HarmonicAnalysis

/-- **A uniform upper bound for `θ₃` on the imaginary axis**: `‖θ₃(i s)‖ ≤ 2` for `s ≥ 1`
(from Mathlib's `norm_jacobiTheta_sub_one_le` and `e^{-π s} ≤ 1/4`). -/
lemma norm_jacobiTheta_I_mul_le_two {s : ℝ} (hs : 1 ≤ s) : ‖jacobiTheta (I * (s : ℂ))‖ ≤ 2 := by
  have hT : 0 < (I * (s : ℂ)).im := by simp; linarith
  have h := norm_jacobiTheta_sub_one_le hT
  rw [show (I * (s : ℂ)).im = s by simp] at h
  have hx0 : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hexp : 4 ≤ Real.exp (π * s) := by
    have h1 := Real.add_one_le_exp (π * s)
    have h2 : 3 ≤ π * s := by nlinarith [Real.pi_gt_three]
    linarith
  have hx : Real.exp (-π * s) ≤ 1 / 4 := by
    rw [neg_mul, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by simpa using hexp)
  have hone : 0 < 1 - Real.exp (-π * s) := by linarith
  have h3 : 2 / (1 - Real.exp (-π * s)) * Real.exp (-π * s) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hone]
    linarith
  calc ‖jacobiTheta (I * (s : ℂ))‖ = ‖(jacobiTheta (I * (s : ℂ)) - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖jacobiTheta (I * (s : ℂ)) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_one]
        exact add_le_add (h.trans h3) le_rfl
    _ = 2 := by norm_num

/-- **`‖θ₃(i/s)‖ = √s ‖θ₃(i s)‖`** for `s > 0` (the modular `S`-transformation of `θ₃` on the imaginary axis). -/
lemma norm_jacobiTheta_I_mul_inv {s : ℝ} (hs : 0 < s) :
    ‖jacobiTheta (I * ((1 / s : ℝ) : ℂ))‖ = Real.sqrt s * ‖jacobiTheta (I * (s : ℂ))‖ := by
  have hτ : 0 < (I * (s : ℂ)).im := by simpa using hs
  have h := theta3_S hτ
  rw [theta3_eq_jacobiTheta, theta3_eq_jacobiTheta] at h
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hq : (-1 / (I * (s : ℂ))) = I * ((1 / s : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [hq] at h
  have hsq : (-I * (I * (s : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt s : ℝ) : ℂ) := by
    rw [show -I * (I * (s : ℂ)) = (s : ℂ) by ring_nf; rw [Complex.I_sq]; ring, cpow_half_of_real_pos hs]
  rw [hsq] at h
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The parameter `bT r (i t) = i t/(2r²)` is purely imaginary, with imaginary part `t/(2r²)`. -/
lemma bT_I_mul (r t : ℝ) : bT r (I * (t : ℂ)) = I * ((t / (2 * r ^ 2) : ℝ) : ℂ) := by
  unfold bT
  rw [show (I * (t : ℂ)).im = t by simp]
  push_cast
  ring

/-- The imaginary part of `i x` for real `x` is `x`. -/
lemma I_mul_ofReal_im (x : ℝ) : (I * (x : ℂ)).im = x := by simp

/-- `-1/(i t) = i (1/t)`. -/
lemma neg_inv_I_mul {t : ℝ} (ht : 0 < t) : (-1 / (I * (t : ℂ))) = I * ((1 / t : ℝ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  rw [Complex.I_sq]

/-- **Explicit failure of `S`-invariance of the momentum sum at radius `r`**: for `τ = i t` with `t > 8 r²` and
`2 r² t ≥ 1`, `Z_mom(r, -1/τ) ≠ Z_mom(r, τ)`. -/
theorem bosonMomentumZ_not_S_I_mul {r t : ℝ} (hr : 0 < r) (ht : 8 * r ^ 2 < t) (hs : 1 ≤ 2 * r ^ 2 * t) :
    bosonMomentumZ r (-1 / (I * (t : ℂ))) ≠ bosonMomentumZ r (I * (t : ℂ)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have htpos : 0 < t := lt_trans (by positivity) ht
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using htpos
  have hq := neg_inv_I_mul htpos
  have hτ' : 0 < (-1 / (I * (t : ℂ))).im := by
    rw [hq]; simpa using htpos
  have hspos : 0 < 2 * r ^ 2 * t := by positivity
  intro h
  unfold bosonMomentumZ at h
  rw [tsum_bosonTerm_zero hr.ne' hτ', tsum_bosonTerm_zero hr.ne' hτ, norm_sq_eta_S hτ] at h
  have hE : (((‖ModularForm.eta (I * (t : ℂ))‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    have := norm_ne_zero_iff.2 (ModularForm.eta_ne_zero hτ)
    exact_mod_cast pow_ne_zero 2 this
  have hnτ : ‖(I * (t : ℂ))‖ = t := by simp [abs_of_pos htpos]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  rw [hnτ, ofReal_mul, div_eq_div_iff (mul_ne_zero htC hE) hE] at h
  have hA : jacobiTheta (bT r (-1 / (I * (t : ℂ)))) = jacobiTheta (bT r (I * (t : ℂ))) * (t : ℂ) := by
    apply mul_right_cancel₀ hE
    linear_combination h
  have hnA := congrArg norm hA
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos] at hnA
  simp only [hq, bT_I_mul] at hnA
  rw [show (1 / t) / (2 * r ^ 2) = 1 / (2 * r ^ 2 * t) by field_simp,
    norm_jacobiTheta_I_mul_inv hspos] at hnA
  have hU : ‖jacobiTheta (I * ((2 * r ^ 2 * t : ℝ) : ℂ))‖ ≤ 2 := norm_jacobiTheta_I_mul_le_two hs
  have hL : 1 ≤ ‖jacobiTheta (I * ((t / (2 * r ^ 2) : ℝ) : ℂ))‖ :=
    (jacobiTheta_I_mul_re_ge_one (by positivity)).trans (Complex.re_le_norm _)
  set q := Real.sqrt (2 * r ^ 2 * t) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 2 * r ^ 2 * t := Real.sq_sqrt hspos.le
  have h1 : t ≤ 2 * q := by
    have e1 : t * 1 ≤ ‖jacobiTheta (I * ((t / (2 * r ^ 2) : ℝ) : ℂ))‖ * t :=
      by nlinarith
    have e2 : q * ‖jacobiTheta (I * ((2 * r ^ 2 * t : ℝ) : ℂ))‖ ≤ q * 2 := mul_le_mul_of_nonneg_left hU hq0
    linarith
  have h2 : t * t ≤ (2 * q) * (2 * q) := mul_le_mul h1 h1 htpos.le (by positivity)
  have h3 : (2 * q) * (2 * q) = 4 * (2 * r ^ 2 * t) := by linear_combination 4 * hq2
  have h4 : 8 * r ^ 2 * t < t * t := mul_lt_mul_of_pos_right ht htpos
  linarith

/-- **Without the winding sum the partition function is not invariant under `τ ↦ -1/τ`, for every radius `r > 0`**
(the statement of the title of LL-0656): there is `τ` in the upper half plane with `Z_mom(r, -1/τ) ≠ Z_mom(r, τ)`.
Explicitly `τ = i (8 r² + 1/r²)`. -/
theorem bosonMomentumZ_not_S_of_pos (r : ℝ) (hr : 0 < r) :
    ∃ τ : ℂ, 0 < τ.im ∧ bosonMomentumZ r (-1 / τ) ≠ bosonMomentumZ r τ := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos : 0 < 1 / r ^ 2 := by positivity
  have hinv : 2 * r ^ 2 * (1 / r ^ 2) = 2 := by field_simp
  have hT : 0 < 8 * r ^ 2 + 1 / r ^ 2 := by positivity
  refine ⟨I * ((8 * r ^ 2 + 1 / r ^ 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [I_mul_ofReal_im]; exact hT
  refine bosonMomentumZ_not_S_I_mul hr (by linarith) ?_
  have : 2 * r ^ 2 * (8 * r ^ 2 + 1 / r ^ 2) = 16 * r ^ 4 + 2 := by
    rw [mul_add, hinv]; ring
  rw [this]
  nlinarith [pow_pos hr 4]

end Lightlike.HarmonicAnalysis
