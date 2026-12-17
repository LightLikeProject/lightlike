import Lightlike.TuraevViro.CraneYetterCKY
import Lightlike.TuraevViro.Hexagon

/-!
# The twisted dimension sum `Σ Δ_n² θ_n` as a quadratic Gauss sum

With `A = qHalf r = e^{iπ/(2r)}`, the twist of the colour `n` is `θ_n = (-1)^n A^{n(n+2)}` (Kauffman–Lins). The sum
`Σ_{n ≤ r-2} Δ_n² θ_n` is the value of the `+1`-framed unknot coloured by the Kirby colour (the kink of colour `1`
is `-A³ = θ₁`; the `-1` framing gives `θ_n⁻¹`); Crane–Kauffman–Yetter's
`κ` is its phase. This file reduces it, at every level `r ≥ 2`, to the quadratic Gauss sum
`H(r) = Σ_{m < 2r} A^{m²} = Σ_{m < 2r} e^{iπm²/(2r)}` (`sum_tlDelta_sq_twist_eq_gauss`):

`Σ_{n ≤ r-2} Δ_n² θ_n = A^{-1-r²} H(r) / (A⁴ - 1)`.

Write `[m] = (A^{2m} - A^{-2m}) / (A² - A^{-2})` (`qnum_eq_qHalf`) and `f(m) = (-1)^m A^{m²} (A^{2m} - A^{-2m})²`. Then `f`
is even and `2r`-periodic with `f(0) = f(r) = 0`, so the sum over `1 ≤ m ≤ r-1` is half the sum over a period
(`sum_range_two_mul_k0f`). Completing the square, `A^{m² ± 4m} = A^{-4} A^{(m ± 2)²}`, gives the period sum of `f` as
`2(A^{-4} - 1)` times `G = Σ_{m < 2r} (-1)^m A^{m²}` (`sum_range_k0f`), and `(-1)^m A^{m²} = A^{-r²} A^{(m+r)²}` gives
`G = A^{-r²} H(r)` (`sum_range_k0g`).
-/

open Finset

namespace Lightlike.TV

variable {r : ℕ}

/-- The Gauss term `(-1)^m A^{m²}` with `A = qHalf r`. -/
noncomputable def k0g (r : ℕ) (m : ℤ) : ℂ := (-1 : ℂ) ^ m * qHalf r ^ (m ^ 2)

/-- The summand `(-1)^m A^{m²} (A^{2m} - A^{-2m})²` of the twisted dimension sum, up to the constant `(A² - A^{-2})²`. -/
noncomputable def k0f (r : ℕ) (m : ℤ) : ℂ := k0g r m * (qHalf r ^ (2 * m) - qHalf r ^ (-2 * m)) ^ 2

/-- The Gauss sum `H(r) = Σ_{m < 2r} A^{m²}`, `A = e^{iπ/(2r)}`. -/
noncomputable def gaussH (r : ℕ) : ℂ := ∑ m ∈ range (2 * r), qHalf r ^ (m ^ 2)

lemma qHalf_pow_two_mul (hr : 1 ≤ r) : qHalf r ^ (2 * r) = -1 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  unfold qHalf
  rw [← Complex.exp_nat_mul, show ((2 * r : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * r)) = Real.pi * Complex.I by
    push_cast; field_simp, Complex.exp_pi_mul_I]

lemma qHalf_zpow_two_mul (hr : 1 ≤ r) : qHalf r ^ (2 * (r : ℤ)) = -1 := by
  rw [show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, qHalf_pow_two_mul hr]

lemma qHalf_zpow_four_mul (hr : 1 ≤ r) (k : ℤ) : qHalf r ^ (4 * (r : ℤ) * k) = 1 := by
  rw [show 4 * (r : ℤ) * k = 2 * r * (2 * k) by ring, zpow_mul, qHalf_zpow_two_mul hr, zpow_mul]
  norm_num

lemma neg_one_zpow_add_two_mul (m k : ℤ) : (-1 : ℂ) ^ (m + 2 * k) = (-1) ^ m := by
  rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num

lemma k0g_add_period (hr : 1 ≤ r) (m : ℤ) : k0g r (m + 2 * r) = k0g r m := by
  have hA := qHalf_ne_zero r
  unfold k0g
  rw [neg_one_zpow_add_two_mul, show (m + 2 * r) ^ 2 = m ^ 2 + 4 * r * (m + r) by ring, zpow_add₀ hA,
    qHalf_zpow_four_mul hr, mul_one]

lemma k0f_add_period (hr : 1 ≤ r) (m : ℤ) : k0f r (m + 2 * r) = k0f r m := by
  have hA := qHalf_ne_zero r
  unfold k0f
  rw [k0g_add_period hr, show 2 * (m + 2 * r) = 2 * m + 4 * r * 1 by ring,
    show -2 * (m + 2 * r) = -2 * m + 4 * r * (-1) by ring, zpow_add₀ hA, zpow_add₀ hA, qHalf_zpow_four_mul hr,
    qHalf_zpow_four_mul hr, mul_one, mul_one]

lemma k0f_neg (m : ℤ) : k0f r (-m) = k0f r m := by
  unfold k0f k0g
  have h1 : (-1 : ℂ) ^ (-m) = (-1) ^ m := by
    rw [zpow_neg]; rcases Int.even_or_odd m with h | h <;> simp [h.neg_one_zpow]
  rw [h1, neg_sq, show 2 * -m = -2 * m by ring, show -2 * -m = 2 * m by ring]
  ring

lemma k0f_zero : k0f r 0 = 0 := by simp [k0f]

lemma k0f_r (hr : 1 ≤ r) : k0f r r = 0 := by
  unfold k0f
  rw [qHalf_zpow_two_mul hr, show -2 * (r : ℤ) = -(2 * r) by ring, zpow_neg, qHalf_zpow_two_mul hr]
  norm_num

/-- A sum over one period of a `2r`-periodic function is invariant under the shift by `k`. -/
lemma sum_range_shift (h : ℤ → ℂ) (hp : ∀ m, h (m + 2 * r) = h m) (k : ℕ) :
    ∑ m ∈ range (2 * r), h ((m : ℤ) + k) = ∑ m ∈ range (2 * r), h m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have e1 := Finset.sum_range_succ (fun m : ℕ => h ((m : ℤ) + k)) (2 * r)
    have e2 := Finset.sum_range_succ' (fun m : ℕ => h ((m : ℤ) + k)) (2 * r)
    have hp' : h (((2 * r : ℕ) : ℤ) + k) = h ((0 : ℕ) + k) := by
      rw [show ((2 * r : ℕ) : ℤ) + k = (k : ℤ) + 2 * r by push_cast; ring, hp]; simp
    have e3 : ∑ m ∈ range (2 * r), h (((m + 1 : ℕ) : ℤ) + k) = ∑ m ∈ range (2 * r), h ((m : ℤ) + (k + 1 : ℕ)) :=
      sum_congr rfl fun m _ => by congr 1; push_cast; ring
    rw [← e3]
    linear_combination e1 - e2 + hp'

/-- **Half a period.** `Σ_{m < 2r} f(m) = 2 Σ_{1 ≤ m ≤ r-1} f(m)`. -/
lemma sum_range_two_mul_k0f (hr : 1 ≤ r) :
    ∑ m ∈ range (2 * r), k0f r m = 2 * ∑ n ∈ range (r - 1), k0f r ((n : ℤ) + 1) := by
  rw [two_mul r, Finset.sum_range_add]
  have hr1 : r = r - 1 + 1 := by omega
  have hR : range r = range (r - 1 + 1) := congrArg range hr1
  have h1 : ∑ m ∈ range r, k0f r m = ∑ n ∈ range (r - 1), k0f r ((n : ℤ) + 1) := by
    rw [hR, Finset.sum_range_succ']
    simp only [Nat.cast_zero, k0f_zero, add_zero]
    exact sum_congr rfl fun n _ => by push_cast; ring_nf
  have h2 : ∑ m ∈ range r, k0f r ((r + m : ℕ) : ℤ) = ∑ n ∈ range (r - 1), k0f r ((n : ℤ) + 1) := by
    have hs : ∀ m ∈ range r, k0f r ((r + m : ℕ) : ℤ) = k0f r (((r - 1 - m : ℕ) : ℤ) + 1) := by
      intro m hm
      have hm' : m < r := mem_range.mp hm
      have hc : ((r - 1 - m : ℕ) : ℤ) = r - 1 - m := by omega
      rw [show ((r + m : ℕ) : ℤ) = -(((r - 1 - m : ℕ) : ℤ) + 1) + 2 * r by rw [hc]; push_cast; ring,
        k0f_add_period hr, k0f_neg]
    rw [sum_congr rfl hs, Finset.sum_range_reflect (fun m => k0f r ((m : ℤ) + 1)) r]
    rw [hR, Finset.sum_range_succ]
    have : k0f r (((r - 1 : ℕ) : ℤ) + 1) = 0 := by
      rw [show ((r - 1 : ℕ) : ℤ) + 1 = r by push_cast [show 1 ≤ r from hr]; ring]; exact k0f_r hr
    rw [this, add_zero]
  push_cast at h2 ⊢
  rw [h1, h2]; ring

/-- **Completing the square.** `Σ_{m < 2r} f(m) = 2(A^{-4} - 1) Σ_{m < 2r} (-1)^m A^{m²}`. -/
lemma sum_range_k0f (hr : 1 ≤ r) :
    ∑ m ∈ range (2 * r), k0f r m = 2 * (qHalf r ^ (-4 : ℤ) - 1) * ∑ m ∈ range (2 * r), k0g r m := by
  have hA := qHalf_ne_zero r
  have hterm : ∀ m : ℤ, k0f r m = qHalf r ^ (-4 : ℤ) * (k0g r (m + 2) + k0g r (m + (2 * r - 2))) - 2 * k0g r m := by
    intro m
    have hp : k0g r (m + (2 * r - 2)) = k0g r (m - 2) := by
      rw [show m + (2 * r - 2) = (m - 2) + 2 * r by ring, k0g_add_period hr]
    rw [hp]
    have e1 : qHalf r ^ (2 * m) = (qHalf r ^ m) ^ 2 := by rw [mul_comm, zpow_mul]; norm_num
    have e2 : qHalf r ^ (-2 * m) = ((qHalf r ^ m) ^ 2)⁻¹ := by
      rw [show -2 * m = -(m * 2) by ring, zpow_neg, zpow_mul]; norm_num
    have e3 : qHalf r ^ ((m + 2) ^ 2) = qHalf r ^ (m ^ 2) * (qHalf r ^ m) ^ 4 * qHalf r ^ 4 := by
      rw [show (m + 2) ^ 2 = m ^ 2 + m * 4 + 4 by ring, zpow_add₀ hA, zpow_add₀ hA, zpow_mul]; norm_num
    have e4 : qHalf r ^ ((m - 2) ^ 2) = qHalf r ^ (m ^ 2) * ((qHalf r ^ m) ^ 4)⁻¹ * qHalf r ^ 4 := by
      rw [show (m - 2) ^ 2 = m ^ 2 + -(m * 4) + 4 by ring, zpow_add₀ hA, zpow_add₀ hA, zpow_neg, zpow_mul]; norm_num
    have e5 : (-1 : ℂ) ^ (m + 2) = (-1) ^ m := by rw [zpow_add₀ (by norm_num)]; norm_num
    have e6 : (-1 : ℂ) ^ (m - 2) = (-1) ^ m := by rw [zpow_sub₀ (by norm_num)]; norm_num
    have e7 : qHalf r ^ (-4 : ℤ) = (qHalf r ^ 4)⁻¹ := by rw [zpow_neg]; norm_num
    unfold k0f k0g
    rw [e1, e2, e3, e4, e5, e6, e7]
    have hm : qHalf r ^ m ≠ 0 := zpow_ne_zero _ hA
    have h4 : qHalf r ^ 4 ≠ 0 := pow_ne_zero _ hA
    field_simp
    ring
  rw [sum_congr rfl fun (m : ℕ) _ => hterm (m : ℤ), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have s2 := sum_range_shift (k0g r) (k0g_add_period hr) 2
  have s3 := sum_range_shift (k0g r) (k0g_add_period hr) (2 * r - 2)
  push_cast [show 2 ≤ 2 * r by omega] at s2 s3
  rw [s2, s3]
  ring

/-- **The Gauss term sum is `A^{-r²}` times the Gauss sum `H(r)`.** -/
lemma sum_range_k0g (hr : 1 ≤ r) : ∑ m ∈ range (2 * r), k0g r m = qHalf r ^ (-((r : ℤ) ^ 2)) * gaussH r := by
  have hA := qHalf_ne_zero r
  have hp : ∀ m : ℤ, qHalf r ^ ((m + 2 * r) ^ 2) = qHalf r ^ (m ^ 2) := by
    intro m
    rw [show (m + 2 * r) ^ 2 = m ^ 2 + 4 * r * (m + r) by ring, zpow_add₀ hA, qHalf_zpow_four_mul hr, mul_one]
  have hterm : ∀ m : ℤ, k0g r m = qHalf r ^ (-((r : ℤ) ^ 2)) * qHalf r ^ ((m + r) ^ 2) := by
    intro m
    unfold k0g
    rw [show (m + r) ^ 2 = m ^ 2 + 2 * r * m + r ^ 2 by ring, zpow_add₀ hA, zpow_add₀ hA, zpow_mul,
      qHalf_zpow_two_mul hr, zpow_neg]
    have : qHalf r ^ ((r : ℤ) ^ 2) ≠ 0 := zpow_ne_zero _ hA
    field_simp
  rw [sum_congr rfl fun (m : ℕ) _ => hterm (m : ℤ), ← Finset.mul_sum, sum_range_shift (fun m => qHalf r ^ (m ^ 2)) hp r]
  unfold gaussH
  congr 1

/-- `A^{2k} - A^{-2k} = 2i sin(kπ/r)` with `A = e^{iπ/(2r)}`. -/
lemma qHalf_zpow_sub (hr : 1 ≤ r) (k : ℤ) :
    qHalf r ^ (2 * k) - qHalf r ^ (-2 * k) = 2 * Complex.I * Complex.sin (k * Real.pi / r) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  unfold qHalf
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.sin]
  have e1 : ((2 * k : ℤ) : ℂ) * (Complex.I * Real.pi / (2 * r)) = (k * Real.pi / r) * Complex.I := by
    push_cast; field_simp
  have e2 : ((-2 * k : ℤ) : ℂ) * (Complex.I * Real.pi / (2 * r)) = -(k * Real.pi / r) * Complex.I := by
    push_cast; field_simp
  rw [e1, e2]
  linear_combination (Complex.exp ((k * Real.pi / r) * Complex.I) - Complex.exp (-(k * Real.pi / r) * Complex.I)) *
    Complex.I_sq

/-- `[m] (A² - A^{-2}) = A^{2m} - A^{-2m}` with `A = e^{iπ/(2r)}`. -/
lemma qnum_mul_qHalf (hr : 2 ≤ r) (m : ℕ) :
    (qnum r m : ℂ) * (qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ)) = qHalf r ^ (2 * (m : ℤ)) - qHalf r ^ (-2 * (m : ℤ)) := by
  have hs : Real.sin (Real.pi / r) ≠ 0 := (sin_pi_div_pos hr).ne'
  have hsC : Complex.sin (Real.pi / r) ≠ 0 := by exact_mod_cast hs
  have h1 := qHalf_zpow_sub (r := r) (by omega) 1
  simp only [mul_one, Int.cast_one, one_mul] at h1
  rw [h1, qHalf_zpow_sub (by omega)]
  unfold qnum
  push_cast
  field_simp

lemma qHalf_sub_ne_zero (hr : 2 ≤ r) : qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ) ≠ 0 := by
  have hs : Real.sin (Real.pi / r) ≠ 0 := (sin_pi_div_pos hr).ne'
  have hsC : Complex.sin (Real.pi / r) ≠ 0 := by exact_mod_cast hs
  have h1 := qHalf_zpow_sub (r := r) (by omega) 1
  simp only [mul_one, Int.cast_one, one_mul] at h1
  rw [h1]
  simpa using hsC

/-- **The twisted dimension sum is a quadratic Gauss sum.** For every `r ≥ 2`, with `A = e^{iπ/(2r)}`,
`Σ_{n ≤ r-2} Δ_n² · (-1)^n A^{n(n+2)} = A^{-1-r²} H(r) / (A⁴ - 1)`, `H(r) = Σ_{m < 2r} A^{m²}`. -/
theorem sum_tlDelta_sq_twist_eq_gauss (hr : 2 ≤ r) :
    ∑ n ∈ range (r - 1), (tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2))) =
      qHalf r ^ (-1 - (r : ℤ) ^ 2) * gaussH r / (qHalf r ^ 4 - 1) := by
  have hA := qHalf_ne_zero r
  have hD := qHalf_sub_ne_zero hr
  have hterm : ∀ n : ℕ, k0f r ((n : ℤ) + 1) = -qHalf r * (qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ)) ^ 2 *
      ((tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2)))) := by
    intro n
    have hq := qnum_mul_qHalf hr (n + 1)
    push_cast at hq
    unfold k0f k0g
    rw [← hq, show ((n : ℤ) + 1) ^ 2 = ((n * (n + 2) : ℕ) : ℤ) + 1 by push_cast; ring, zpow_add₀ hA,
      zpow_natCast, zpow_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one]
    unfold tlDelta
    push_cast
    have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination ((-1 : ℂ) ^ n * qHalf r ^ (n * (n + 2)) * qHalf r * (qnum r (n + 1) : ℂ) ^ 2 *
      (qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ)) ^ 2) * hs
  have hhalf : ∑ n ∈ range (r - 1), k0f r ((n : ℤ) + 1) =
      (qHalf r ^ (-4 : ℤ) - 1) * (qHalf r ^ (-((r : ℤ) ^ 2)) * gaussH r) := by
    have h := sum_range_two_mul_k0f (r := r) (by omega)
    rw [sum_range_k0f (by omega), sum_range_k0g (by omega)] at h
    linear_combination -h / 2
  have hsum : -qHalf r * (qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ)) ^ 2 *
      ∑ n ∈ range (r - 1), (tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2))) =
      (qHalf r ^ (-4 : ℤ) - 1) * (qHalf r ^ (-((r : ℤ) ^ 2)) * gaussH r) := by
    rw [Finset.mul_sum, ← sum_congr rfl fun (n : ℕ) _ => hterm n, hhalf]
  have h4' : qHalf r ^ 4 ≠ 0 := pow_ne_zero _ hA
  have hD2 : (qHalf r ^ (2 : ℤ) - qHalf r ^ (-2 : ℤ)) ^ 2 = (qHalf r ^ 4)⁻¹ * (qHalf r ^ 4 - 1) ^ 2 := by
    rw [zpow_neg]; norm_num; field_simp
  have hm : qHalf r ^ (-4 : ℤ) - 1 = -((qHalf r ^ 4)⁻¹ * (qHalf r ^ 4 - 1)) := by
    rw [zpow_neg]; norm_num; field_simp; try ring
  have h4 : qHalf r ^ 4 - 1 ≠ 0 := by
    intro h0; apply hD
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (by rw [hD2, h0]; ring)
  rw [hD2, hm, zpow_neg] at hsum
  have hc : (qHalf r ^ 4)⁻¹ * (qHalf r ^ 4 - 1) ≠ 0 := mul_ne_zero (inv_ne_zero h4') h4
  have key : qHalf r * (qHalf r ^ 4 - 1) *
      ∑ n ∈ range (r - 1), (tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2))) =
      (qHalf r ^ ((r : ℤ) ^ 2))⁻¹ * gaussH r := by
    apply mul_left_cancel₀ hc
    linear_combination -hsum
  rw [show (-1 : ℤ) - (r : ℤ) ^ 2 = -1 + -((r : ℤ) ^ 2) by ring, zpow_add₀ hA, zpow_neg, zpow_neg, zpow_one,
    eq_div_iff h4, mul_assoc (qHalf r)⁻¹, ← key]
  field_simp

/-- **Gauss's sum gives Crane–Kauffman–Yetter's `κ`.** If `H(r) = (1 + i)√r`, then
`Σ_{n ≤ r-2} Δ_n² · (-1)^n A^{n(n+2)} = √N · κ` with `N = cyN r` and `κ = ckyKappa r`. -/
theorem sum_tlDelta_sq_twist_of_gaussH (hr : 2 ≤ r) (hH : gaussH r = (1 + Complex.I) * (Real.sqrt r : ℂ)) :
    ∑ n ∈ range (r - 1), (tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2))) =
      (Real.sqrt (cyN r) : ℂ) * ckyKappa r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs : 0 < Real.sin (Real.pi / r) := sin_pi_div_pos hr
  have hsC : Complex.sin (Real.pi / r) ≠ 0 := by
    rw [show ((Real.pi : ℂ) / r) = ((Real.pi / r : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    exact_mod_cast hs.ne'
  rw [sum_tlDelta_sq_twist_eq_gauss hr, hH]
  have hA1 : qHalf r ^ (-1 - (r : ℤ) ^ 2) = Complex.exp ((-1 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I) := by
    unfold qHalf; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have h2 : qHalf r ^ (2 : ℤ) = Complex.exp (Real.pi / r * Complex.I) := by
    unfold qHalf; rw [← Complex.exp_int_mul]; congr 1; push_cast; field_simp
  have hA4 : qHalf r ^ 4 - 1 = Complex.exp (Real.pi / r * Complex.I) * (2 * Complex.I * Complex.sin (Real.pi / r)) := by
    have h1 := qHalf_zpow_sub (r := r) (by omega) 1
    simp only [mul_one, Int.cast_one, one_mul] at h1
    rw [← h1, ← h2, zpow_neg]
    have hA0 := qHalf_ne_zero r
    norm_num
    field_simp
  have h22 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1I : (1 + Complex.I) = (Real.sqrt 2 : ℂ) * Complex.exp (Real.pi / 4 * Complex.I) := by
    have hc : Complex.cos (Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Real.cos_pi_div_four]; push_cast; ring
    have hsn : Complex.sin (Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
        Real.sin_pi_div_four]; push_cast; ring
    rw [Complex.exp_mul_I, hc, hsn]
    linear_combination (-(1 + Complex.I) / 2) * h22
  have hN : (Real.sqrt (cyN r) : ℂ) = Real.sqrt r / (Real.sqrt 2 * Complex.sin (Real.pi / r)) := by
    unfold cyN
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
    push_cast; ring
  have hk : ckyKappa r =
      Complex.exp ((-3 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I - Real.pi / 4 * Complex.I) := by
    unfold ckyKappa; congr 1; ring
  have hI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  have hE : Complex.exp ((-1 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I) * Complex.exp (Real.pi / 4 * Complex.I) =
      Complex.exp (Real.pi / r * Complex.I) * Complex.exp (Real.pi / 2 * Complex.I) *
        Complex.exp ((-3 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I - Real.pi / 4 * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [hI] at hE
  rw [hA1, hA4, h1I, hN, hk]
  have hc0 : Complex.exp (Real.pi / r * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  generalize Complex.exp ((-1 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I) = a at hE ⊢
  generalize Complex.exp (Real.pi / 4 * Complex.I) = b at hE ⊢
  generalize Complex.exp (Real.pi / r * Complex.I) = c at hE hc0 ⊢
  generalize Complex.exp ((-3 - (r : ℂ) ^ 2) * Real.pi / (2 * r) * Complex.I - Real.pi / 4 * Complex.I) = d at hE ⊢
  generalize Complex.sin (Real.pi / r) = s' at hsC ⊢
  generalize (Real.sqrt 2 : ℂ) = t at h22 h2ne ⊢
  generalize (Real.sqrt r : ℂ) = q
  rw [div_eq_iff (mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsC)),
    div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h2ne hsC)]
  linear_combination (t * t * s' * q) * hE + (s' * q * c * Complex.I * d) * h22

end Lightlike.TV
