import Lightlike.TuraevViro.CraneYetter

/-!
# The total quantum dimension and the encircling lemma of the Crane–Yetter state sum

At `q = e^{iπ/r}`: `sum_tlDelta_sq` (`Σ_{i ≤ r-2} Δ_i² = N`, the normalisation `cyN` of `craneYetter`) and
`sum_tlDelta_hopf` (the encircling lemma: `Σ_i Δ_i (-1)^{i+j} [(i+1)(j+1)] = N δ_{j0}` for `j ≤ r - 2`, the killing
property of the `ω`-loop used in the 1-5 move), from the orthogonality of the sines `sum_sin_mul_sin_succ`.
-/

open Finset Real

namespace Lightlike.TV

/-- Telescoping: `2 sin θ Σ_{n<m} cos(2nθ) = sin((2m-1)θ) + sin θ`. -/
lemma two_sin_mul_sum_cos (θ : ℝ) (m : ℕ) :
    2 * sin θ * ∑ n ∈ range m, cos (2 * n * θ) = sin ((2 * m - 1) * θ) + sin θ := by
  induction m with
  | zero => simp [neg_mul, sin_neg]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : sin ((2 * ((m + 1 : ℕ) : ℝ) - 1) * θ) = sin (2 * m * θ + θ) := by push_cast; ring_nf
    have h2 : sin ((2 * (m : ℝ) - 1) * θ) = sin (2 * m * θ - θ) := by ring_nf
    rw [h1, h2, sin_add, sin_sub]
    ring

/-- `Σ_{n=1}^{r-1} sin²(nπ/r) = r/2`. -/
lemma sum_sin_sq (r : ℕ) (hr : 2 ≤ r) : ∑ n ∈ range r, sin (n * π / r) ^ 2 = r / 2 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs : sin (π / r) ≠ 0 := by
    apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    nlinarith [pi_pos]
  have hc : ∑ n ∈ range r, cos (2 * n * (π / r)) = 0 := by
    have := two_sin_mul_sum_cos (π / r) r
    rw [show (2 * (r : ℝ) - 1) * (π / r) = 2 * π - π / r by field_simp, sin_two_pi_sub, neg_add_cancel] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hs)
    · exact h
  have : ∀ n ∈ range r, sin (n * π / r) ^ 2 = 1 / 2 - cos (2 * n * (π / r)) / 2 := by
    intro n _
    rw [sin_sq_eq_half_sub, show 2 * (n * π / r) = 2 * n * (π / r) by ring]
  rw [sum_congr rfl this, sum_sub_distrib, ← sum_div, ← sum_div, hc]
  simp

/-- **The total quantum dimension**: `Σ_{i ≤ r-2} Δ_i² = N` at `q = e^{iπ/r}`. -/
theorem sum_tlDelta_sq {r : ℕ} (hr : 2 ≤ r) : ∑ i ∈ range (r - 1), tlDelta r i ^ 2 = cyN r := by
  have hs : sin (π / r) ≠ 0 := by
    apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    nlinarith [pi_pos]
  have h1 : ∑ i ∈ range (r - 1), tlDelta r i ^ 2 = ∑ n ∈ range r, sin (n * π / r) ^ 2 / sin (π / r) ^ 2 := by
    rw [show r = (r - 1) + 1 by omega, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [show r - 1 + 1 - 1 = r - 1 by omega]
    refine sum_congr rfl fun i _ => ?_
    unfold tlDelta qnum
    rw [mul_pow, ← pow_mul, show i * 2 = 2 * i by ring, pow_mul, neg_one_sq, one_pow, one_mul, div_pow]
  rw [h1, ← sum_div, sum_sin_sq r hr, cyN]
  field_simp

lemma sin_pi_div_ne_zero {r : ℕ} (hr : 2 ≤ r) : sin (π / r) ≠ 0 := by
  apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
  rw [div_lt_iff₀ (by positivity)]
  have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  nlinarith [pi_pos]

/-- `Σ_{n<r} cos(nkπ/r) = (1 - (-1)^k)/2` for `0 < k < 2r`. -/
lemma sum_cos_nat_mul {r k : ℕ} (hr : 2 ≤ r) (hk0 : 0 < k) (hk : k < 2 * r) :
    ∑ n ∈ range r, cos (2 * n * (k * π / (2 * r))) = (1 - (-1) ^ k) / 2 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  set θ := k * π / (2 * r) with hθ
  have hs : sin θ ≠ 0 := by
    apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [hθ, div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < 2 * r := by exact_mod_cast hk
    nlinarith [pi_pos]
  have h := two_sin_mul_sum_cos θ r
  rw [show (2 * (r : ℝ) - 1) * θ = k * π - θ by rw [hθ]; field_simp, sin_sub, sin_nat_mul_pi,
    cos_nat_mul_pi] at h
  have : 2 * sin θ * (∑ n ∈ range r, cos (2 * n * θ)) = 2 * sin θ * ((1 - (-1) ^ k) / 2) := by
    rw [h]; ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) this

/-- **Orthogonality of the sines**: `Σ_{n<r} sin(nπ/r) sin(n(j+1)π/r) = (r/2) δ_{j0}` for `j ≤ r - 2`. -/
lemma sum_sin_mul_sin_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r - 2) :
    ∑ n ∈ range r, sin (n * π / r) * sin (n * ((j + 1 : ℕ) : ℝ) * π / r) = if j = 0 then (r : ℝ) / 2 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [if_pos rfl, zero_add, Nat.cast_one, mul_one, ← sq]
    exact sum_sin_sq r hr
  · rw [if_neg (by omega)]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have key : ∀ n ∈ range r, sin (n * π / r) * sin (n * ((j + 1 : ℕ) : ℝ) * π / r) =
        (cos (2 * n * (j * π / (2 * r))) - cos (2 * n * ((j + 2 : ℕ) * π / (2 * r)))) / 2 := by
      intro n _
      rw [show 2 * (n : ℝ) * (j * π / (2 * r)) = n * ((j + 1 : ℕ) : ℝ) * π / r - n * π / r by
          push_cast; field_simp; ring,
        show 2 * (n : ℝ) * ((j + 2 : ℕ) * π / (2 * r)) = n * ((j + 1 : ℕ) : ℝ) * π / r + n * π / r by
          push_cast; field_simp; ring, cos_sub, cos_add]
      ring
    rw [sum_congr rfl key, ← sum_div, sum_sub_distrib, sum_cos_nat_mul hr hj0 (by omega),
      sum_cos_nat_mul hr (by omega) (by omega), pow_add]
    ring

private lemma sign_sq_mul_div (u v w t s : ℝ) (hu : u * u = 1) : u * (v / s) * (u * w * (t / s)) = w * (v * t) / s ^ 2 := by
  have : u * (v / s) * (u * w * (t / s)) = (u * u) * (w * (v * t) / s ^ 2) := by ring
  rw [this, hu, one_mul]

/-- **The encircling lemma**: an `ω`-loop (`Σ_i Δ_i ·`) around a strand of colour `j ≤ r - 2` gives `N δ_{j0}`, with the
Hopf link `(-1)^{i+j} [(i+1)(j+1)]`. -/
theorem sum_tlDelta_hopf {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r - 2) :
    ∑ i ∈ range (r - 1), tlDelta r i * ((-1) ^ (i + j) * qnum r ((i + 1) * (j + 1))) =
      if j = 0 then cyN r else 0 := by
  have hs := sin_pi_div_ne_zero hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h1 : ∑ i ∈ range (r - 1), tlDelta r i * ((-1) ^ (i + j) * qnum r ((i + 1) * (j + 1))) =
      (-1) ^ j * (∑ n ∈ range r, sin (n * π / r) * sin (n * ((j + 1 : ℕ) : ℝ) * π / r)) / sin (π / r) ^ 2 := by
    rw [show r = (r - 1) + 1 by omega, sum_range_succ' (fun n => sin (n * π / ((r - 1 + 1 : ℕ) : ℝ)) * _)]
    simp only [Nat.cast_zero, zero_mul, zero_div, sin_zero, add_zero]
    rw [show r - 1 + 1 - 1 = r - 1 by omega, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hi : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    unfold tlDelta qnum
    rw [pow_add]
    push_cast
    exact sign_sq_mul_div _ _ _ _ _ hi
  rw [h1, sum_sin_mul_sin_succ hr hj]
  split_ifs with h0
  · rw [h0, cyN]; simp [div_div]
  · simp

end Lightlike.TV
