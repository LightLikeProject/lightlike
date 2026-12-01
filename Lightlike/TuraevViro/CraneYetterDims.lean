import Lightlike.TuraevViro.CraneYetter
import Lightlike.TuraevViro.SOrthogonal

/-!
# The total quantum dimension and the encircling lemma of the Crane–Yetter state sum

At `q = e^{iπ/r}`: `sum_tlDelta_hopf` (the encircling lemma: `Σ_{i ≤ r-2} Δ_i (-1)^{i+j} [(i+1)(j+1)] = N δ_{j0}` for
`j ≤ r - 2`, with the Hopf link `(-1)^{i+j} [(i+1)(j+1)]`, the killing property of the `ω`-loop used in the 1-5 move) and
`sum_tlDelta_sq` (`Σ_{i ≤ r-2} Δ_i² = N`, the normalisation `cyN` of `craneYetter`), from the orthogonality of the sines
`sum_sin_mul_sin_orth`.
-/

open Finset Real

namespace Lightlike.TV

private lemma sign_sq_mul_div (u v w t s : ℝ) (hu : u * u = 1) :
    u * (v / s) * (u * w * (t / s)) = w * (v * t) / s ^ 2 := by
  have : u * (v / s) * (u * w * (t / s)) = (u * u) * (w * (v * t) / s ^ 2) := by ring
  rw [this, hu, one_mul]

/-- **The encircling lemma**: an `ω`-loop (`Σ_i Δ_i ·`) around a strand of colour `j ≤ r - 2` gives `N δ_{j0}`, with the
Hopf link `(-1)^{i+j} [(i+1)(j+1)]`. -/
theorem sum_tlDelta_hopf {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r - 2) :
    ∑ i ∈ range (r - 1), tlDelta r i * ((-1) ^ (i + j) * qnum r ((i + 1) * (j + 1))) =
      if j = 0 then cyN r else 0 := by
  have hs : sin (π / r) ≠ 0 := (sin_pi_div_pos hr).ne'
  have horth := sum_sin_mul_sin_orth (r := r) (a := 1) (b := j + 1) (by omega) one_pos (by omega) (by omega)
    (by omega)
  have h1 : ∑ i ∈ range (r - 1), tlDelta r i * ((-1) ^ (i + j) * qnum r ((i + 1) * (j + 1))) =
      (-1) ^ j * (∑ x ∈ range r, sin ((x : ℝ) * (((1 : ℕ) : ℝ) * π / r)) * sin ((x : ℝ) * (((j + 1 : ℕ) : ℝ) * π / r))) /
        sin (π / r) ^ 2 := by
    rw [show r = (r - 1) + 1 by omega, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, sin_zero, add_zero]
    rw [show r - 1 + 1 - 1 = r - 1 by omega, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hi : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    unfold tlDelta qnum
    rw [pow_add]
    push_cast
    rw [sign_sq_mul_div _ _ _ _ _ hi]
    congr 3 <;> ring_nf
  rw [h1, horth]
  by_cases h0 : j = 0
  · rw [if_pos (by omega), if_pos h0, h0, cyN]; simp [div_div]
  · rw [if_neg (by omega), if_neg h0]; simp

/-- **The total quantum dimension**: `Σ_{i ≤ r-2} Δ_i² = N` at `q = e^{iπ/r}`. -/
theorem sum_tlDelta_sq {r : ℕ} (hr : 2 ≤ r) : ∑ i ∈ range (r - 1), tlDelta r i ^ 2 = cyN r := by
  rw [← if_pos rfl (c := (0 : ℕ) = 0) (t := cyN r) (e := 0), ← sum_tlDelta_hopf hr (Nat.zero_le _)]
  refine sum_congr rfl fun i _ => ?_
  unfold tlDelta
  simp only [add_zero]
  ring_nf

end Lightlike.TV
