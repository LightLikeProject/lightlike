import Lightlike.Asymptotics.RacahSaddles.Cancellation
import Lightlike.Asymptotics.SaddleAssemblyTests

/-!
# The cancellation in Racah's sum grows without bound

For the regular tetrahedron with spins `n`, the absolute values of the terms of Racah's alternating sum add up to
more than any fixed multiple of the absolute value of the sum, for all large `n`
(`racah_cancellation_regular_unbounded`). A real-variable estimate that controls the terms in absolute value (a
Riemann sum, Euler–Maclaurin) therefore cannot give the sum, at any precision, for large spins; the instances at
spins `10`, `20`, `40` are `racah_cancellation_regular_ten`, `_twenty`, `_forty`.

The statement is multiplied out (`C · |sum| ≤ Σ |terms|`) rather than a ratio, so that it holds without a junk value
where the sum vanishes.

Proof. The upper bound comes from the proved asymptotics (`racahSumAsymptotics_regular`): at the regular tetrahedron
the exponential rate is `6ℓ log 3`, `ℓ = n + ½`, so `|racahSum| ≤ 54 · 729ⁿ` for large `n` (`abs_racahSum_regular_le`).
The lower bound is one term, `t = 3n + ⌊2n/3⌋` (`regTerm`): from `n` to `n + 3` it grows by at least `2 · 729³` for
`n ≥ 1000` (`regGrowth_step`, the limit factor being `11¹¹/2⁸ ≈ 2.88 · 729³`), so it outgrows every multiple of `729ⁿ`
(`eventually_le_regTerm`).
-/

open Finset Filter PhyslibAlpha.Sl2

namespace Lightlike.Asymptotics

/-! ## The size of the sum, from its asymptotics -/

/-- The exponential rate of the regular tetrahedron with edge `ℓ > 0`: `6 ℓ log 3`. -/
lemma prefactorRate_const {ℓ : ℝ} (hℓ : 0 < ℓ) : prefactorRate (fun _ => ℓ) = 6 * ℓ * Real.log 3 := by
  have hf : ∀ i, faceSum (fun _ => ℓ) i = 3 * ℓ := by
    intro i; fin_cases i <;> simp [faceSum] <;> ring
  have hq : ∀ k, quadSum (fun _ => ℓ) k = 4 * ℓ := by
    intro k; fin_cases k <;> simp [quadSum] <;> ring
  unfold prefactorRate
  simp only [hf, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 4 * ℓ - 3 * ℓ = ℓ by ring, Real.log_mul (by norm_num) hℓ.ne']
  push_cast
  ring

/-- The lengths of the regular tetrahedron with spins `λ` are `λ + ½`. -/
lemma lengths_one (lam : ℕ) : PR.lengths (fun _ => 1) lam = fun _ => (lam : ℝ) + 1 / 2 := by
  funext e
  simp [PR.lengths]

/-- **The sum of the regular tetrahedron is at most `54 · 729ⁿ` for large `n`**, from the proved asymptotics
`racahSumAsymptotics_regular`: the sum times `V^{1/4} e^{−6ℓ log 3}`, `ℓ = n + ½`, tends to a bounded oscillation. -/
theorem abs_racahSum_regular_le : ∀ᶠ n : ℕ in atTop, |racahSum (fun _ => n)| ≤ 54 * 729 ^ n := by
  have h := racahSumAsymptotics_regular
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h 1 one_pos
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hd := hN n hnN
  rw [Real.dist_eq, sub_zero, lengths_one] at hd
  set ℓ : ℝ := (n : ℝ) + 1 / 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hD : prefactorRate (fun _ => ℓ) = 6 * ℓ * Real.log 3 := prefactorRate_const hℓ0
  have hV : vol2l (fun _ => ℓ) = ℓ ^ 6 / 72 := by unfold vol2l; exact PR.vol2_regular ℓ
  rw [hD, hV] at hd
  set c := Real.cos (6 * (Real.pi - Real.arccos (1 / 3)) * n + 3 * (Real.pi - Real.arccos (1 / 3)) + Real.pi / 4) /
    (√(12 * Real.pi) * (2 * Real.pi) ^ 2) with hc
  have hK : 1 ≤ √(12 * Real.pi) * (2 * Real.pi) ^ 2 := by
    have h1 : 1 ≤ √(12 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have h2 : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hcb : |c| ≤ 1 := by
    have hK0 : (0 : ℝ) < √(12 * Real.pi) * (2 * Real.pi) ^ 2 := by linarith
    rw [hc, abs_div, abs_of_pos hK0]
    exact div_le_one_of_le₀ (le_trans (Real.abs_cos_le_one _) hK) hK0.le
  set a := √(√(ℓ ^ 6 / 72)) with ha
  have ha1 : 1 ≤ a := by
    have : 1 ≤ ℓ ^ 6 / 72 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (5 / 2 : ℝ) ≤ ℓ := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num) this 6]
    exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 this)
  have hE : Real.exp (6 * ℓ * Real.log 3) = 27 * 729 ^ n := by
    have : 6 * ℓ * Real.log 3 = ((6 * n + 3 : ℕ) : ℝ) * Real.log 3 := by rw [hℓ]; push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_add, pow_mul]
    norm_num
    ring
  have hpos : 0 < Real.exp (-(6 * ℓ * Real.log 3)) := Real.exp_pos _
  have hprod : |a * Real.exp (-(6 * ℓ * Real.log 3)) * racahSum (fun _ => n)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (a * Real.exp (-(6 * ℓ * Real.log 3)) * racahSum (fun _ => n)) c
    linarith
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < a), abs_of_pos hpos] at hprod
  have hinv : Real.exp (-(6 * ℓ * Real.log 3)) = (27 * 729 ^ n)⁻¹ := by rw [Real.exp_neg, hE]
  rw [hinv] at hprod
  have h729 : (0 : ℝ) < 27 * 729 ^ n := by positivity
  have hS : |racahSum (fun _ => n)| ≤ a * |racahSum (fun _ => n)| := le_mul_of_one_le_left (abs_nonneg _) ha1
  have : a * |racahSum (fun _ => n)| ≤ 2 * (27 * 729 ^ n) := by
    rw [mul_comm a, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ h729] at hprod
    · nlinarith
  linarith

/-! ## One term of the sum -/

/-- The absolute value of the term `t = 3n + k` of Racah's sum of the regular tetrahedron with spins `n`:
`(3n + k + 1)! / (k!⁴ (n − k)!³)`. -/
noncomputable def regTerm (n k : ℕ) : ℝ :=
  ((3 * n + k + 1).factorial : ℝ) / ((k.factorial : ℝ) ^ 4 * ((n - k).factorial : ℝ) ^ 3)

lemma regTerm_pos (n k : ℕ) : 0 < regTerm n k := by
  unfold regTerm; positivity

/-- The term `3n + k` of Racah's sum of the regular tetrahedron is `± regTerm n k`. -/
lemma abs_racahSummand_regular (n k : ℕ) (hk : k ≤ n) :
    |racahSummand (fun _ => n) (3 * n + k)| = regTerm n k := by
  unfold racahSummand
  simp only [faceN_regular_const, quadN_regular_const, Fin.prod_univ_four, Fin.prod_univ_three]
  have h1 : ((3 * n + k : ℕ) : ℤ) - ((3 * n : ℕ) : ℤ) = ((k : ℕ) : ℤ) := by push_cast; ring
  have h2 : ((4 * n : ℕ) : ℤ) - ((3 * n + k : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [h1, h2, invFact_natCast, invFact_natCast]
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  unfold regTerm
  field_simp

/-- **One step of the term**: from `(n, k)` to `(n + 3, k + 2)` the term grows at least by the factor
`(3n + k + 2)¹¹ / ((k + 2)⁸ (n − k + 1)³)`. -/
lemma regTerm_step (n k : ℕ) (hk : k ≤ n) :
    regTerm n k * (((3 * n + k + 2 : ℕ) : ℝ) ^ 11 / (((k + 2 : ℕ) : ℝ) ^ 8 * ((n - k + 1 : ℕ) : ℝ) ^ 3)) ≤
      regTerm (n + 3) (k + 2) := by
  unfold regTerm
  have hA : (3 * n + k + 1).factorial * (3 * n + k + 2) ^ 11 ≤ (3 * (n + 3) + (k + 2) + 1).factorial := by
    have := Nat.factorial_mul_pow_le_factorial (m := 3 * n + k + 1) (n := 11)
    rw [show 3 * n + k + 1 + 1 = 3 * n + k + 2 by ring, show 3 * n + k + 1 + 11 = 3 * (n + 3) + (k + 2) + 1 by ring]
      at this
    exact this
  have hK : (k + 2).factorial ≤ k.factorial * (k + 2) ^ 2 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos k]
  have hM : (n + 3 - (k + 2)).factorial = (n - k).factorial * (n - k + 1) := by
    rw [show n + 3 - (k + 2) = n - k + 1 by omega, Nat.factorial_succ]; ring
  have hA' : ((3 * n + k + 1).factorial : ℝ) * ((3 * n + k + 2 : ℕ) : ℝ) ^ 11 ≤
      ((3 * (n + 3) + (k + 2) + 1).factorial : ℝ) := by exact_mod_cast hA
  have hK' : ((k + 2).factorial : ℝ) ^ 4 ≤ ((k.factorial : ℝ)) ^ 4 * ((k + 2 : ℕ) : ℝ) ^ 8 := by
    have : ((k + 2).factorial : ℝ) ≤ (k.factorial : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hK
    calc ((k + 2).factorial : ℝ) ^ 4 ≤ ((k.factorial : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) this 4
      _ = _ := by ring
  have hM' : ((n + 3 - (k + 2)).factorial : ℝ) ^ 3 = ((n - k).factorial : ℝ) ^ 3 * ((n - k + 1 : ℕ) : ℝ) ^ 3 := by
    rw [hM]; push_cast; ring
  rw [div_mul_div_comm, hM']
  apply div_le_div₀ (by positivity) hA' (by positivity)
  calc ((k + 2).factorial : ℝ) ^ 4 * (((n - k).factorial : ℝ) ^ 3 * ((n - k + 1 : ℕ) : ℝ) ^ 3)
      ≤ ((k.factorial : ℝ) ^ 4 * ((k + 2 : ℕ) : ℝ) ^ 8) * (((n - k).factorial : ℝ) ^ 3 * ((n - k + 1 : ℕ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hK' (by positivity)
    _ = _ := by ring

/-- **The growth factor exceeds `2 · 729³`** for `n ≥ 1000` and `k = ⌊2n/3⌋` (its limit is
`11¹¹/2⁸ ≈ 2.88 · 729³`). -/
lemma growth_factor (n : ℕ) (hn : 1000 ≤ n) :
    2 * 729 ^ 3 ≤ ((3 * n + 2 * n / 3 + 2 : ℕ) : ℝ) ^ 11 /
      (((2 * n / 3 + 2 : ℕ) : ℝ) ^ 8 * ((n - 2 * n / 3 + 1 : ℕ) : ℝ) ^ 3) := by
  have hk1 : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le _ _
  have hk2 : 2 * n ≤ 3 * (2 * n / 3) + 2 := by omega
  have hkn : 2 * n / 3 ≤ n := by omega
  set k := 2 * n / 3 with hk
  have hx : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 3 * (k : ℝ) ≤ 2 * n := by exact_mod_cast hk1
  have hy2 : 2 * (n : ℝ) ≤ 3 * k + 2 := by exact_mod_cast hk2
  have hc1 : ((3 * n + k + 2 : ℕ) : ℝ) = 3 * n + k + 2 := by push_cast; ring
  have hc2 : ((k + 2 : ℕ) : ℝ) = k + 2 := by push_cast; ring
  have hc3 : ((n - k + 1 : ℕ) : ℝ) = n - k + 1 := by rw [Nat.cast_add, Nat.cast_sub hkn]; push_cast; ring
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hd : (0 : ℝ) < (n : ℝ) - k + 1 := by linarith
  rw [hc1, hc2, hc3, le_div_iff₀ (by positivity)]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h8 : ((k : ℝ) + 2) ^ 8 ≤ (2 / 3 * (1003 / 1000) * (n : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 8
  have h3 : ((n : ℝ) - k + 1) ^ 3 ≤ (1 / 3 * (201 / 200) * (n : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hd.le (by linarith) 3
  calc 2 * 729 ^ 3 * (((k : ℝ) + 2) ^ 8 * ((n : ℝ) - k + 1) ^ 3)
      ≤ 2 * 729 ^ 3 * ((2 / 3 * (1003 / 1000) * (n : ℝ)) ^ 8 * (1 / 3 * (201 / 200) * (n : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h8 h3 (by positivity) (by positivity)) (by norm_num)
    _ = (2 * 729 ^ 3 * (2 / 3 * (1003 / 1000)) ^ 8 * (1 / 3 * (201 / 200)) ^ 3) * (n : ℝ) ^ 11 := by ring
    _ ≤ (11 / 3) ^ 11 * (n : ℝ) ^ 11 := by gcongr; norm_num
    _ = (11 / 3 * (n : ℝ)) ^ 11 := by ring
    _ ≤ (3 * (n : ℝ) + k + 2) ^ 11 := pow_le_pow_left₀ (by positivity) (by linarith) 11

/-- The normalised term along `k = ⌊2n/3⌋`. -/
noncomputable def regGrowth (n : ℕ) : ℝ := regTerm n (2 * n / 3) / 729 ^ n

lemma regGrowth_pos (n : ℕ) : 0 < regGrowth n := by
  unfold regGrowth; exact div_pos (regTerm_pos _ _) (by positivity)

/-- **The normalised term at least doubles every three steps** from `n = 1000` on. -/
lemma regGrowth_step (n : ℕ) (hn : 1000 ≤ n) : 2 * regGrowth n ≤ regGrowth (n + 3) := by
  unfold regGrowth
  have hk : 2 * (n + 3) / 3 = 2 * n / 3 + 2 := by omega
  rw [hk]
  have hkn : 2 * n / 3 ≤ n := by omega
  have h := regTerm_step n (2 * n / 3) hkn
  have hg := growth_factor n hn
  have hT := regTerm_pos n (2 * n / 3)
  have h2 : regTerm n (2 * n / 3) * (2 * 729 ^ 3) ≤ regTerm (n + 3) (2 * n / 3 + 2) :=
    le_trans (mul_le_mul_of_nonneg_left hg hT.le) h
  rw [pow_add, le_div_iff₀ (by positivity)]
  have e : 2 * (regTerm n (2 * n / 3) / 729 ^ n) * (729 ^ n * 729 ^ 3) = regTerm n (2 * n / 3) * (2 * 729 ^ 3) := by
    field_simp
  rw [e]
  exact h2

lemma regGrowth_iter (n : ℕ) (hn : 1000 ≤ n) (q : ℕ) : 2 ^ q * regGrowth n ≤ regGrowth (n + 3 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := regGrowth_step (n + 3 * q) (by omega)
    rw [show n + 3 * (q + 1) = n + 3 * q + 3 by ring, pow_succ]
    nlinarith [regGrowth_pos n]

/-- **The term along `k = ⌊2n/3⌋` outgrows every multiple of `729ⁿ`.** -/
theorem eventually_le_regTerm (B : ℝ) : ∀ᶠ n : ℕ in atTop, B * 729 ^ n ≤ regTerm n (2 * n / 3) := by
  set m0 := min (regGrowth 1000) (min (regGrowth 1001) (regGrowth 1002)) with hm0
  have hm0p : 0 < m0 := lt_min (regGrowth_pos _) (lt_min (regGrowth_pos _) (regGrowth_pos _))
  obtain ⟨q0, hq0⟩ := pow_unbounded_of_one_lt (B / m0) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1000 + 3 * q0)] with n hn
  set r := (n - 1000) % 3
  set q := (n - 1000) / 3
  have hnq : n = (1000 + r) + 3 * q := by omega
  have hr : r < 3 := Nat.mod_lt _ (by norm_num)
  have hq : q0 ≤ q := by omega
  have hbase : m0 ≤ regGrowth (1000 + r) := by
    interval_cases r
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hit := regGrowth_iter (1000 + r) (by omega) q
  rw [← hnq] at hit
  have h2 : (2 : ℝ) ^ q0 ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hB : B ≤ 2 ^ q0 * m0 := by
    rw [div_lt_iff₀ hm0p] at hq0; linarith
  have hg : B ≤ regGrowth n := by
    calc B ≤ 2 ^ q0 * m0 := hB
      _ ≤ 2 ^ q * regGrowth (1000 + r) := mul_le_mul h2 hbase hm0p.le (by positivity)
      _ ≤ regGrowth n := hit
  unfold regGrowth at hg
  rwa [le_div_iff₀ (by positivity)] at hg

/-- **The real-variable estimate fails for all large spins**: for the regular tetrahedron with spins `n`, for every
constant `C`, the absolute values of the terms of Racah's sum add up to more than `C` times the absolute value of the
sum, for all large `n`. -/
theorem racah_cancellation_regular_unbounded (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      C * |racahSum (fun _ => n)| ≤ ∑ t ∈ range (quadN (fun _ => n) 0 + 1), |racahSummand (fun _ => n) t| := by
  filter_upwards [abs_racahSum_regular_le, eventually_le_regTerm (54 * C)] with n hU hL
  have hkn : 2 * n / 3 ≤ n := by omega
  have hmem : 3 * n + 2 * n / 3 ∈ range (quadN (fun _ => n) 0 + 1) := by
    rw [quadN_regular_const, mem_range]; omega
  have hterm : regTerm n (2 * n / 3) ≤
      ∑ t ∈ range (quadN (fun _ => n) 0 + 1), |racahSummand (fun _ => n) t| := by
    rw [← abs_racahSummand_regular n _ hkn]
    exact single_le_sum (f := fun t => |racahSummand (fun _ => n) t|) (fun _ _ => abs_nonneg _) hmem
  rcases le_or_gt C 0 with hC | hC
  · have : C * |racahSum (fun _ => n)| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (abs_nonneg _)
    linarith [regTerm_pos n (2 * n / 3)]
  · calc C * |racahSum (fun _ => n)| ≤ C * (54 * 729 ^ n) := mul_le_mul_of_nonneg_left hU hC.le
      _ = 54 * C * 729 ^ n := by ring
      _ ≤ regTerm n (2 * n / 3) := hL
      _ ≤ _ := hterm

end Lightlike.Asymptotics
