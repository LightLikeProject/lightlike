import Mathlib

/-!
# Derivative bounds for products of functions of separate variables

Elementary bounds for the iterated derivatives of the terms `e^{-tλ} U(a) W(c)` of the eigenfunction expansion of the
heat kernel:
- `Lightlike.norm_iteratedFDeriv_comp_clm_le`: composing with a continuous linear map of norm `≤ 1` does not increase
  the norm of the iterated derivative.
- `Lightlike.norm_iteratedFDeriv_mul_le_of_bound`: if the derivatives of order `≤ m` of `f` and `g` are bounded by `A` and
  `B` at a point of an open set, those of `f g` are bounded by `2^m A B` (from the Leibniz bound
  `norm_iteratedFDerivWithin_mul_le`).
- `Lightlike.norm_iteratedFDeriv_exp_neg_mul`: `‖Dⁱ e^{-tλ}‖ = |λ|ⁱ e^{-tλ}`.
- `Lightlike.one_add_pow_le_exp`: `(1 + x)^m ≤ max(1, m/c)^m e^{cx}` for `x ≥ 0`, `c > 0`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition with a continuous linear map of norm `≤ 1` does not increase the iterated derivative. -/
theorem norm_iteratedFDeriv_comp_clm_le (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    {m : ℕ} (hf : ContDiffOn ℝ m f U) {x : G} (hx : L x ∈ U) {i : ℕ} (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen i hU' hx, L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn
    hU'.uniqueDiffOn hx (by exact_mod_cast hi), iteratedFDerivWithin_of_isOpen i hU hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _j : Fin i, ‖L‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * 1 :=
        mul_le_mul_of_nonneg_left (by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hL)
          (norm_nonneg _)
    _ = _ := mul_one _

/-- **The Leibniz bound with uniform factor bounds**: `‖D^m (f g)(x)‖ ≤ 2^m A B` when the derivatives of order `≤ m`
of `f` and `g` at `x` are bounded by `A` and `B`. -/
theorem norm_iteratedFDeriv_mul_le_of_bound {f g : G → ℝ} {s : Set G} (hs : IsOpen s) {m : ℕ}
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) {x : G} (hx : x ∈ s) {A B : ℝ}
    (hA : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hB : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ 2 ^ m * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [← iteratedFDerivWithin_of_isOpen m hs hx]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx le_rfl).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) g s x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (m - i) hs hx]
        gcongr
        · exact hA i hi'
        · exact hB (m - i) (Nat.sub_le m i)
    _ = 2 ^ m * (A * B) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := Nat.sum_range_choose m
        rw [show (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m by exact_mod_cast this]
        ring

/-- The iterated derivatives of `t ↦ e^{-tλ}`. -/
theorem norm_iteratedFDeriv_exp_neg_mul (lam t : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-t * lam)) t‖ = |lam| ^ i * Real.exp (-t * lam) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h : (fun t : ℝ => Real.exp (-t * lam)) = fun t => Real.exp (-lam * t) := funext fun t => by ring_nf
  rw [h, iteratedDeriv_exp_const_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  ring_nf

/-- **A polynomial is dominated by an exponential**: `(1 + x)^m ≤ max(1, m/c)^m e^{cx}` for `x ≥ 0`, `c > 0`. -/
theorem one_add_pow_le_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (m : ℕ) :
    (1 + x) ^ m ≤ max 1 (m / c) ^ m * Real.exp (c * x) := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set K := max 1 (m / c) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hle : 1 + x ≤ K * (1 + c * x / m) := by
    rcases le_total 1 (m / c) with h | h
    · rw [hK, max_eq_right h]
      have : m / c * (1 + c * x / m) = m / c + x := by field_simp
      rw [this]; linarith
    · rw [hK, max_eq_left h]
      have hcm : 1 ≤ c / m := by
        rw [le_div_iff₀ hm']; rw [div_le_iff₀ hc] at h; linarith
      have : x ≤ c * x / m := by
        rw [mul_div_right_comm]; nlinarith
      linarith
  have hexp : (1 + c * x / m) ^ m ≤ Real.exp (c * x) := by
    have h1 := Real.add_one_le_exp (c * x / m)
    have h2 : (1 + c * x / m) ^ m ≤ Real.exp (c * x / m) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    rw [← Real.exp_nat_mul, show (m : ℝ) * (c * x / m) = c * x by field_simp] at h2
    exact h2
  calc (1 + x) ^ m ≤ (K * (1 + c * x / m)) ^ m := pow_le_pow_left₀ (by positivity) hle m
    _ = K ^ m * (1 + c * x / m) ^ m := mul_pow _ _ _
    _ ≤ K ^ m * Real.exp (c * x) := mul_le_mul_of_nonneg_left hexp (by positivity)

end Lightlike
