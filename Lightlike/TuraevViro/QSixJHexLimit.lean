import Mathlib
import Lightlike.TuraevViro.QSixJGenericHex
import Lightlike.TuraevViro.QSixJLimit

/-!
# The Kauffman–Lins coefficients near the root of unity

First layer of the limit `θ → π/r` of the generic-angle hexagon `hexagon_klCoef`. At `q = e^{iπ/r}` the quantum
factorials from `[r]!` on vanish (`qfac_qE_root`), so a theta net above the level vanishes (`thetaKL_root_eq_zero`) and,
with Lean's `x / 0 = 0`, so does every Kauffman–Lins coefficient with a triad above the level (`klCoef_root_eq_zero`).
Within the level the quantum factorials below `[r]!` do not vanish (`qfac_qE_root_ne`, `thetaKL_root_ne`) and the theta
net, the tetrahedral net and the Kauffman–Lins coefficient are continuous at `π/r` (`continuousAt_thetaKL_qE`,
`continuousAt_tetKL_qE`, `continuousAt_klCoef_qE`).
-/

open Complex Finset

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- At the root of unity the quantum factorials from `[r]!` on vanish. -/
theorem qfac_qE_root {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) : qfac (qE (Real.pi / r)) n = 0 := by
  rw [qfac_qE]
  have h0 : qnG (Real.pi / r) r = 0 := by
    unfold qnG
    rw [show (r : ℝ) * (Real.pi / r) = Real.pi by field_simp, Real.sin_pi, zero_div]
  have : qfG (Real.pi / r) n = 0 := by
    unfold qfG
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (show r - 1 < n by omega)) (by rwa [show r - 1 + 1 = r by omega])
  rw [this, ofReal_zero]

/-- A theta net above the level vanishes at the root of unity. -/
theorem thetaKL_root_eq_zero {r a b c : ℕ} (hr : 2 ≤ r) (h : r ≤ (a + b + c) / 2 + 1) :
    thetaKL (qE (Real.pi / r)) a b c = 0 := by
  unfold thetaKL
  rw [qfac_qE_root hr h]
  simp

/-- **A Kauffman–Lins coefficient with a triad above the level vanishes at the root of unity** (Lean's `x / 0 = 0`):
if the first triad `(a, b, i)` or the second `(i, c, D)` has `(·)/2 + 1 ≥ r`. -/
theorem klCoef_root_eq_zero {r a b c e d f d' : ℕ} (hr : 2 ≤ r)
    (h : r ≤ (a + b + (a + b - 2 * e)) / 2 + 1 ∨
      r ≤ ((a + b - 2 * e) + c + (a + b - 2 * e + c - 2 * d)) / 2 + 1) :
    klCoef (qE (Real.pi / r)) a b c e d f d' = 0 := by
  unfold klCoef
  split_ifs
  · rcases h with h | h
    · rw [thetaKL_root_eq_zero hr h, zero_mul, div_zero]
    · rw [thetaKL_root_eq_zero hr h, mul_zero, div_zero]
  · rfl

theorem continuousAt_qfac_qE {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qfac (qE θ) n) (Real.pi / r) := by
  simp only [qfac_qE]
  exact continuous_ofReal.continuousAt.comp (continuousAt_qfG hr n)

theorem qfac_qE_root_ne {r n : ℕ} (hr : 2 ≤ r) (hn : n < r) : qfac (qE (Real.pi / r)) n ≠ 0 := by
  rw [qfac_qE, qfG_root]
  exact ofReal_ne_zero.mpr (qfact_pos hr hn).ne'

theorem continuousAt_qb_qE {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qb (qE θ) n) (Real.pi / r) := by
  simp only [qb_qE]
  exact continuous_ofReal.continuousAt.comp (continuousAt_qnG hr n)

/-- A theta net within the level is continuous at the root of unity. -/
theorem continuousAt_thetaKL_qE {r a b c : ℕ} (hr : 2 ≤ r) (ha : a < r) (hb : b < r) (hc : c < r) :
    ContinuousAt (fun θ : ℝ => thetaKL (qE θ) a b c) (Real.pi / r) := by
  unfold thetaKL
  refine ContinuousAt.div (by
    refine ((((continuousAt_const.mul (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _)).mul
      (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _))) (((continuousAt_qfac_qE hr _).mul
      (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _)) ?_
  exact mul_ne_zero (mul_ne_zero (qfac_qE_root_ne hr ha) (qfac_qE_root_ne hr hb)) (qfac_qE_root_ne hr hc)

set_option maxHeartbeats 2000000 in
/-- **The tetrahedral net is continuous at the root of unity** when its four triads are within the level. -/
theorem continuousAt_tetKL_qE {r a b c D i j : ℕ} (hr : 2 ≤ r) (h1 : qAdm r a b i) (h2 : qAdm r i c D)
    (h3 : qAdm r b c j) (h4 : qAdm r a j D) :
    ContinuousAt (fun θ : ℝ => tetKL (qE θ) a b c D i j) (Real.pi / r) := by
  unfold qAdm Lightlike.Pentagon.Tri at h1 h2 h3 h4
  obtain ⟨s₁, hs₁⟩ : ∃ s, a + b + i = 2 * s := ⟨(a + b + i) / 2, by omega⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, i + c + D = 2 * s := ⟨(i + c + D) / 2, by omega⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s, b + c + j = 2 * s := ⟨(b + c + j) / 2, by omega⟩
  obtain ⟨s₄, hs₄⟩ : ∃ s, a + j + D = 2 * s := ⟨(a + j + D) / 2, by omega⟩
  have f1 : (a + b + i) / 2 = s₁ := by omega
  have f2 : (i + c + D) / 2 = s₂ := by omega
  have f3 : (b + c + j) / 2 = s₃ := by omega
  have f4 : (a + j + D) / 2 = s₄ := by omega
  have b1 : (b + D + i + j) / 2 = s₂ + s₃ - c := by omega
  have b2 : (a + c + i + j) / 2 = s₁ + s₃ - b := by omega
  have b3 : (a + b + c + D) / 2 = s₁ + s₂ - i := by omega
  have L : a ≤ s₁ ∧ b ≤ s₁ ∧ i ≤ s₁ ∧ i ≤ s₂ ∧ c ≤ s₂ ∧ D ≤ s₂ ∧ b ≤ s₃ ∧ c ≤ s₃ ∧ j ≤ s₃ ∧ a ≤ s₄ ∧ j ≤ s₄ ∧
      D ≤ s₄ ∧ s₁ + 2 ≤ r ∧ s₂ + 2 ≤ r ∧ s₃ + 2 ≤ r ∧ s₄ + 2 ≤ r := by omega
  clear h1 h2 h3 h4
  simp only [tetKL, f1, f2, f3, f4, b1, b2, b3]
  simp only [tetPre, tetTerm]
  clear f1 f2 f3 f4 b1 b2 b3
  have ne : ∀ n, n < r → qfac (qE (Real.pi / r)) n ≠ 0 := fun n hn => qfac_qE_root_ne hr hn
  refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) (tendsto_finset_sum _ fun z hz => ?_)
  · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
  · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_))
      (ne _ ?_)) (ne _ ?_)) (ne _ ?_) <;> omega
  · simp only [mem_Icc, max_le_iff, le_min_iff] at hz
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.mul (continuousAt_qfac_qE hr _)
    · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_)) (ne _ ?_))
        (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_)) <;> omega

/-- A theta net within the level does not vanish at the root of unity. -/
theorem thetaKL_root_ne {r a b c : ℕ} (hr : 2 ≤ r) (h : qAdm r a b c) : thetaKL (qE (Real.pi / r)) a b c ≠ 0 := by
  unfold qAdm Lightlike.Pentagon.Tri at h
  unfold thetaKL
  have ne : ∀ n, n < r → qfac (qE (Real.pi / r)) n ≠ 0 := fun n hn => qfac_qE_root_ne hr hn
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (ne _ (by omega))) (ne _ (by omega))) (ne _ (by omega))) (ne _ (by omega)))
    (mul_ne_zero (mul_ne_zero (ne _ (by omega)) (ne _ (by omega))) (ne _ (by omega)))

/-- **The Kauffman–Lins coefficient is continuous at the root of unity** when its four triads are within the level. -/
theorem continuousAt_klCoef_qE {r a b c e d f d' : ℕ} (hr : 2 ≤ r)
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    ContinuousAt (fun θ : ℝ => klCoef (qE θ) a b c e d f d') (Real.pi / r) := by
  unfold klCoef
  by_cases hA : KLAdm a b c e d f d'
  · simp only [if_pos hA]
    have hq1 := h1; have hq2 := h2
    unfold qAdm Lightlike.Pentagon.Tri at hq1 hq2
    refine ContinuousAt.div ((continuousAt_tetKL_qE hr h1 h2 h3 h4).mul ?_)
      ((continuousAt_thetaKL_qE hr (by omega) (by omega) (by omega)).mul
        (continuousAt_thetaKL_qE hr (by omega) (by omega) (by omega)))
      (mul_ne_zero (thetaKL_root_ne hr h1) (thetaKL_root_ne hr h2))
    unfold deltaKL
    exact continuousAt_const.mul (continuousAt_qb_qE hr _)
  · simp only [if_neg hA]
    exact continuousAt_const

end Lightlike.TV
