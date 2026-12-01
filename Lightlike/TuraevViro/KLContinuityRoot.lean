import Mathlib
import Lightlike.TuraevViro.QSixJHexLimit
import Lightlike.TuraevViro.FusionRootGlue

/-!
# The Kauffman–Lins functions are continuous at both roots of unity

At `q = e^{iθ}` every Kauffman–Lins function is built from the quantum integers `[n]_θ = sin(nθ)/sin θ`, which are
even in `θ` (`qb_qE_neg`). So the continuity at `θ = π/r` (`QSixJHexLimit`) carries over to `θ = -π/r`, and both
roots `IsRootAngle r θ₀` are covered: the quantum factorials, the theta and tetrahedral nets within the level, the
loop values `Δ_n` for `n ≤ r - 2` and the recoupling coefficients `klCoef` with their four triads within the level
(`continuousAt_qfac_root`, …, `continuousAt_klCoef_root`).
-/

open Complex Finset Filter Topology Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-! ### Evenness in the angle -/

lemma qb_qE_neg (θ : ℝ) (n : ℕ) : qb (qE (-θ)) n = qb (qE θ) n := by
  rw [qb_qE, qb_qE, qnG, qnG, mul_neg, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

lemma qfac_qE_neg (θ : ℝ) : ∀ n, qfac (qE (-θ)) n = qfac (qE θ) n
  | 0 => rfl
  | n + 1 => by rw [qfac, qfac, qfac_qE_neg θ n, qb_qE_neg]

lemma thetaKL_qE_neg (θ : ℝ) (a b c : ℕ) : thetaKL (qE (-θ)) a b c = thetaKL (qE θ) a b c := by
  simp only [thetaKL, qfac_qE_neg]

lemma deltaKL_qE_neg (θ : ℝ) (n : ℕ) : deltaKL (qE (-θ)) n = deltaKL (qE θ) n := by
  simp only [deltaKL, qb_qE_neg]

lemma tetKL_qE_neg (θ : ℝ) (a b c D i j : ℕ) : tetKL (qE (-θ)) a b c D i j = tetKL (qE θ) a b c D i j := by
  simp only [tetKL, tetPre, tetTerm, qfac_qE_neg]

lemma klCoef_qE_neg (θ : ℝ) (a b c e d f d' : ℕ) :
    klCoef (qE (-θ)) a b c e d f d' = klCoef (qE θ) a b c e d f d' := by
  simp only [klCoef, tetKL_qE_neg, thetaKL_qE_neg, deltaKL_qE_neg]

/-- A function of the angle that is even is continuous at `-x` as soon as it is continuous at `x`. -/
lemma continuousAt_neg_of_even {F : ℝ → ℂ} {x : ℝ} (hF : ContinuousAt F x) (he : ∀ θ, F (-θ) = F θ) :
    ContinuousAt F (-x) := by
  have h : ContinuousAt (F ∘ fun θ => -θ) (-x) :=
    ContinuousAt.comp_of_eq hF continuous_neg.continuousAt (neg_neg x)
  have e : (F ∘ fun θ => -θ) = F := funext fun θ => he θ
  rwa [e] at h

/-! ### Continuity at both roots -/

section root

variable {r : ℕ} {θ₀ : ℝ}

theorem continuousAt_qfac_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qfac (qE θ) n) θ₀ := by
  rcases hθ₀ with rfl | rfl
  · exact continuousAt_qfac_qE hr n
  · exact continuousAt_neg_of_even (continuousAt_qfac_qE hr n) fun θ => qfac_qE_neg θ n

theorem qfac_root_ne (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {n : ℕ} (hn : n < r) : qfac (qE θ₀) n ≠ 0 := by
  rcases hθ₀ with rfl | rfl
  · exact qfac_qE_root_ne hr hn
  · rw [qfac_qE_neg]; exact qfac_qE_root_ne hr hn

theorem continuousAt_qb_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qb (qE θ) n) θ₀ := by
  rcases hθ₀ with rfl | rfl
  · exact continuousAt_qb_qE hr n
  · exact continuousAt_neg_of_even (continuousAt_qb_qE hr n) fun θ => qb_qE_neg θ n

theorem continuousAt_deltaKL_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => deltaKL (qE θ) n) θ₀ :=
  continuousAt_const.mul (continuousAt_qb_root hθ₀ hr _)

theorem deltaKL_root_ne (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {n : ℕ} (hn : n ≤ r - 2) :
    deltaKL (qE θ₀) n ≠ 0 := by
  have h := qfac_root_ne hθ₀ hr (n := n + 1) (by omega)
  rw [qfac] at h
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (right_ne_zero_of_mul h)

theorem continuousAt_thetaKL_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c : ℕ} (ha : a < r) (hb : b < r)
    (hc : c < r) : ContinuousAt (fun θ : ℝ => thetaKL (qE θ) a b c) θ₀ := by
  rcases hθ₀ with rfl | rfl
  · exact continuousAt_thetaKL_qE hr ha hb hc
  · exact continuousAt_neg_of_even (continuousAt_thetaKL_qE hr ha hb hc) fun θ => thetaKL_qE_neg θ a b c

theorem thetaKL_root_ne' (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c : ℕ} (h : qAdm r a b c) :
    thetaKL (qE θ₀) a b c ≠ 0 := by
  rcases hθ₀ with rfl | rfl
  · exact thetaKL_root_ne hr h
  · rw [thetaKL_qE_neg]; exact thetaKL_root_ne hr h

theorem continuousAt_tetKL_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c D i j : ℕ} (h1 : qAdm r a b i)
    (h2 : qAdm r i c D) (h3 : qAdm r b c j) (h4 : qAdm r a j D) :
    ContinuousAt (fun θ : ℝ => tetKL (qE θ) a b c D i j) θ₀ := by
  rcases hθ₀ with rfl | rfl
  · exact continuousAt_tetKL_qE hr h1 h2 h3 h4
  · exact continuousAt_neg_of_even (continuousAt_tetKL_qE hr h1 h2 h3 h4) fun θ => tetKL_qE_neg θ a b c D i j

/-- **The Kauffman–Lins coefficient is continuous at both roots of unity** when its four triads are within the
level. -/
theorem continuousAt_klCoef_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c e d f d' : ℕ}
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    ContinuousAt (fun θ : ℝ => klCoef (qE θ) a b c e d f d') θ₀ := by
  rcases hθ₀ with rfl | rfl
  · exact continuousAt_klCoef_qE hr h1 h2 h3 h4
  · exact continuousAt_neg_of_even (continuousAt_klCoef_qE hr h1 h2 h3 h4) fun θ => klCoef_qE_neg θ a b c e d f d'

end root

end Lightlike.TV
