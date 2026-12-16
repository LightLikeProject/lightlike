module

public import Lightlike.Oscillatory.StationaryPhaseExpansion
public import Lightlike.Oscillatory.StationaryPhaseTests

/-!
# Trust checks for stationary phase to every order

* **The operators against the source** (`statL_zero`, `statL_one`, `statL_two`): `L_0 u = u(0)`, and
  `L_1`, `L_2` written out term by term are (A.4a)-(A.4c) of arXiv:2603.28697 (Hörmander's
  (7.7.13) expanded): `L_1 u = (i/2) Δ_A u − (i/8) Δ_A²(g u) + (i/96) Δ_A³(g² u)` at `0`, and
  `L_2 u = −Δ_A² u/(2² 0! 2!) + Δ_A³(g u)/(2³ 1! 3!) − Δ_A⁴(g² u)/(2⁴ 2! 4!) + Δ_A⁵(g³ u)/(2⁵ 3! 5!)
  − Δ_A⁶(g⁴ u)/(2⁶ 4! 6!)`, with `Δ_A = (A⁻¹)ᵃᵇ ∂_a ∂_b`.
* **Order zero is the leading term** (`stationary_phase_pi_of_expansion`): the case `k = 0` of
  `stationary_phase_pi_expansion` gives the conclusion of `stationary_phase_pi`.
* **Non-vacuity, two critical points** (`stationary_phase_twoPhase_expansion`): the phase
  `x³/3 − x + i (x² − 1)²` with critical points `±1` satisfies every hypothesis, for every `k`.
* **The branch, real Hessian**: `invSqrtDet (-I • A) = |det A|^{-1/2} e^{iπ sgn A/4}` for real
  diagonal `A` is `invSqrtDet_neg_I_real_diagonal`.
-/

@[expose] public section

namespace Lightlike.Oscillatory

open MeasureTheory Complex Matrix Finset Set Filter Asymptotics
open scoped Real ContDiff Topology

variable {n : ℕ}

/-- (A.4a): `L_0 u = u(0)`. -/
theorem statL_zero (φ u : (Fin n → ℝ) → ℂ) : statL φ u 0 = u 0 := by
  simp [statL]

/-- (A.4b): `L_1 u = (i/2) Δ_A u(0) − (i/8) Δ_A²(g u)(0) + (i/96) Δ_A³(g² u)(0)`. -/
theorem statL_one (φ u : (Fin n → ℝ) → ℂ) :
    statL φ u 1 = I / 2 * lapA (hessMat φ 0) u 0 -
      I / 8 * (lapA (hessMat φ 0))^[2] (fun x => phaseRem φ x * u x) 0 +
      I / 96 * (lapA (hessMat φ 0))^[3] (fun x => phaseRem φ x ^ 2 * u x) 0 := by
  simp only [statL, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, pow_one,
    zero_add]
  norm_num [Nat.factorial]
  ring_nf
  rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
  ring

/-- (A.4c): `L_2 u = Σ_{μ ≤ 4} (−1)^{μ+1} Δ_A^{2+μ}(g^μ u)(0) / (2^{2+μ} μ! (2+μ)!)`. -/
theorem statL_two (φ u : (Fin n → ℝ) → ℂ) :
    statL φ u 2 = -(1 / (2 ^ 2 * 2)) * (lapA (hessMat φ 0))^[2] u 0 +
      1 / (2 ^ 3 * 6) * (lapA (hessMat φ 0))^[3] (fun x => phaseRem φ x * u x) 0 -
      1 / (2 ^ 4 * 2 * 24) * (lapA (hessMat φ 0))^[4] (fun x => phaseRem φ x ^ 2 * u x) 0 +
      1 / (2 ^ 5 * 6 * 120) * (lapA (hessMat φ 0))^[5] (fun x => phaseRem φ x ^ 3 * u x) 0 -
      1 / (2 ^ 6 * 24 * 720) * (lapA (hessMat φ 0))^[6] (fun x => phaseRem φ x ^ 4 * u x) 0 := by
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  simp only [statL, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, pow_one,
    zero_add]
  norm_num [Nat.factorial]
  ring_nf
  simp only [I_sq, h4, show I ^ 6 = -1 by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, I_sq,
    one_mul]]
  ring

/-- Order zero of `stationary_phase_pi_expansion` is `stationary_phase_pi`. -/
theorem stationary_phase_pi_of_expansion {φ a : (Fin n → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hIm : ∀ x ∈ tsupport a, 0 ≤ (φ x).im)
    (K : Finset (Fin n → ℝ))
    (hK : ∀ x ∈ tsupport a, ((φ x).im = 0 ∧ fderiv ℝ φ x = 0) ↔ x ∈ K)
    (hKs : ∀ x ∈ K, x ∈ tsupport a) (hnd : ∀ x ∈ K, (-I • hessMat φ x).det ≠ 0) :
    (fun τ : ℝ => (∫ x, a x * cexp (I * τ * φ x)) -
        ∑ x₀ ∈ K, cexp (I * τ * φ x₀) * ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) *
          invSqrtDet (-I • hessMat φ x₀) * a x₀)
      =O[atTop] fun τ : ℝ => τ ^ (-((n : ℝ) / 2) - 1) := by
  have h := stationary_phase_pi_expansion hφ ha hc hIm K hK hKs hnd 0
  simp only [zero_add, Finset.sum_range_one, pow_zero, ofReal_one, one_mul, statL_zero,
    add_zero, CharP.cast_eq_zero, sub_zero] at h
  exact h

/-- Non-vacuity of `stationary_phase_pi_expansion`: two critical points, every order. -/
theorem stationary_phase_twoPhase_expansion (k : ℕ) :
    (fun τ : ℝ => (∫ x, smallAmp two_pos x * cexp (I * τ * twoPhase x)) -
        ∑ x₀ ∈ ({ptOne, ptNegOne} : Finset (Fin 1 → ℝ)),
          cexp (I * τ * twoPhase x₀) * ((2 * π / τ) ^ (((1 : ℕ) : ℝ) / 2) : ℝ) *
            invSqrtDet (-I • hessMat twoPhase x₀) *
              ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
                statL (recentre twoPhase x₀) (fun y => smallAmp two_pos (x₀ + y)) j)
      =O[atTop] fun τ : ℝ => τ ^ (-(((1 : ℕ) : ℝ) / 2) - k - 1) := by
  have hn1 : ‖ptOne‖ ≤ 2 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    simp [ptOne]
  have hn2 : ‖ptNegOne‖ ≤ 2 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    simp [ptNegOne]
  have ha1 := smallAmp_eq_one two_pos hn1
  have ha2 := smallAmp_eq_one two_pos hn2
  have hpm : ptOne ≠ ptNegOne := fun h => by
    have := congrFun h 0
    simp [ptOne, ptNegOne] at this
    linarith
  have hφ1 : twoPhase ptOne = -(2 / 3) := by
    simp only [twoPhase, twoPoly, ptOne]
    push_cast
    ring
  have hφ2 : twoPhase ptNegOne = 2 / 3 := by
    simp only [twoPhase, twoPoly, ptNegOne]
    push_cast
    ring
  have hd1 : -I • hessMat twoPhase ptOne = diagonal fun _ => 8 - 2 * I := by
    rw [neg_I_hessMat_twoPhase (s := 1) rfl]
    congr 1
    funext
    push_cast
    linear_combination (-8) * I_sq
  have hd2 : -I • hessMat twoPhase ptNegOne = diagonal fun _ => 8 + 2 * I := by
    rw [neg_I_hessMat_twoPhase (s := -1) rfl]
    congr 1
    funext
    push_cast
    linear_combination (-8) * I_sq
  have hK : ∀ x ∈ tsupport (smallAmp two_pos),
      ((twoPhase x).im = 0 ∧ fderiv ℝ twoPhase x = 0) ↔ x ∈ ({ptOne, ptNegOne} : Finset _) := by
    intro x _
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      rw [im_twoPhase] at h
      have hx2 : (x 0 - 1) * (x 0 + 1) = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 - 1)]
      rcases mul_eq_zero.mp hx2 with h1 | h1
      · left
        funext i
        rw [Subsingleton.elim i 0]
        simp only [ptOne]
        linarith
      · right
        funext i
        rw [Subsingleton.elim i 0]
        simp only [ptNegOne]
        linarith
    · rintro (rfl | rfl)
      · exact ⟨by rw [hφ1]; simp, fderiv_twoPhase_eq_zero (by simp [ptOne])⟩
      · exact ⟨by rw [hφ2]; simp, fderiv_twoPhase_eq_zero (by simp [ptNegOne])⟩
  exact stationary_phase_pi_expansion contDiff_twoPhase (contDiff_smallAmp two_pos)
    (hasCompactSupport_smallAmp two_pos)
    (fun x _ => by rw [im_twoPhase]; positivity) {ptOne, ptNegOne} hK
    (fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact subset_tsupport _ (by simp [Function.mem_support, ha1])
      · exact subset_tsupport _ (by simp [Function.mem_support, ha2]))
    (fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [hd1, det_diagonal, Fin.prod_univ_one]
        intro h0
        simpa using congrArg Complex.re h0
      · rw [hd2, det_diagonal, Fin.prod_univ_one]
        intro h0
        simpa using congrArg Complex.re h0) k

end Lightlike.Oscillatory
