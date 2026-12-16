import Lightlike.Spacetime.RiccatiFocusing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Focusing with twist: a positive result (GE3, Tier 1)

`Twist.lean` shows that the twisted Raychaudhuri inequality `Θ' ≤ -Θ²/m + ω²` has solutions defined for all time
when `Θ` is a small negative constant. Here is the complementary positive result: if the congruence is
*sufficiently* converging at the start, `Θ(0) < -b` with `b² = m ω²`, the twist cannot prevent focusing, and
the focal time satisfies `L ≤ m/(-b - Θ(0))`. The proof: `Ψ = Θ + b` satisfies `Ψ' ≤ -Ψ²/m` and stays negative.
-/

open Set Filter Topology

namespace Lightlike

/-- **Focusing with twist.** Let `b ≥ 0` and `Θ' ≤ -(Θ² - b²)/m` on `[0, L)` (for `b = √m·ω` this is
`Θ' ≤ -Θ²/m + ω²`). If `Θ(0) < -b` then `L ≤ m/(-b - Θ(0))`. -/
theorem focusing_twisted {Θ Θ' : ℝ → ℝ} {L m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hd : ∀ s ∈ Ico 0 L, HasDerivAt Θ (Θ' s) s)
    (hle : ∀ s ∈ Ico 0 L, Θ' s ≤ -((Θ s) ^ 2 - b ^ 2) / m)
    (h0 : Θ 0 < -b) : L ≤ m / (-b - Θ 0) := by
  have hpos : 0 < -b - Θ 0 := by linarith
  -- Ψ = Θ + b stays below Ψ 0 < 0
  have hbd : ∀ s ∈ Ico 0 L, Θ s + b ≤ Θ 0 + b := by
    intro s hs
    have hcont : ContinuousOn (fun t => Θ t + b) (Icc 0 s) := fun t ht =>
      ((hd t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).continuousAt.add continuousAt_const).continuousWithinAt
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => Θ t + b) (f' := Θ')
      (a := 0) (b := s) (B := fun _ => Θ 0 + b) (B' := fun _ => (0:ℝ)) hcont
      (fun t ht => ((hd t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩).add_const b).hasDerivWithinAt)
      le_rfl continuousOn_const (fun t _ => hasDerivAt_const t _ |>.hasDerivWithinAt)
      (fun t ht heq => by
        have h1 := hle t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩
        have hΘ : Θ t = Θ 0 := by simpa using heq
        rw [hΘ] at h1
        have h2 : -((Θ 0) ^ 2 - b ^ 2) / m < 0 := by
          apply div_neg_of_neg_of_pos _ hm
          nlinarith
        linarith)
    exact key ⟨hs.1, le_rfl⟩
  have h := focusing (Θ := fun s => Θ s + b) (Θ' := Θ') (L := L) hm
    (fun s hs => (hd s hs).add_const b)
    (fun s hs => by
      have h1 := hle s hs
      have h2 := hbd s hs
      have h3 : Θ s + b ≤ Θ 0 + b := h2
      have h4 : Θ s + b < 0 := by linarith
      have : -((Θ s) ^ 2 - b ^ 2) / m ≤ -(Θ s + b) ^ 2 / m := by
        apply div_le_div_of_nonneg_right _ hm.le
        nlinarith
      exact h1.trans this)
    (by simpa using (by linarith : Θ 0 + b < 0))
  have habs : |Θ 0 + b| = -b - Θ 0 := by
    rw [abs_of_neg (by linarith)]; ring
  simpa [habs] using h

/-- **The condition `b ≥ 0` is needed** in `focusing_twisted`, for every `m > 0`: if `b < 0`, then `Θ ≡ 0` satisfies the
hypotheses on `[0, L)` for every `L` (`Θ' = 0 ≤ b²/m` and `Θ(0) = 0 < -b`), and `L = m/(-b) + 1` exceeds the bound
`m/(-b - Θ(0)) = m/(-b)`. -/
theorem focusing_twisted_fails_of_neg_b {m b : ℝ} (hm : 0 < m) (hb : b < 0) :
    ∃ (Θ Θ' : ℝ → ℝ) (L : ℝ), (∀ s ∈ Ico 0 L, HasDerivAt Θ (Θ' s) s) ∧
      (∀ s ∈ Ico 0 L, Θ' s ≤ -((Θ s) ^ 2 - b ^ 2) / m) ∧ Θ 0 < -b ∧ ¬ L ≤ m / (-b - Θ 0) := by
  refine ⟨fun _ => 0, fun _ => 0, m / (-b) + 1, fun s _ => hasDerivAt_const s 0, fun _ _ => ?_, ?_, ?_⟩
  · have h : (0 : ℝ) ≤ b ^ 2 / m := by positivity
    calc (0 : ℝ) ≤ b ^ 2 / m := h
      _ = -((0 : ℝ) ^ 2 - b ^ 2) / m := by ring
  · show (0 : ℝ) < -b
    linarith
  · show ¬ m / (-b) + 1 ≤ m / (-b - 0)
    rw [sub_zero]
    linarith

/-- **The condition `m > 0` is needed** in `focusing_twisted`, for every `b`: if `m ≤ 0`, then the constant
`Θ ≡ -|b| - 1` satisfies the hypotheses on `[0, 1)` (`Θ² - b² = 2|b| + 1 ≥ 0`, so `-(Θ² - b²)/m ≥ 0 = Θ'`, and
`Θ(0) < -b`), and `L = 1` exceeds the bound `m/(-b - Θ(0)) ≤ 0` (for `m = 0` the bound is `0` by `x / 0 = 0`). -/
theorem focusing_twisted_fails_of_nonpos_m {m : ℝ} (hm : m ≤ 0) (b : ℝ) :
    ∃ (Θ Θ' : ℝ → ℝ) (L : ℝ), (∀ s ∈ Ico 0 L, HasDerivAt Θ (Θ' s) s) ∧
      (∀ s ∈ Ico 0 L, Θ' s ≤ -((Θ s) ^ 2 - b ^ 2) / m) ∧ Θ 0 < -b ∧ ¬ L ≤ m / (-b - Θ 0) := by
  have hab := le_abs_self b
  refine ⟨fun _ => -|b| - 1, fun _ => 0, 1, fun s _ => hasDerivAt_const s _, fun _ _ => ?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ -((-|b| - 1) ^ 2 - b ^ 2) / m
    have h1 : 0 ≤ (-|b| - 1) ^ 2 - b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    exact div_nonneg_of_nonpos (by linarith) hm
  · show -|b| - 1 < -b
    linarith
  · show ¬ (1 : ℝ) ≤ m / (-b - (-|b| - 1))
    have hpos : 0 < -b - (-|b| - 1) := by linarith
    have h2 : m / (-b - (-|b| - 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hm hpos.le
    linarith

end Lightlike
