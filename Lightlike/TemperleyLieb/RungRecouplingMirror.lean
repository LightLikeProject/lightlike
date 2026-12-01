import Mathlib
import Lightlike.TemperleyLieb.RungRecoupling

/-!
# A mirrored rung on a fused pair of rails

The mirror of `rung_UL_single`: a rung whose vertex splits the right rail and whose dual vertex merges the left rail
with the rung, applied to the right tree `UR(a, b, c; f, d') = sh_a V(b, c; f) · V(a, b + c - 2f; d')`, keeps one
channel of the next pair:

`W(a, b; g) · UR(a, b, c; f, d') = Fc(a, b, c; g, d₀, f, d') κ(a, b; g) · V(a + b - 2g, c; d₀)`.

The proof expands the right tree in left trees (`expansion_range`); the dual vertex keeps only the channel `g`
(`Wop_mul_Vop`, `channel_orth`), and the total colour picks `d₀` (`Fc_total`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A mirrored rung on a fused pair of rails, one channel**. -/
theorem rung_UR_single [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c f d' g d₀ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ b + c - 2 * f) (hga : g ≤ a) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ c) (htot : a + b - 2 * g + c - 2 * d₀ = a + (b + c - 2 * f) - 2 * d') :
    Wop q a b g * UR q a b c f d' =
      (Fc q a b c g d₀ f d' * kapRec q a b g) • (Vop q (a + b - 2 * g) c d₀ : Module.End k (ModelSpace k)) := by
  rw [expansion_range q hδ a b c f d' (by omega) (fun j hj => hd j (by omega)) hq2 hfb hfc hda hdf, Finset.mul_sum]
  have hbub : ∀ e d, e ≤ a → e ≤ b → Wop q a b g * UL q a b c e d =
      if e = g then kapRec q a b g • (Vop q (a + b - 2 * g) c d : Module.End k (ModelSpace k)) else 0 := by
    intro e d hea heb
    unfold UL
    rw [← mul_assoc]
    split_ifs with heg
    · subst heg
      have hp := jwAt_mul_Qab' (k := k) q (a + b - 2 * e) c (fun j hj => hd j (by omega))
      have habs : (jwAt q 0 (a + b - 2 * e) : Module.End k (ModelSpace k)) * Vop q (a + b - 2 * e) c d =
          Vop q (a + b - 2 * e) c d := by
        unfold Vop; rw [← mul_assoc, ← mul_assoc, hp]
      rw [Wop_mul_Vop q a b e hea heb (fun j hj => hd j (by omega)), smul_mul_assoc, habs]
    · rw [channel_orth q a b g e ha hb hga hgb hea heb (fun t ht => hd t (by omega))
        (lamRec_ne q a b g e hga hgb hea heb (Ne.symm heg) (fun m h1 h2 => hq2 m h1 (by omega))), zero_mul]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.2 (Nat.lt_succ_of_le hga))]
  · rw [Finset.sum_eq_single_of_mem d₀ (Finset.mem_range.2 (Nat.lt_succ_of_le hd₀))]
    · rw [hbub g d₀ hga hgb]
      simp only [↓reduceIte, smul_smul]
    · intro d _ hdd
      by_cases hF : Fc (k := k) q a b c g d f d' = 0
      · rw [hF, zero_smul]
      have := Fc_total (k := k) q hδ a b c g d f d' (by omega) (fun j hj => hd j (by omega)) hfb hfc hda hdf hF
      obtain ⟨_, hdg⟩ := Fc_guard hF
      have h1 := hdg.trans (min_le_left _ _)
      have h2 := hdg.trans (min_le_right _ _)
      exact absurd (by omega : d = d₀) hdd
  · intro e _ heg
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hF : Fc (k := k) q a b c e d f d' = 0
    · rw [hF, zero_smul]
    obtain ⟨he, _⟩ := Fc_guard hF
    rw [hbub e d (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _))]
    simp only [heg, ↓reduceIte, smul_zero]

end Lightlike.TemperleyLieb
