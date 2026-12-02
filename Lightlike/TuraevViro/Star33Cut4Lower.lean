import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TuraevViro.CraneYetterNet15jMove
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.FusionRootGlue

/-!
# The lower part of the 15j network has continuous entries in the angle

`entryCont_net15jLower`, in a file of its own: its proof carries the side conditions of nine factors.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

/-- The arms of an admissible triad: `f = (x + y − c)/2` is at most `x` and `y`, and `x + y − 2f = c`. -/
theorem triad_arms {x y c : ℕ} (ht : IsTriad x y c) :
    (x + y - c) / 2 ≤ x ∧ (x + y - c) / 2 ≤ y ∧ x + y - 2 * ((x + y - c) / 2) = c ∧
      2 * ((x + y - c) / 2) = x + y - c := by
  unfold IsTriad at ht; omega

/-- `entryCont_sh_Vop` at the arms of an admissible triad `(x, y, c)`. -/
theorem entryCont_sh_Vop_triad {p x y c m N : ℕ} (θ₀ : ℝ) (ht : IsTriad x y c) (h : p + c ≤ m) (hx : x ≤ N)
    (hy : y ≤ N) (hc : c ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m (m + (x + y - c))
      (fun θ => sh p (Vop (qE θ) x y ((x + y - c) / 2) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := triad_arms ht
  exact (entryCont_sh_Vop θ₀ h1 h2 (by rw [h3]; exact h) hx hy (by rw [h3]; exact hc) hd).cast_counts rfl
    (by rw [h4])

/-- `entryCont_sh_Wop` at the arms of an admissible triad `(x, y, c)`. -/
theorem entryCont_sh_Wop_triad {p x y c m N : ℕ} (θ₀ : ℝ) (ht : IsTriad x y c) (h : p + (x + y) ≤ m + (x + y - c))
    (hx : x ≤ N) (hy : y ≤ N) (hc : c ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont (m + (x + y - c)) m
      (fun θ => sh p (Wop (qE θ) x y ((x + y - c) / 2) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := triad_arms ht
  exact (entryCont_sh_Wop θ₀ h1 h2 (by rw [h4]; exact h) hx hy (by rw [h3]; exact hc) hd).cast_counts
    (by rw [h4]) rfl

theorem entryCont_net15jLower (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (w : ℕ) :
    EntryCont (J {0, 2, 4} + w)
      (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jLower (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  -- the triads stay folded: each count equation below sees only the one inequality it needs
  have e3b : I 3 ≤ J {1, 2, 4} + J {0, 1, 4} := h3b.1
  have e0b : I 0 ≤ J {1, 2, 4} + J {2, 3, 4} := h0b.1
  have e1b : I 1 ≤ J {2, 3, 4} + J {0, 2, 4} := h1b.1
  have e3t : I 3 ≤ J {0, 2, 4} + J {0, 1, 2} := h3t.1
  have e0t : I 0 ≤ J {1, 2, 3} + J {1, 3, 4} := h0t.1
  have e1t : I 1 ≤ J {0, 3, 4} + J {0, 2, 3} := h1t.1
  have k1 := entryCont_nestCup (l := 0) (c := J {0, 2, 4} + w) (Nat.zero_le _) θ₀ (J {1, 2, 4})
  have k2 := entryCont_nestCup (l := 2 * J {1, 2, 4}) (c := J {0, 2, 4} + w + 2 * J {1, 2, 4}) (by omega) θ₀
    (J {2, 3, 4})
  have k3 := entryCont_nestCup (l := J {1, 2, 4}) (c := J {0, 2, 4} + w + 2 * J {1, 2, 4} + 2 * J {2, 3, 4})
    (by omega) θ₀ (J {0, 1, 4})
  have w3 := (entryCont_sh_Wop_triad (p := 0)
    (m := I 3 + J {0, 1, 4} + J {1, 2, 4} + 2 * J {2, 3, 4} + J {0, 2, 4} + w) θ₀ h3b (by omega)
    (hJ {1, 2, 4}) (hJ {0, 1, 4}) (hI 3) hd).cast_counts
    (n' := J {0, 2, 4} + w + 2 * J {1, 2, 4} + 2 * J {2, 3, 4} + 2 * J {0, 1, 4})
    (by clear e0b e1b e3t e0t e1t; omega) rfl
  have w0 := (entryCont_sh_Wop_triad (p := I 3 + J {0, 1, 4})
    (m := I 3 + J {0, 1, 4} + I 0 + J {2, 3, 4} + J {0, 2, 4} + w) θ₀ h0b (by omega)
    (hJ {1, 2, 4}) (hJ {2, 3, 4}) (hI 0) hd).cast_counts
    (n' := I 3 + J {0, 1, 4} + J {1, 2, 4} + 2 * J {2, 3, 4} + J {0, 2, 4} + w) (by clear e3b e1b e3t e0t e1t; omega)
    rfl
  have w1 := (entryCont_sh_Wop_triad (p := I 3 + J {0, 1, 4} + I 0)
    (m := I 3 + J {0, 1, 4} + I 0 + I 1 + w) θ₀ h1b (by omega)
    (hJ {2, 3, 4}) (hJ {0, 2, 4}) (hI 1) hd).cast_counts
    (n' := I 3 + J {0, 1, 4} + I 0 + J {2, 3, 4} + J {0, 2, 4} + w) (by clear e3b e0b e3t e0t e1t; omega) rfl
  have v3 := (entryCont_sh_Vop_triad (p := 0) (m := I 3 + J {0, 1, 4} + I 0 + I 1 + w) θ₀ h3t (by omega)
    (hJ {0, 2, 4}) (hJ {0, 1, 2}) (hI 3) hd).cast_counts
    (m' := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0 + I 1 + w) rfl (by clear e3b e0b e1b e0t e1t; omega)
  have v0 := (entryCont_sh_Vop_triad (p := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
    (m := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0 + I 1 + w) θ₀ h0t (by omega)
    (hJ {1, 2, 3}) (hJ {1, 3, 4}) (hI 0) hd).cast_counts
    (m' := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + I 1 + w) rfl
    (by clear e3b e0b e1b e3t e1t; omega)
  have v1 := (entryCont_sh_Vop_triad (p := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
    (m := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + I 1 + w) θ₀ h1t (by omega)
    (hJ {0, 3, 4}) (hJ {0, 2, 3}) (hI 1) hd).cast_counts
    (m' := J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w) rfl
    (by clear e3b e0b e1b e3t e0t; omega)
  refine ((((((((v1.mul v0).mul v3).mul w1).mul w0).mul w3).mul k3).mul k2).mul k1).congr fun θ => ?_
  simp only [net15jLower, aHalf_sq]

end cont

end Lightlike.TV
