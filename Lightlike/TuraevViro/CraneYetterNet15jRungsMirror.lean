import Lightlike.TuraevViro.CraneYetterNet15jRungs
import Lightlike.TemperleyLieb.RungRecouplingMirror

/-!
# The mirrored rungs of the 15j ladder on a fused channel

A rung whose vertex splits the right rail and whose dual vertex merges the left rail with the rung, applied to the fused
vertex of its two input rails, is a recoupling coefficient times the fused vertex of the next two rails in the same
channel (`rung_apply_mirror`, from `rung_UR_single`). This gives the third and fifth rungs of the ladder
(`net15jRung₂_Vop`, `net15jRung₄_Vop`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] [CharZero k]

/-- **A mirrored rung on a fused pair**, in the factored form of the ladder:
`(W(a, b; g) · sh_a V(b, c; f)) · V(a, B; d') = Fc κ · V(a + b - 2g, c; d₀)` with `B = b + c - 2f`. -/
theorem rung_apply_mirror (q : kˣ) (hδ : loopVal q ≠ 0) {a b c f d' g d₀ B : ℕ} (hB : B = b + c - 2 * f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ B) (hga : g ≤ a) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ c) (htot : a + b - 2 * g + c - 2 * d₀ = a + B - 2 * d') :
    Wop q a b g * sh a (Vop q b c f) * Vop q a B d' =
      (Fc q a b c g d₀ f d' * kapRec q a b g) • (Vop q (a + b - 2 * g) c d₀ : Module.End k (ModelSpace k)) := by
  subst hB
  have := rung_UR_single (k := k) q hδ ha hb hd hq2 hfb hfc hda hdf hga hgb hd₀ htot
  unfold UR at this
  rwa [mul_assoc]

section rungs

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The third rung on the fused pair `(014, I 0)`**: `R₂ · V(014, I 0; i) = Fc κ · V(I 2, 123; d₀)`. -/
theorem net15jRung₂_Vop (hδ : loopVal (a ^ 2) ≠ 0)
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (ha : 1 ≤ J {0, 1, 4}) (hb : 1 ≤ J {1, 3, 4})
    (hd : ∀ j, j ≤ J {0, 1, 4} + J {1, 3, 4} + J {1, 2, 3} + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ J {0, 1, 4} + J {1, 3, 4} + J {1, 2, 3} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    {i d₀ : ℕ} (hda : i ≤ J {0, 1, 4}) (hdf : i ≤ I 0) (hd₀ : d₀ ≤ J {1, 2, 3})
    (htot : I 2 + J {1, 2, 3} - 2 * d₀ = J {0, 1, 4} + I 0 - 2 * i) :
    net15jRung₂ a J I * Vop (a ^ 2) (J {0, 1, 4}) (I 0) i =
      (Fc (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₀
          ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) i *
        kapRec (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)) •
      (Vop (a ^ 2) (I 2) (J {1, 2, 3}) d₀ : Module.End k (ModelSpace k)) := by
  obtain ⟨y1, y2, y3, y4⟩ := h2b; obtain ⟨x1, x2, x3, x4⟩ := h0t
  have := rung_apply_mirror (k := k) (a ^ 2) hδ (a := J {0, 1, 4}) (b := J {1, 3, 4}) (c := J {1, 2, 3})
    (f := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) (g := (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) (B := I 0) (by omega)
    ha hb hd hq2 (by omega) (by omega) hda hdf (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 1, 4} + J {1, 3, 4} - 2 * ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) = I 2 by omega] at this
  unfold net15jRung₂; exact this

/-- **The fifth rung on the fused pair `(034, I 4)`**: `R₄ · V(034, I 4; i) = Fc κ · V(I 1, 012; d₀)`. -/
theorem net15jRung₄_Vop (hδ : loopVal (a ^ 2) ≠ 0)
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (ha : 1 ≤ J {0, 3, 4}) (hb : 1 ≤ J {0, 2, 3})
    (hd : ∀ j, j ≤ J {0, 3, 4} + J {0, 2, 3} + J {0, 1, 2} + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ J {0, 3, 4} + J {0, 2, 3} + J {0, 1, 2} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    {i d₀ : ℕ} (hda : i ≤ J {0, 3, 4}) (hdf : i ≤ I 4) (hd₀ : d₀ ≤ J {0, 1, 2})
    (htot : I 1 + J {0, 1, 2} - 2 * d₀ = J {0, 3, 4} + I 4 - 2 * i) :
    net15jRung₄ a J I * Vop (a ^ 2) (J {0, 3, 4}) (I 4) i =
      (Fc (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) d₀
          ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) i *
        kapRec (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) •
      (Vop (a ^ 2) (I 1) (J {0, 1, 2}) d₀ : Module.End k (ModelSpace k)) := by
  obtain ⟨w1, w2, w3, w4⟩ := h1t; obtain ⟨x1, x2, x3, x4⟩ := h4t
  have := rung_apply_mirror (k := k) (a ^ 2) hδ (a := J {0, 3, 4}) (b := J {0, 2, 3}) (c := J {0, 1, 2})
    (f := (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) (g := (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) (B := I 4) (by omega)
    ha hb hd hq2 (by omega) (by omega) hda hdf (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 3, 4} + J {0, 2, 3} - 2 * ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) = I 1 by omega] at this
  unfold net15jRung₄; exact this

end rungs

end Lightlike.TV
