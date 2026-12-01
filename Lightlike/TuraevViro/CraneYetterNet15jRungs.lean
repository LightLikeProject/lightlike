import Lightlike.TuraevViro.CraneYetterNet15jClosure
import Lightlike.TemperleyLieb.RungRecoupling

/-!
# The rungs of the 15j ladder on a fused channel

A rung of the ladder whose vertex splits the left rail and whose dual vertex merges on the right, applied to the fused
vertex `V(a, b; i)` of its two input rails, is a recoupling coefficient times the fused vertex of the next two rails in
the same channel (`rung_apply`, from `rung_UL_single`). This gives the first, second and fourth rungs of the ladder
(`net15jRung₀_Vop`, `net15jRung₁_Vop`, `net15jRung₃_Vop`). The fused channel `a + b - 2 i` is kept by each rung.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] [CharZero k]

/-- **A rung on a fused pair**, in the factored form of the ladder:
`(sh_{a'} W(c, b; g) · V(a', c; f)) · V(a, b; i) = Fc κ · V(a', c + b - 2g; d₀)` with `a = a' + c - 2f`. -/
theorem rung_apply (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g d₀ A : ℕ} (hA : A = a' + c - 2 * f) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ A) (hgc : g ≤ c) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ a') (htot : c + b - 2 * g + a' - 2 * d₀ = A + b - 2 * i) :
    sh a' (Wop q c b g) * Vop q a' c f * Vop q A b i =
      (Fc q b c a' g d₀ f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d₀ : Module.End k (ModelSpace k)) := by
  subst hA
  have := rung_UL_single (k := k) q hδ hb hc hd hq2 hfa hfc hib hia hgc hgb hd₀ (by omega)
  unfold UL at this
  rwa [mul_assoc]

section rungs

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The first rung on the fused pair `(012, I 1)`**: `R₀ · V(012, I 1; i) = Fc κ · V(I 3, 234; d₀)`. -/
theorem net15jRung₀_Vop (hδ : loopVal (a ^ 2) ≠ 0)
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (hb : 1 ≤ I 1) (hc : 1 ≤ J {0, 2, 4})
    (hd : ∀ j, j ≤ I 3 + I 1 + J {0, 2, 4} + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ I 3 + I 1 + J {0, 2, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    {i d₀ : ℕ} (hib : i ≤ I 1) (hia : i ≤ J {0, 1, 2}) (hd₀ : d₀ ≤ I 3)
    (htot : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i) :
    net15jRung₀ a J I * Vop (a ^ 2) (J {0, 1, 2}) (I 1) i =
      (Fc (a ^ 2) (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀
          ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i *
        kapRec (a ^ 2) (J {0, 2, 4}) (I 1) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2)) •
      (Vop (a ^ 2) (I 3) (J {2, 3, 4}) d₀ : Module.End k (ModelSpace k)) := by
  obtain ⟨v1, v2, v3, v4⟩ := h1b; obtain ⟨w1, w2, w3, w4⟩ := h3t
  have := rung_apply (k := k) (a ^ 2) hδ (a' := I 3) (b := I 1) (c := J {0, 2, 4})
    (f := (I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) (g := (J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) (A := J {0, 1, 2}) (by omega) hb hc hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 2, 4} + I 1 - 2 * ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) = J {2, 3, 4} by omega] at this
  unfold net15jRung₀; exact this

/-- **The second rung on the fused pair `(I 3, 234)`**: `R₁ · V(I 3, 234; i) = Fc κ · V(014, I 0; d₀)`. -/
theorem net15jRung₁_Vop (hδ : loopVal (a ^ 2) ≠ 0)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (hb : 1 ≤ J {2, 3, 4}) (hc : 1 ≤ J {1, 2, 4})
    (hd : ∀ j, j ≤ J {0, 1, 4} + J {2, 3, 4} + J {1, 2, 4} + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ J {0, 1, 4} + J {2, 3, 4} + J {1, 2, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    {i d₀ : ℕ} (hib : i ≤ J {2, 3, 4}) (hia : i ≤ I 3) (hd₀ : d₀ ≤ J {0, 1, 4})
    (htot : I 0 + J {0, 1, 4} - 2 * d₀ = I 3 + J {2, 3, 4} - 2 * i) :
    net15jRung₁ a J I * Vop (a ^ 2) (I 3) (J {2, 3, 4}) i =
      (Fc (a ^ 2) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₀
          ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) i *
        kapRec (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) •
      (Vop (a ^ 2) (J {0, 1, 4}) (I 0) d₀ : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b
  have := rung_apply (k := k) (a ^ 2) hδ (a' := J {0, 1, 4}) (b := J {2, 3, 4}) (c := J {1, 2, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (g := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) (A := I 3) (by omega) hb hc hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = I 0 by omega] at this
  unfold net15jRung₁; exact this

/-- **The fourth rung on the fused pair `(I 2, 123)`**: `R₃ · V(I 2, 123; i) = Fc κ · V(034, I 4; d₀)`. -/
theorem net15jRung₃_Vop (hδ : loopVal (a ^ 2) ≠ 0)
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 3})
    (hd : ∀ j, j ≤ J {0, 3, 4} + J {1, 2, 3} + J {0, 1, 3} + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ J {0, 3, 4} + J {1, 2, 3} + J {0, 1, 3} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    {i d₀ : ℕ} (hib : i ≤ J {1, 2, 3}) (hia : i ≤ I 2) (hd₀ : d₀ ≤ J {0, 3, 4})
    (htot : I 4 + J {0, 3, 4} - 2 * d₀ = I 2 + J {1, 2, 3} - 2 * i) :
    net15jRung₃ a J I * Vop (a ^ 2) (I 2) (J {1, 2, 3}) i =
      (Fc (a ^ 2) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₀
          ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) i *
        kapRec (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) •
      (Vop (a ^ 2) (J {0, 3, 4}) (I 4) d₀ : Module.End k (ModelSpace k)) := by
  obtain ⟨z1, z2, z3, z4⟩ := h4b; obtain ⟨w1, w2, w3, w4⟩ := h2t
  have := rung_apply (k := k) (a ^ 2) hδ (a' := J {0, 3, 4}) (b := J {1, 2, 3}) (c := J {0, 1, 3})
    (f := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) (g := (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) (A := I 2) (by omega) hb hc hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 1, 3} + J {1, 2, 3} - 2 * ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) = I 4 by omega] at this
  unfold net15jRung₃; exact this

end rungs

end Lightlike.TV
