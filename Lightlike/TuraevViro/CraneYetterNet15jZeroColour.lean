import Lightlike.TuraevViro.CraneYetterNet15jRungsMirror
import Lightlike.TemperleyLieb.RungRecouplingZero
import Lightlike.TuraevViro.CraneYetterNet15jClosedForm

/-!
# The 15j ladder for all colours

The five rung lemmas of `CraneYetterNet15jRungs.lean` and `CraneYetterNet15jRungsMirror.lean` without the hypotheses
`1 ≤ b`, `1 ≤ c` on the two colours met by the dual vertex (from `rung_UL_single'`, `rung_UR_single'`): an empty rung
or an empty rail is allowed. With them the 15j network on one fused channel is the ladder coefficient for all
colours (`closedVal_net15j₅_channel'`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] [CharZero k]

/-- **A rung on a fused pair** for all colours, in the factored form of the ladder:
`(sh_{a'} W(c, b; g) · V(a', c; f)) · V(a, b; i) = Fc κ · V(a', c + b - 2g; d₀)` with `a = a' + c - 2f`. -/
theorem rung_apply' (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g d₀ A : ℕ} (hA : A = a' + c - 2 * f)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ A) (hgc : g ≤ c) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ a') (htot : c + b - 2 * g + a' - 2 * d₀ = A + b - 2 * i) :
    sh a' (Wop q c b g) * Vop q a' c f * Vop q A b i =
      (Fc q b c a' g d₀ f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d₀ : Module.End k (ModelSpace k)) := by
  subst hA
  have := rung_UL_single' (k := k) q hδ hd hq2 hfa hfc hib hia hgc hgb hd₀ (by omega)
  unfold UL at this
  rwa [mul_assoc]

/-- **A mirrored rung on a fused pair** for all colours, in the factored form of the ladder:
`(W(a, b; g) · sh_a V(b, c; f)) · V(a, B; d') = Fc κ · V(a + b - 2g, c; d₀)` with `B = b + c - 2f`. -/
theorem rung_apply_mirror' (q : kˣ) (hδ : loopVal q ≠ 0) {a b c f d' g d₀ B : ℕ} (hB : B = b + c - 2 * f)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ B) (hga : g ≤ a) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ c) (htot : a + b - 2 * g + c - 2 * d₀ = a + B - 2 * d') :
    Wop q a b g * sh a (Vop q b c f) * Vop q a B d' =
      (Fc q a b c g d₀ f d' * kapRec q a b g) • (Vop q (a + b - 2 * g) c d₀ : Module.End k (ModelSpace k)) := by
  subst hB
  have := rung_UR_single' (k := k) q hδ hd hq2 hfb hfc hda hdf hga hgb hd₀ htot
  unfold UR at this
  rwa [mul_assoc]

section rungs

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The first rung on the fused pair `(012, I 1)`** for all colours: `R₀ · V(012, I 1; i) = Fc κ · V(I 3, 234; d₀)`.
-/
theorem net15jRung₀_Vop' (hδ : loopVal (a ^ 2) ≠ 0)
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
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
  have := rung_apply' (k := k) (a ^ 2) hδ (a' := I 3) (b := I 1) (c := J {0, 2, 4})
    (f := (I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) (g := (J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) (A := J {0, 1, 2})
    (by omega) hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 2, 4} + I 1 - 2 * ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) = J {2, 3, 4} by omega] at this
  unfold net15jRung₀; exact this

/-- **The second rung on the fused pair `(I 3, 234)`** for all colours: `R₁ · V(I 3, 234; i) = Fc κ · V(014, I 0; d₀)`.
-/
theorem net15jRung₁_Vop' (hδ : loopVal (a ^ 2) ≠ 0)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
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
  have := rung_apply' (k := k) (a ^ 2) hδ (a' := J {0, 1, 4}) (b := J {2, 3, 4}) (c := J {1, 2, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (g := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) (A := I 3)
    (by omega) hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = I 0 by omega] at this
  unfold net15jRung₁; exact this

/-- **The fourth rung on the fused pair `(I 2, 123)`** for all colours: `R₃ · V(I 2, 123; i) = Fc κ · V(034, I 4; d₀)`.
-/
theorem net15jRung₃_Vop' (hδ : loopVal (a ^ 2) ≠ 0)
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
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
  have := rung_apply' (k := k) (a ^ 2) hδ (a' := J {0, 3, 4}) (b := J {1, 2, 3}) (c := J {0, 1, 3})
    (f := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) (g := (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) (A := I 2)
    (by omega) hd hq2 (by omega) (by omega) hib hia
    (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 1, 3} + J {1, 2, 3} - 2 * ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) = I 4 by omega] at this
  unfold net15jRung₃; exact this

/-- **The third rung on the fused pair `(014, I 0)`** for all colours: `R₂ · V(014, I 0; i) = Fc κ · V(I 2, 123; d₀)`.
-/
theorem net15jRung₂_Vop' (hδ : loopVal (a ^ 2) ≠ 0)
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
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
  have := rung_apply_mirror' (k := k) (a ^ 2) hδ (a := J {0, 1, 4}) (b := J {1, 3, 4}) (c := J {1, 2, 3})
    (f := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) (g := (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) (B := I 0) (by omega)
    hd hq2 (by omega) (by omega) hda hdf (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 1, 4} + J {1, 3, 4} - 2 * ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) = I 2 by omega] at this
  unfold net15jRung₂; exact this

/-- **The fifth rung on the fused pair `(034, I 4)`** for all colours: `R₄ · V(034, I 4; i) = Fc κ · V(I 1, 012; d₀)`.
-/
theorem net15jRung₄_Vop' (hδ : loopVal (a ^ 2) ≠ 0)
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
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
  have := rung_apply_mirror' (k := k) (a ^ 2) hδ (a := J {0, 3, 4}) (b := J {0, 2, 3}) (c := J {0, 1, 2})
    (f := (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) (g := (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) (B := I 4) (by omega)
    hd hq2 (by omega) (by omega) hda hdf (by omega) (by omega) hd₀ (by omega)
  rw [show J {0, 3, 4} + J {0, 2, 3} - 2 * ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) = I 1 by omega] at this
  unfold net15jRung₄; exact this

/-- **The 15j network on one fused channel** for all colours, away from roots of unity: `closedVal_net15j₅_channel`
without `1 ≤` on the colours of the rungs and rails. -/
theorem closedVal_net15j₅_channel' (hδ : loopVal (a ^ 2) ≠ 0) {M : ℕ}
    (hd : ∀ j, j ≤ M → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ M → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hM : J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} +
      J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4 + 2 ≤ M)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃) :
    closedVal (nestCap (a ^ 2) 0 (J {0, 1, 2} + I 1) * net15j₅Open a J I *
        (Vop (a ^ 2) (J {0, 1, 2}) (I 1) i * Wop (a ^ 2) (J {0, 1, 2}) (I 1) i) *
        nestCup (a ^ 2) 0 (J {0, 1, 2} + I 1) : Module.End k (ModelSpace k)) =
      net15jLadderCoef a J I i d₀ d₁ d₂ d₃ * (twistEig a (J {0, 1, 2}) (I 1) i)⁻¹ *
        kapRec (a ^ 2) (J {0, 1, 2}) (I 1) i * chebD (loopVal (a ^ 2)) (J {0, 1, 2} + I 1 - 2 * i) := by
  set q := a ^ 2 with hq
  have hdN : ∀ t, t < M + 1 → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  -- the ladder
  have hO : (net15j₅Open a J I : Module.End k (ModelSpace k)) =
      bundleX ((a : k)⁻¹) (eA a) 0 (I 1) (J {0, 1, 2}) * net15jRung₄ a J I * net15jRung₃ a J I *
        net15jRung₂ a J I * net15jRung₁ a J I * net15jRung₀ a J I := by
    rw [net15j₅Open_peel₀ a J I h3b h0b h1b h3t h0t h2b h4b hdN (by omega) (by omega),
      net15j₅Open₁_peel₁ a J I h3b h0b h0t h2b h4b hdN (by omega), net15j₅Open₂_peel₂ a J I h0t h2b h4b,
      net15j₅Open₃_peel₃ a J I h4b h2t, net15j₅Open₄_peel₄ a J I h1t h4t hdN (by omega), net15j₅Open₅_eq]
  -- the rungs on the channel
  have e0 := net15jRung₀_Vop' (k := k) a J I hδ h1b h3t (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) hi1 hiA c0 t0
  have e1 := net15jRung₁_Vop' (k := k) a J I hδ h3b h0b (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c0' c0 c1 t1
  have e2 := net15jRung₂_Vop' (k := k) a J I hδ h2b h0t (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c1 c1' c2 t2
  have e3 := net15jRung₃_Vop' (k := k) a J I hδ h4b h2t (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c2 c2' c3 t3
  have e4 := net15jRung₄_Vop' (k := k) a J I hδ h1t h4t (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c3 c3' hiA t4
  have et := twist_inv_Vop_sh (k := k) a 0 (m := J {0, 1, 2}) (b := I 1) (i := i) hiA hi1 hdN (by omega)
  rw [Lightlike.TemperleyLieb.sh_zero_left, Lightlike.TemperleyLieb.sh_zero_left] at et
  have hchain : (net15j₅Open a J I : Module.End k (ModelSpace k)) * Vop q (J {0, 1, 2}) (I 1) i =
      (net15jLadderCoef a J I i d₀ d₁ d₂ d₃ * (twistEig a (J {0, 1, 2}) (I 1) i)⁻¹) •
        Vop q (J {0, 1, 2}) (I 1) i := by
    rw [hO]
    simp only [mul_assoc]
    rw [e0, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, e1, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, e2, mul_smul_comm, mul_smul_comm, mul_smul_comm, e3,
      mul_smul_comm, mul_smul_comm, e4, mul_smul_comm, et]
    simp only [smul_smul]
    unfold net15jLadderCoef
    congr 1
    ring
  -- the theta
  have hκ := kapRec_ne (k := k) q i (J {0, 1, 2}) (I 1) hiA hi1 (fun j h1 h2 => hq2 j h1 (by omega))
  have hE := mtr_Eop (k := k) q hδ hiA hi1 (fun j hj => hd j (by omega)) (fun j h1 h2 => hq2 j h1 (by omega))
  have hVW : (Vop q (J {0, 1, 2}) (I 1) i * Wop q (J {0, 1, 2}) (I 1) i : Module.End k (ModelSpace k)) =
      kapRec q (J {0, 1, 2}) (I 1) i • Eop q (J {0, 1, 2}) (I 1) i := by
    unfold Eop; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
  rw [show nestCap q 0 (J {0, 1, 2} + I 1) * net15j₅Open a J I *
        (Vop q (J {0, 1, 2}) (I 1) i * Wop q (J {0, 1, 2}) (I 1) i) * nestCup q 0 (J {0, 1, 2} + I 1) =
      nestCap q 0 (J {0, 1, 2} + I 1) * (net15j₅Open a J I * Vop q (J {0, 1, 2}) (I 1) i *
        Wop q (J {0, 1, 2}) (I 1) i) * nestCup q 0 (J {0, 1, 2} + I 1) by simp only [mul_assoc],
    hchain, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, closedVal_smul, hVW, mul_smul_comm, smul_mul_assoc,
    closedVal_smul]
  unfold mtr at hE
  rw [hE]
  ring

end rungs

section root

open Complex Finset Filter Topology Lightlike.Pentagon

variable {r : ℕ} {θ₀ : ℝ}

/-- **A channel of the 15j network at a generic angle** in the Kauffman–Lins form, from the rung recoupling
(`closedVal_net15j₅_channel'`), for all colours, with `Fc = klCoef` and `Δ = (-1)^n [n+1]`. -/
theorem net15j₅Channel_generic' (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {θ : ℝ} {M : ℕ}
    (hM : 2 * (J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} + J
      {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4) + 6 ≤ M) (hd : ∀ t, t ≤ M → chebD (loopVal
        (qE
      θ)) t ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ M + 1 → ((qE θ : ℂˣ) : ℂ) ^ (2 * j) ≠ 1) (hδ : loopVal (qE θ) ≠ 0)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃) :
    net15j₅Channel J I i θ = net15jLadderKL (aHalf θ) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ) (J {0, 1, 2}) (I 1) i *
        deltaKL (qE θ) (J {0, 1, 2} + I 1 - 2 * i) := by
  have hq2' : ∀ j, 1 ≤ j → j ≤ M → (((aHalf θ ^ 2 : ℂˣ) : ℂ)) ^ (2 * j) ≠ 1 := fun j h1 h2 => by
    rw [aHalf_sq]; exact hq2 j h1 (by omega)
  have h := closedVal_net15j₅_channel' (k := ℂ) (aHalf θ) J I (by rw [aHalf_sq]; exact hδ) (M := M)
    (fun j hj => by rw [aHalf_sq]; exact hd j hj) hq2' (by omega) h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
              hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4
  rw [net15jLadderCoef_eq_KL (aHalf θ) J I hq2' hM h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hi1 hiA
    c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4] at h
  have hD : ((qE θ : ℂˣ) : ℂ) - ((qE θ : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
    intro h0
    have hq0 : ((qE θ : ℂˣ) : ℂ) ≠ 0 := (qE θ).ne_zero
    apply hq2 1 le_rfl (by omega)
    have : ((qE θ : ℂˣ) : ℂ) = ((qE θ : ℂˣ) : ℂ)⁻¹ := sub_eq_zero.mp h0
    rw [show 2 * 1 = 2 by rfl, pow_two]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ hq0
  rw [aHalf_sq, chebD_eq_qb _ hD] at h
  exact h

/-- **A channel of the 15j network at the root of unity**, for a colouring within the level whose ladder triads are
within the level, for all colours: `net15j₅Channel_root` with the identity at the generic angles
supplied by the rung recoupling. -/
theorem net15j₅Channel_root_of_level' {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃)
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1
      - 2 * i))
    (l2 : qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1
      - 2 * i))
    (l4 : qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i)) :
    net15j₅Channel J I i θ₀ = net15jLadderKL (aHalf θ₀) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ₀) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i *
        deltaKL (qE θ₀) (J {0, 1, 2} + I 1 - 2 * i) := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  refine net15j₅Channel_root hθ₀ hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t t0 t1 t2 t3 t4 l0 l1 l2 l3 l4
    (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t) hiA hi1 ?_
  filter_upwards [eventually_generic θ₀ (2 * (J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J
    {0, 3, 4} + J {1, 2, 3} + J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4) + 6)] with θ hG
  exact net15j₅Channel_generic' J I le_rfl hG.1 hG.2.1 hG.2.2 (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t)
    (tr q2b) (tr q2t) (tr q4b) (tr q4t) hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3'
    t0 t1 t2 t3 t4

/-- **A channel of the 15j network at `q = e^{-iπ/r}` in the closed form**: for a colouring within the level whose
ladder triads are within the level, for all colours, the channel term is the bubble coefficient times
the summand of `rotSum` (`Δ_x λ_x Π_t Tet_t / θ_t` on the rotated ladder). -/
theorem net15j₅Channel_root_tl' (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2)
    (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃)
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1
      - 2 * i))
    (l2 : qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1
      - 2 * i))
    (l4 : qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i)) :
    net15j₅Channel J I i (-(Real.pi / r)) = kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i *
      ((tlDelta r (J {0, 1, 2} + I 1 - 2 * i) : ℂ) * Rbr r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) *
        ((tlTet r (I 1) (J {0, 1, 2} + I 1 - 2 * i) (J {2, 3, 4}) (I 3) (J {0, 2, 4}) (J {0, 1, 2}) : ℂ) /
            (tlTheta r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) : ℂ) *
          ((tlTet r (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 0) (J {0, 1, 4}) (J {1, 2, 4}) (I 3) : ℂ) /
            (tlTheta r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 2) (J {1, 2, 3}) (J {1, 3, 4}) (I 0) : ℂ) /
            (tlTheta r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) (I 4) (J {0, 3, 4}) (J {0, 1, 3}) (I 2) : ℂ) /
            (tlTheta r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 1) (J {0, 1, 2}) (J {0, 2, 3}) (I 4) : ℂ) /
            (tlTheta r (I 1) (J {0, 1, 2}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)))) := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  rw [net15j₅Channel_root_of_level' hθ₀ hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
       hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4 l0 l1 l2 l3 l4,
    net15jLadderKL_root hθ₀ hr J I q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3'
    t0 t1 t2 t3 t4 l0 l1 l2 l3 l4,
    tetKL_root_tl (qAdm_perm_321 q1b) (qAdm_swap12 l1) (qAdm_perm_132 q3t) (qAdm_swap12 l0), thetaKL_root_tl
      (qAdm_swap12 l1), tetKL_root_tl (qAdm_swap12 q0b) (qAdm_swap12 l2) (q3b) (qAdm_swap12 l1), thetaKL_root_tl
      (qAdm_swap12 l2), tetKL_root_tl (q2b) (l3) (qAdm_swap12 q0t) (l2), thetaKL_root_tl (l3), tetKL_root_tl
      (qAdm_swap12 q4b) (qAdm_swap12 l4) (q2t) (qAdm_swap12 l3), thetaKL_root_tl (qAdm_swap12 l4), tetKL_root_tl (q1t)
      (qAdm_swap12 l0) (qAdm_swap12 q4t) (l4), thetaKL_root_tl (qAdm_swap12 l0),
    twistEig_inv_root hr hiA hi1, deltaKL_root_tl]
  ring

/-- **A channel within the level of every ladder triad at `q = e^{-iπ/r}`**, for all colours: divided by its bubble
coefficient it is the summand of the rotated ladder sum. -/
theorem net15j₅Channel_div_kapRec' (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2)
    (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1
      - 2 * i))
    (l2 : qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1
      - 2 * i))
    (l4 : qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)) :
    (kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i)⁻¹ * net15j₅Channel J I i (-(Real.pi / r)) =
      rotTerm r J I (J {0, 1, 2} + I 1 - 2 * i) := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have u0 := l0; have u1 := l1; have u2 := l2; have u3 := l3; have u4 := l4
  unfold qAdm Tri at u0 u1 u2 u3 u4
  have hκ : kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i ≠ 0 := by
    rw [kapRec_root hθ₀ hr hiA hi1 l0]
    exact div_ne_zero (thetaKL_root_ne' hθ₀ hr l0) (deltaKL_root_ne hθ₀ hr (by omega))
  rw [net15j₅Channel_root_tl' hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
    (d₀ := (J {2, 3, 4} + I 3 - (J {0, 1, 2} + I 1 - 2 * i)) / 2) (d₁ := (I 0 + J {0, 1, 4} - (J {0, 1, 2} + I 1 - 2 *
      i)) / 2)
    (d₂ := (I 2 + J {1, 2, 3} - (J {0, 1, 2} + I 1 - 2 * i)) / 2) (d₃ := (I 4 + J {0, 3, 4} - (J {0, 1, 2} + I 1 - 2 *
      i)) / 2) hi1 hiA
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    l0 (qAdm_swap12 l1) (qAdm_swap12 l2) l3 (qAdm_swap12 l4), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rfl

omit [CharZero k] in
/-- **The fusion of a pair with an empty leg**: when `a = 0` or `b = 0` there is one channel, `V_0 W_0 = Q(a, b)`, so
the rainbow closure of `X Q(a, b)` is the closure of `X V_0 W_0`, for any `X` and any `q` (no limit is taken). -/
theorem closedVal_Qab_zero_leg (q : kˣ) {a b : ℕ} (h0 : a = 0 ∨ b = 0)
    (hd : ∀ j, j < a + b → chebD (loopVal q) j ≠ 0) (X : Module.End k (ModelSpace k)) (r : ℕ) (hab : a + b ≤ r - 2) :
    closedVal (nestCap q 0 (a + b) * X * Qab q a b * nestCup q 0 (a + b)) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec q a b i)⁻¹ *
          closedVal (nestCap q 0 (a + b) * X * (Vop q a b i * Wop q a b i) * nestCup q 0 (a + b)) := by
  have hQ : (Qab q a b : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Qab
    rcases h0 with rfl | rfl
    · rw [jwAt_zero_len, one_mul, Nat.zero_add]
    · rw [jwAt_zero_len, mul_one, Nat.add_zero]
  have hW : (Wop q a b 0 : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Wop
    simp only [nestCap, Nat.mul_zero, Nat.sub_zero, mul_one, hQ]
    exact jwAt_idem q le_rfl hd
  have hVW : (Vop q a b 0 * Wop q a b 0 : Module.End k (ModelSpace k)) = Qab q a b := by
    rw [Vop_zero_arc q a b hd, hW, jwAt_idem q le_rfl hd, hQ]
  have hmin : min a b = 0 := by omega
  have hset : (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2) = {0} := by
    ext i
    simp only [hmin, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  rw [hset, Finset.sum_singleton, hVW]
  simp [kapRec]

/-- **The 15j network at the root of unity, fused at the level pair `(012, I 1)`**, for all colours:
`closedVal_net15j₅_root` without `1 ≤ 012`, `1 ≤ I 1`. -/
theorem closedVal_net15j₅_root' {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15j₅ (aHalf θ₀) J I : Module.End ℂ (ModelSpace ℂ)) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 2}) (I 1) + 1)).filter (fun i => J {0, 1, 2} + I 1 - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i)⁻¹ * closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) *
          net15j₅Open (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
            nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) := by
  by_cases hp : 1 ≤ J {0, 1, 2} ∧ 1 ≤ I 1
  · exact closedVal_net15j₅_root hθ₀ hr J I hJ hI hp.1 hp.2 h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hA := hJ {0, 1, 2}
  have h1 := hI 1
  have hdA : ∀ j, j < J {0, 1, 2} → chebD (loopVal (aHalf θ₀ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hd j (by omega)
  have hdI : ∀ j, j < I 1 → chebD (loopVal (aHalf θ₀ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hd j (by omega)
  have hmk := closedVal_net15j₅_eq_markov (k := ℂ) (aHalf θ₀) J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hdA hdI
  rw [aHalf_sq] at hmk
  rw [hmk]
  exact closedVal_Qab_zero_leg (qE θ₀) (by omega) (fun j hj => hd j (by omega)) _ r (by omega)

/-- **The 15j network fused at `(012, I 1)` at `q = e^{-iπ/r}` is the rotated ladder sum**, for all colours, given
that the channels with a ladder triad not admissible within the level vanish (`hzero`). -/
theorem closedVal_net15j₅_eq_rotSum_of' (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (hzero : ∀ i, i ≤ J {0, 1, 2} → i ≤ I 1 → qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) →
      (¬ qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2
        * i) ∨
        ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2
          * i)) →
      net15j₅Channel J I i (-(Real.pi / r)) = 0) :
    closedVal (net15j₅ (aHalf (-(Real.pi / r))) J I : Module.End ℂ (ModelSpace ℂ)) = rotSum r J I := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  rw [closedVal_net15j₅_root' hθ₀ hr J I hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t) (tr q2b)
    (tr q2t) (tr q4b) (tr q4t), rotSum_eq, ← sum_channels_eq_sum_colours]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_filter, mem_range] at hi
  have hiA : i ≤ J {0, 1, 2} := by have := min_le_left (J {0, 1, 2}) (I 1); omega
  have hi1 : i ≤ I 1 := by have := min_le_right (J {0, 1, 2}) (I 1); omega
  have l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) := by
    have := hJ {0, 1, 2}; have := hI 1
    unfold qAdm Tri; refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  change (kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i)⁻¹ * net15j₅Channel J I i (-(Real.pi / r)) = _
  by_cases hin : qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∧ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I
    1 - 2 * i) ∧
      qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∧ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)
  · obtain ⟨l1, l2, l3, l4⟩ := hin
    exact net15j₅Channel_div_kapRec' hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
         hi1 hiA l0 l1 l2 l3 l4
  · have hout : ¬ qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} +
    I 1 - 2 * i) ∨
        ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2
          * i) := by tauto
    rw [hzero i hiA hi1 l0 hout, mul_zero, rotTerm_eq_zero_of_not J I hout]

/-- **The 15j network fused at `(012, I 1)` at `q = e^{-iπ/r}` is the rotated ladder sum**, for every colouring within
the level whose ten vertex triads are admissible. -/
theorem closedVal_net15j₅_eq_rotSum' (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15j₅ (aHalf (-(Real.pi / r))) J I : Module.End ℂ (ModelSpace ℂ)) = rotSum r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  refine closedVal_net15j₅_eq_rotSum_of' hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
        fun i hiA hi1 l0 hout => ?_
  have hx : J {0, 1, 2} + I 1 - i ≤ r - 2 := by unfold qAdm Tri at l0; omega
  have hout' : ¬ qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i) := by
    simpa only [qAdm_comm12 r (I 3), qAdm_comm12 r (J {0, 1, 4}), qAdm_comm12 r (J {0, 3, 4})] using hout
  exact closedVal_net15j₅_root_term_eq_zero (Or.inr rfl) hr J I hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
    (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t) hiA hi1 hx hout'

/-- **The 15j network of the reversed colouring at `q = e^{-iπ/r}` is the Crane–Yetter vertex**: `closedVal (net15j
(qHalf r)⁻¹ (rev J) (rev I)) = cyVertexLoc r J I`, for every colouring within the level whose reversed colouring has its
ten vertex triads admissible. -/
theorem closedVal_net15j_rev_root' (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I)
    (hJ : ∀ s, revJ J s ≤ r - 2) (hI : ∀ m, revI I m ≤ r - 2)
    (q3b : qAdm r (revJ J {1, 2, 4}) (revJ J {0, 1, 4}) (revI I 3))
    (q0b : qAdm r (revJ J {1, 2, 4}) (revJ J {2, 3, 4}) (revI I 0))
    (q1b : qAdm r (revJ J {2, 3, 4}) (revJ J {0, 2, 4}) (revI I 1))
    (q3t : qAdm r (revJ J {0, 2, 4}) (revJ J {0, 1, 2}) (revI I 3))
    (q0t : qAdm r (revJ J {1, 2, 3}) (revJ J {1, 3, 4}) (revI I 0))
    (q1t : qAdm r (revJ J {0, 3, 4}) (revJ J {0, 2, 3}) (revI I 1))
    (q2b : qAdm r (revJ J {0, 1, 4}) (revJ J {1, 3, 4}) (revI I 2))
    (q2t : qAdm r (revJ J {0, 1, 3}) (revJ J {0, 3, 4}) (revI I 2))
    (q4b : qAdm r (revJ J {0, 1, 3}) (revJ J {1, 2, 3}) (revI I 4))
    (q4t : qAdm r (revJ J {0, 1, 2}) (revJ J {0, 2, 3}) (revI I 4)) :
    closedVal (net15j (aHalf (-(Real.pi / r))) (revJ J) (revI I) : Module.End ℂ
      (ModelSpace ℂ)) = cyVertexLoc r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  rw [closedVal_net15j_root_twist (revJ J) (revI I) (Or.inr rfl) hr hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
    (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t),
    closedVal_net15j₅_eq_rotSum' hr (revJ J) (revI I) hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
           ,
    rotSum_rev hr, ← cyPrefactor_eq_net15jTwist_rev r J I hT, cyVertexLoc_eq_cyPrefactor_mul_cySum]

end root

end Lightlike.TV
