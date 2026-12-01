import Lightlike.TuraevViro.CraneYetterNet15jRungsMirror
import Lightlike.TemperleyLieb.WeightedTrace

/-!
# The 15j network on one fused channel

On the fused channel `x = 012 + I 1 - 2 i` of the level pair `(012, I 1)`, the opened 15j network is the ladder
`X⁻ · R₄ ⋯ R₀` (`net15j₅Open_peel₀`, …, `net15j₅Open₅_eq`); each rung keeps the channel and contributes a recoupling
coefficient (`net15jRung₀_Vop`, …, `net15jRung₄_Vop`), the closure crossing contributes the inverse twist
(`twist_inv_Vop_sh`), and the closed channel is the theta value `κ_i Δ_x` (`mtr_Eop`):

`closedVal (N* · net15j₅Open · V_i W_i · N) = (∏ Fc κ) · λ⁻¹ · κ_i · Δ_x` (`closedVal_net15j₅_channel`).

This holds away from roots of unity (Δ_j ≠ 0 and q^{2j} ≠ 1 up to a bound `M` on the colours).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] [CharZero k]

section channel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The product of the five rung coefficients of the ladder on the channel indices `(i, d₀, d₁, d₂, d₃)`. -/
noncomputable def net15jLadderCoef (i d₀ d₁ d₂ d₃ : ℕ) : k :=
  let q := a ^ 2
  (Fc q (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀
      ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i *
    kapRec q (J {0, 2, 4}) (I 1) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2)) *
  (Fc q (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₁
      ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) d₀ *
    kapRec q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
  (Fc q (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₂
      ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) d₁ *
    kapRec q (J {0, 1, 4}) (J {1, 3, 4}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)) *
  (Fc q (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₃
      ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) d₂ *
    kapRec q (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) *
  (Fc q (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) i
      ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) d₃ *
    kapRec q (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2))

/-- **The 15j network on one fused channel**, away from roots of unity. -/
theorem closedVal_net15j₅_channel (hδ : loopVal (a ^ 2) ≠ 0) {M : ℕ}
    (hd : ∀ j, j ≤ M → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ M → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hM : J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} +
      J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4 + 2 ≤ M)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (p0 : 1 ≤ I 1) (p1 : 1 ≤ J {0, 2, 4}) (p2 : 1 ≤ J {2, 3, 4}) (p3 : 1 ≤ J {1, 2, 4}) (p4 : 1 ≤ J {0, 1, 4})
    (p5 : 1 ≤ J {1, 3, 4}) (p6 : 1 ≤ J {1, 2, 3}) (p7 : 1 ≤ J {0, 1, 3}) (p8 : 1 ≤ J {0, 3, 4})
    (p9 : 1 ≤ J {0, 2, 3})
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
  have e0 := net15jRung₀_Vop (k := k) a J I hδ h1b h3t p0 p1 (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) hi1 hiA c0 t0
  have e1 := net15jRung₁_Vop (k := k) a J I hδ h3b h0b p2 p3 (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c0' c0 c1 t1
  have e2 := net15jRung₂_Vop (k := k) a J I hδ h2b h0t p4 p5 (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c1 c1' c2 t2
  have e3 := net15jRung₃_Vop (k := k) a J I hδ h4b h2t p6 p7 (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) c2 c2' c3 t3
  have e4 := net15jRung₄_Vop (k := k) a J I hδ h1t h4t p8 p9 (fun j hj => hd j (by omega))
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

end channel

end Lightlike.TV
