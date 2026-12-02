import Lightlike.TuraevViro.Star33Cut34InvFlip
import Lightlike.TuraevViro.Star33ChannelSum
import Lightlike.TuraevViro.LadderCoefRoot
import Lightlike.TuraevViro.KLContinuityRoot

/-!
# The host cut at `3̂` and `4̂` with an inverted and a flipped guest, over the tetrahedron colours

At a root of unity the bubble coefficient of a channel is a theta net over the quantum dimension (`kapRec_root`), and
the quantum dimension of the model is the loop value `Δ` (`chebD_root_eq_deltaKL`). So in a gluing the two bubble
coefficients of a matching channel of colour `e`, over the quantum dimension, are `Δ_e / (θ θ')`, the weight of the
glued tetrahedron (`glue_weight_root`). With the double channel sums of a gluing as sums over the common colours
(`sum_glue_channels`), the host cut at `3̂` and `4̂` with an inverted and a flipped guest
(`closedVal_net15jCut34_glue2_invflip`) is the sum over the colours `e` of `3̂` and `e'` of `4̂` admissible with their
faces, of the two tetrahedron weights, the two guests and the host with those colours
(`closedVal_net15jCut34_glue2_invflip_colours`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- At a root of unity the quantum dimension of the model is the loop value `Δ_n = (-1)^n [n+1]`. -/
theorem chebD_root_eq_deltaKL (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (n : ℕ) :
    chebD (loopVal (qE θ₀)) n = deltaKL (qE θ₀) n := by
  have hs := hθ₀.sin_ne hr (n := 1) one_pos (by omega)
  rw [Nat.cast_one, one_mul] at hs
  rw [chebD_eq_qb _ (qE_sub_inv_ne_zero hs)]
  rfl

/-- **The weight of a glued tetrahedron**: the two bubble coefficients of a matching channel of colour `e` over the
quantum dimension are `Δ_e / (θ(c, d, e) θ(a, b, e))`. -/
theorem glue_weight_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c d e : ℕ} (hab : qAdm r a b e)
    (hcd : qAdm r c d e) (G : ℂ) :
    (kapRec (qE θ₀) c d ((c + d - e) / 2))⁻¹ * (kapRec (qE θ₀) a b ((a + b - e) / 2))⁻¹ *
        (G / chebD (loopVal (qE θ₀)) e) =
      deltaKL (qE θ₀) e / (thetaKL (qE θ₀) c d e * thetaKL (qE θ₀) a b e) * G := by
  have hab' := hab; have hcd' := hcd
  unfold qAdm Lightlike.Pentagon.Tri at hab' hcd'
  have k1 : kapRec (qE θ₀) c d ((c + d - e) / 2) = thetaKL (qE θ₀) c d e / deltaKL (qE θ₀) e := by
    have h := kapRec_root hθ₀ hr (i := (c + d - e) / 2) (a := c) (b := d) (by omega) (by omega)
      (by rwa [show c + d - 2 * ((c + d - e) / 2) = e by omega])
    rwa [show c + d - 2 * ((c + d - e) / 2) = e by omega] at h
  have k2 : kapRec (qE θ₀) a b ((a + b - e) / 2) = thetaKL (qE θ₀) a b e / deltaKL (qE θ₀) e := by
    have h := kapRec_root hθ₀ hr (i := (a + b - e) / 2) (a := a) (b := b) (by omega) (by omega)
      (by rwa [show a + b - 2 * ((a + b - e) / 2) = e by omega])
    rwa [show a + b - 2 * ((a + b - e) / 2) = e by omega] at h
  have hΔ : deltaKL (qE θ₀) e ≠ 0 := deltaKL_root_ne hθ₀ hr (by omega)
  have hθ1 : thetaKL (qE θ₀) c d e ≠ 0 := thetaKL_root_ne' hθ₀ hr hcd
  have hθ2 : thetaKL (qE θ₀) a b e ≠ 0 := thetaKL_root_ne' hθ₀ hr hab
  rw [k1, k2, chebD_root_eq_deltaKL hθ₀ hr]
  field_simp

set_option maxHeartbeats 400000 in
/-- **The host cut at `3̂` and `4̂` with an inverted and a flipped guest, over the tetrahedron colours**: the closed
glued host is the sum over the colours `e` of `3̂` and `e'` of `4̂` admissible within the level with the faces of their slots, of the weights
`Δ_e / (θ θ')` of the two glued tetrahedra, the inverted guest `net15j a⁻¹ J_B` and the flipped guest `net15j a J_C`
with those colours, and the host `net15j a J` with `I 3 = e`, `I 4 = e'`. -/
theorem closedVal_net15jCut34_glue2_invflip_colours (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (h124 : 1 ≤ J {1, 2, 4}) (h014 : 1 ≤ J {0, 1, 4}) (h024 : 1 ≤ J {0, 2, 4})
    (h012 : 1 ≤ J {0, 1, 2}) (h013 : 1 ≤ J {0, 1, 3}) (h123 : 1 ≤ J {1, 2, 3}) (h023 : 1 ≤ J {0, 2, 3})
    (JB : Finset (Fin 5) → ℕ) (IB : Fin 5 → ℕ) (hJB : ∀ s, JB s ≤ r - 2) (hIB : ∀ m, IB m ≤ r - 2)
    (hTB : Net15jAdmissible JB IB) (b₁ : JB {1, 2, 4} = J {1, 2, 4}) (b₂ : JB {0, 1, 4} = J {0, 1, 4})
    (b₃ : JB {0, 2, 4} = J {0, 2, 4}) (b₄ : JB {0, 1, 2} = J {0, 1, 2})
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (hJC : ∀ s, JC s ≤ r - 2) (hIC : ∀ m, IC m ≤ r - 2)
    (hTC : Net15jAdmissible JC IC) (c₁ : JC {0, 1, 4} = J {0, 1, 3}) (c₂ : JC {1, 2, 4} = J {1, 2, 3})
    (c₃ : JC {0, 1, 2} = J {0, 1, 2}) (c₄ : JC {0, 2, 4} = J {0, 2, 3}) :
    closedVal (net15jCut34 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) * midX3Q (aHalf θ₀) ((aHalf θ₀ : ℂ))⁻¹ JB IB *
          Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))
        (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) *
          (reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ₀) JC IC *
            reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) *
          Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ e ∈ Finset.range (r - 1),
        if qAdm r (J {1, 2, 4}) (J {0, 1, 4}) e ∧ qAdm r (J {0, 2, 4}) (J {0, 1, 2}) e then
          deltaKL (qE θ₀) e / (thetaKL (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) e *
            thetaKL (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) e) *
            closedVal (net15j (aHalf θ₀)⁻¹ JB (Function.update IB 3 e) : Module.End ℂ (ModelSpace ℂ)) *
          ∑ e' ∈ Finset.range (r - 1),
            if qAdm r (J {0, 1, 3}) (J {1, 2, 3}) e' ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) e' then
              deltaKL (qE θ₀) e' / (thetaKL (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) e' *
                thetaKL (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) e') *
                closedVal (net15j (aHalf θ₀) JC (Function.update IC 3 e') : Module.End ℂ (ModelSpace ℂ)) *
                closedVal (net15j (aHalf θ₀) J (Function.update (Function.update I 4 e') 3 e) :
                  Module.End ℂ (ModelSpace ℂ))
            else 0
        else 0 := by
  rw [closedVal_net15jCut34_glue2_invflip hθ₀ hr J I hJ hI hT h124 h014 h024 h012 h013 h123 h023 JB IB hJB hIB hTB
    b₁ b₂ b₃ b₄ JC IC hJC hIC hTC c₁ c₂ c₃ c₄, sum_glue_channels hr]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · have hab := h.1; have hcd := h.2
    have hab' := hab
    unfold qAdm Lightlike.Pentagon.Tri at hab'
    rw [show J {1, 2, 4} + J {0, 1, 4} - 2 * ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) = e by omega,
      sum_glue_channels hr, glue_weight_root hθ₀ hr hab hcd]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun e' _ => ?_)
    split_ifs with h'
    · have hab2 := h'.1
      unfold qAdm Lightlike.Pentagon.Tri at hab2
      rw [show J {0, 1, 3} + J {1, 2, 3} - 2 * ((J {0, 1, 3} + J {1, 2, 3} - e') / 2) = e' by omega,
        glue_weight_root hθ₀ hr h'.1 h'.2, mul_assoc]
    · rfl
  · rfl

end Lightlike.TV
