import Lightlike.TuraevViro.Star33Cut01Gen
import Lightlike.TuraevViro.Star33Cut34InvFlipColours

/-!
# The host cut at `0̂` and `1̂` with a flipped and an inverted guest, over the tetrahedron colours

The host cut at `0̂` and `1̂` with a flipped guest in `0̂` and an inverted guest in `1̂`
(`closedVal_net15jCut01_glue_root_star_gen`), with its double channel sums written as sums over the common colours
(`sum_glue_channels`), the bubble coefficients over the quantum dimension as the weights of the glued tetrahedra
(`glue_weight_root`) and the host closed with the two channels (`net15jCut01_dumbbells`), is the sum over the colours
`e` of `1̂` and `e'` of `0̂` admissible with their faces, of the two weights, the two guests and the host `net15j` with
`I 1 = e`, `I 0 = e'` (`closedVal_net15jCut01_glue_root_star_colours_gen`), for every leg colour, at a root of unity of
level `r ≥ 3`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

set_option maxHeartbeats 800000 in
/-- **The host cut at `0̂` and `1̂` with a flipped and an inverted guest, over the tetrahedron colours, for every leg
colour.** -/
theorem closedVal_net15jCut01_glue_root_star_colours_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I)
    (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2) (hI' : ∀ m, I' m ≤ r - 2)
    (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 2, 4} = J {1, 2, 4}) (e₂ : J' {2, 3, 4} = J {2, 3, 4})
    (e₃ : J' {0, 2, 3} = J {1, 2, 3}) (e₄ : J' {0, 3, 4} = J {1, 3, 4})
    (J'' : Finset (Fin 5) → ℕ) (I'' : Fin 5 → ℕ) (hJ'' : ∀ s, J'' s ≤ r - 2) (hI'' : ∀ m, I'' m ≤ r - 2)
    (hT'' : Net15jAdmissible J'' I'') (f₁ : J'' {2, 3, 4} = J {2, 3, 4}) (f₂ : J'' {0, 2, 4} = J {0, 2, 4})
    (f₃ : J'' {0, 3, 4} = J {0, 3, 4}) (f₄ : J'' {0, 2, 3} = J {0, 2, 3}) :
    closedVal (net15jCut01 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) *
          (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
            reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) *
          Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))
        (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂ))⁻¹ J'' I'' *
          Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ e ∈ Finset.range (r - 1),
        if qAdm r (J {2, 3, 4}) (J {0, 2, 4}) e ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) e then
          deltaKL (qE θ₀) e / (thetaKL (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) e *
            thetaKL (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) e) *
            closedVal (net15j (aHalf θ₀)⁻¹ J'' (Function.update I'' 1 e) : Module.End ℂ (ModelSpace ℂ)) *
          ∑ e' ∈ Finset.range (r - 1),
            if qAdm r (J {1, 2, 4}) (J {2, 3, 4}) e' ∧ qAdm r (J {1, 2, 3}) (J {1, 3, 4}) e' then
              deltaKL (qE θ₀) e' / (thetaKL (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) e' *
                thetaKL (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) e') *
                closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 e') : Module.End ℂ (ModelSpace ℂ)) *
                closedVal (net15j (aHalf θ₀) J (Function.update (Function.update I 0 e') 1 e) :
                  Module.End ℂ (ModelSpace ℂ))
            else 0
        else 0 := by
  have hr : 2 ≤ r := by omega
  have h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3) := hT.2.2.2.2.2.2.1
  rw [closedVal_net15jCut01_glue_root_star_gen hθ₀ hr3 J I hJ hI hT J' I' hJ' hI' hT' e₁ e₂ e₃ e₄
    J'' I'' hJ'' hI'' hT'' f₁ f₂ f₃ f₄, sum_glue_channels hr]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · have hab := h.1; have hcd := h.2
    have hab' := hab
    unfold qAdm Lightlike.Pentagon.Tri at hab'
    rw [show J {2, 3, 4} + J {0, 2, 4} - 2 * ((J {2, 3, 4} + J {0, 2, 4} - e) / 2) = e by omega,
      sum_glue_channels hr, glue_weight_root hθ₀ hr hab hcd]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun e' _ => ?_)
    split_ifs with h'
    · have hab2 := h'.1
      have hcd2 := h'.2
      unfold qAdm Lightlike.Pentagon.Tri at hab2 hcd2
      have hc := net15jCut01_dumbbells (k := ℂ) (aHalf θ₀) J I h3t (e₀ := e') (e₁ := e)
        (by unfold IsTriad; omega)
      rw [aHalf_sq] at hc
      rw [show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - e') / 2) = e' by omega,
        glue_weight_root hθ₀ hr h'.1 h'.2, hc, mul_assoc]
    · rfl
  · rfl

end Lightlike.TV
