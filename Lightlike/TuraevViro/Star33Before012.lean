import Lightlike.TuraevViro.Star33Glue01245
import Lightlike.TuraevViro.Star33GlueCut3Inv
import Lightlike.TuraevViro.Star33Flip0124

/-!
# The glued host `01245` before the 3-3 move around `012`

Before the move the host `01245` carries the 4-simplices `01235` at its tetrahedron `3̂ = 0125` and `01234` at
`4̂ = 0124`. By the orientation statuses and leg orders of the two slots, the guest `01235` enters with all its
crossings inverted and its legs in the order of the slot (`midX3Q a a⁻¹`), and the guest `01234` flipped (its band
operator between the reversals of its legs, `reflectOp · midX3 · reflectOp`), since its leg pairs are reversed against
the slot. The Schur coefficients of the two guests are their closed networks with the channel colour over the quantum
dimension: the inverted one is `net15j a⁻¹` (`schurCoef_midX3Q_inv`), the flipped one `net15j a`
(`schurCoef_flip_midX3`). With the two-slot gluing (`closedVal_net15jCut34_glue2`) and the exact closure of the host
(`net15jCut34_Vop_mul_Wop`), the closed glued host is the double sum over the channels of both slots of the bubble
coefficients, the two guests over the quantum dimensions, and the host `net15j` with the two channel colours
(`closedVal_net15jCut34_glue2_before`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- **The Schur coefficient of the flipped band operator of the cut of `3̂`** in a channel `i` that matches a channel `j`
of the other legs is the 15j network with `I 3 = 013 + 123 - 2i` over the quantum dimension, for a guest whose legs
are those of the slot of `4̂` reversed. -/
theorem schurCoef_flip_midX3 (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 1, 4} = J {0, 1, 3})
    (e₂ : J' {1, 2, 4} = J {1, 2, 3}) (e₃ : J' {0, 1, 2} = J {0, 1, 2}) (e₄ : J' {0, 2, 4} = J {0, 2, 3})
    (hc : 1 ≤ J {0, 1, 2}) (hd' : 1 ≤ J {0, 2, 3}) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) {i j : ℕ}
    (hia : i ≤ J {0, 1, 3}) (hib : i ≤ J {1, 2, 3}) (hjc : j ≤ J {0, 1, 2}) (hjd : j ≤ J {0, 2, 3})
    (hi : J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2)
    (hch : J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j) :
    schurCoef (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) (J {0, 1, 2}) (J {0, 2, 3})
        (reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ₀) J' I' *
          reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) i =
      closedVal (net15j (aHalf θ₀) J' (Function.update I' 3 (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) :
          Module.End ℂ (ModelSpace ℂ)) /
        chebD (loopVal (qE θ₀)) (J {0, 1, 3} + J {1, 2, 3} - 2 * i) := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hXc0 : ∀ w, EntryCont (J {1, 2, 3} + J {0, 1, 3} + w) (J {0, 2, 3} + J {0, 1, 2} + w)
      (fun θ => (midX3 (aHalf θ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX3 J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hM : ∀ θ, IsTLWord (qE θ) (J {1, 2, 3} + J {0, 1, 3}) (J {0, 2, 3} + J {0, 1, 2})
      (midX3 (aHalf θ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX3 (k := ℂ) (aHalf θ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hj' : (J {0, 1, 2} + J {0, 2, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j := by omega
  have hJa := hJ {0, 1, 3}; have hJb := hJ {1, 2, 3}; have hJc := hJ {0, 1, 2}; have hJd := hJ {0, 2, 3}
  unfold schurCoef
  have hf := mtr_flip_root hθ₀ hr (a := J {1, 2, 3}) (b := J {0, 1, 3}) (c := J {0, 2, 3}) (d := J {0, 1, 2})
    (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hM hXc0
  rw [show J {1, 2, 3} + J {0, 1, 3} - 2 * i = J {0, 1, 3} + J {1, 2, 3} - 2 * i by ring_nf] at hf
  rw [hj', hf, ← aHalf_sq θ₀]
  have hm := mtr_midX3 (k := ℂ) (aHalf θ₀) J' I' hT' (J {0, 1, 3} + J {1, 2, 3} - 2 * i)
    (by rw [e₄, e₃]; unfold IsTriad; omega) (by rw [e₂, e₁]; unfold IsTriad; omega) (by rw [e₄, e₃]; omega)
    (by rw [e₂, e₁]; omega)
  rw [e₁, e₂, e₃, e₄,
    show (J {0, 2, 3} + J {0, 1, 2} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j by omega,
    show (J {1, 2, 3} + J {0, 1, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = i by omega] at hm
  rw [hm]

set_option maxHeartbeats 400000 in
/-- **The glued host `01245` before the move**: the host cut at `3̂` and `4̂` with the guest `J_B, I_B` (crossings
inverted, legs of the slot) between the projectors of the slot of `3̂` and the guest `J_C, I_C` (flipped, legs reversed)
between those of the slot of `4̂` is the double sum over the matching channels of both slots of the bubble
coefficients, the inverted guest `net15j a⁻¹ J_B` and the guest `net15j a J_C` with the channel colours over the
quantum dimensions, and the host `net15j a J` with `I 3`, `I 4` the channel colours. -/
theorem closedVal_net15jCut34_glue2_before (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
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
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter
          (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
          if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
            (kapRec (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ *
              (closedVal (net15j (aHalf θ₀)⁻¹ JB (Function.update IB 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) :
                  Module.End ℂ (ModelSpace ℂ)) /
                chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) *
              ∑ i' ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
                  (fun i' => J {0, 1, 3} + J {1, 2, 3} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
                  (fun j' => J {0, 1, 2} + J {0, 2, 3} - j' ≤ r - 2),
                  if J {0, 1, 3} + J {1, 2, 3} - 2 * i' = J {0, 1, 2} + J {0, 2, 3} - 2 * j' then
                    (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i')⁻¹ *
                      (closedVal (net15j (aHalf θ₀) JC
                          (Function.update IC 3 (J {0, 1, 3} + J {1, 2, 3} - 2 * i')) :
                          Module.End ℂ (ModelSpace ℂ)) /
                        chebD (loopVal (qE θ₀)) (J {0, 1, 3} + J {1, 2, 3} - 2 * i')) *
                      closedVal (net15j (aHalf θ₀) J (Function.update (Function.update I 4
                        (J {0, 1, 3} + J {1, 2, 3} - 2 * i')) 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) :
                        Module.End ℂ (ModelSpace ℂ))
                  else 0
          else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJBr : ∀ s, JB s ≤ r - 1 := fun s => (hJB s).trans (by omega)
  have hIBr : ∀ m, IB m ≤ r - 1 := fun m => (hIB m).trans (by omega)
  have hJCr : ∀ s, JC s ≤ r - 1 := fun s => (hJC s).trans (by omega)
  have hICr : ∀ m, IC m ≤ r - 1 := fun m => (hIC m).trans (by omega)
  -- the inverted guest in the slot of `3̂`
  have hXB : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2})
      (midX3Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ JB IB) := by
    intro θ
    have hM := isTLWord_midX3Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂ))⁻¹ JB IB hTB
    rwa [b₁, b₂, b₃, b₄, aHalf_sq] at hM
  have hXBc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w)
      (fun θ => (midX3Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ JB IB : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX3Q_inv JB IB hTB hJBr hIBr hd w).cast_counts (by rw [b₁, b₂]) (by rw [b₃, b₄])
  -- the flipped guest in the slot of `4̂`
  have hXc0 : ∀ w, EntryCont (J {1, 2, 3} + J {0, 1, 3} + w) (J {0, 2, 3} + J {0, 1, 2} + w)
      (fun θ => (midX3 (aHalf θ) JC IC : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX3 JC IC hTC hJCr hICr hd w).cast_counts (by rw [c₂, c₁]) (by rw [c₄, c₃])
  have hM : ∀ θ, IsTLWord (qE θ) (J {1, 2, 3} + J {0, 1, 3}) (J {0, 2, 3} + J {0, 1, 2})
      (midX3 (aHalf θ) JC IC : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX3 (k := ℂ) (aHalf θ) JC IC hTC
    rwa [c₁, c₂, c₃, c₄, aHalf_sq] at h
  have hXC : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3})
      (reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) JC IC *
        reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) := fun θ =>
    ((hM θ).cast_counts (n' := J {0, 1, 3} + J {1, 2, 3}) (m' := J {0, 1, 2} + J {0, 2, 3}) (by ring)
      (by ring)).reflect
  have hXCc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w)
      (fun θ => reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) JC IC *
        reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul ((hXc0 w).cast_counts (n' := J {0, 1, 3} + J {1, 2, 3} + w)
      (m' := J {0, 1, 2} + J {0, 2, 3} + w) (by ring) (by ring))).mul (entryCont_reflectOp _ w θ₀)
  rw [closedVal_net15jCut34_glue2 hθ₀ hr J I hJ hI hT h124 h014 h024 h012 h013 h123 h023
    (X := fun θ => midX3Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ JB IB)
    (Y := fun θ => reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) JC IC *
      reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) hXB hXBc hXC hXCc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {0, 1, 4}); omega
    have hib : i ≤ J {0, 1, 4} := by have := min_le_right (J {1, 2, 4}) (J {0, 1, 4}); omega
    have hjc : j ≤ J {0, 2, 4} := by have := min_le_left (J {0, 2, 4}) (J {0, 1, 2}); omega
    have hjd : j ≤ J {0, 1, 2} := by have := min_le_right (J {0, 2, 4}) (J {0, 1, 2}); omega
    have hs := schurCoef_midX3Q_inv (k := ℂ) (aHalf θ₀) JB IB hTB (i := i)
      (by rw [b₁, b₂, b₃, b₄]; unfold IsTriad; omega) (by rw [b₁, b₂]; unfold IsTriad; omega)
      (by rw [b₃, b₄]; omega) (by rw [b₁, b₂]; omega) (by rw [b₁, b₂]; omega)
    rw [b₁, b₂, b₃, b₄, aHalf_sq] at hs
    rw [hs]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j' hj' => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi' hj'
    split_ifs with hch'
    · have hia' : i' ≤ J {0, 1, 3} := by have := min_le_left (J {0, 1, 3}) (J {1, 2, 3}); omega
      have hib' : i' ≤ J {1, 2, 3} := by have := min_le_right (J {0, 1, 3}) (J {1, 2, 3}); omega
      have hjc' : j' ≤ J {0, 1, 2} := by have := min_le_left (J {0, 1, 2}) (J {0, 2, 3}); omega
      have hjd' : j' ≤ J {0, 2, 3} := by have := min_le_right (J {0, 1, 2}) (J {0, 2, 3}); omega
      rw [schurCoef_flip_midX3 hθ₀ hr J hJ JC IC hJC hIC hTC c₁ c₂ c₃ c₄ h012 h023 h013 h123 hia' hib' hjc' hjd'
        hi'.2 hch']
      refine congrArg (HMul.hMul _) ?_
      obtain ⟨_, t2, _, _, _, _, _, _, _, _⟩ := hT
      have hc := net15jCut34_Vop_mul_Wop (k := ℂ) (aHalf θ₀) J I (J {1, 2, 4} + J {0, 1, 4} - 2 * i)
        (J {0, 1, 3} + J {1, 2, 3} - 2 * i') (by unfold IsTriad; omega) t2
      rw [aHalf_sq,
        show (J {0, 2, 4} + J {0, 1, 2} - (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) / 2 = j by omega,
        show (J {1, 2, 4} + J {0, 1, 4} - (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) / 2 = i by omega,
        show (J {0, 1, 2} + J {0, 2, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i')) / 2 = j' by omega,
        show (J {0, 1, 3} + J {1, 2, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i')) / 2 = i' by omega] at hc
      exact congrArg closedVal hc
    · rfl
  · rfl

end Lightlike.TV
