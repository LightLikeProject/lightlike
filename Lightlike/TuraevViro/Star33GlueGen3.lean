import Lightlike.TuraevViro.Star33GlueGen
import Lightlike.TuraevViro.Star33GlueGen2
import Lightlike.TuraevViro.Star33Cut34InvFlipColours

/-!
# The host cut at `3̂` and `4̂` with an inverted and a flipped guest, for every leg colour

`closedVal_net15jCut34_glue2_invflip` and its form over the tetrahedron colours assumed the legs of both slots
coloured at least `1`. With the gluing in both slots and the Schur coefficients of the guests for every leg colour
(`closedVal_net15jCut34_glue2_gen`, `schurCoef_midX3Q_inv_gen`, `schurCoef_flip_midX3_gen`) they hold for every leg
colour, at a root of unity of level `r ≥ 3` (`closedVal_net15jCut34_glue2_invflip_gen`,
`closedVal_net15jCut34_glue2_invflip_colours_gen`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

set_option maxHeartbeats 400000 in
/-- **The host cut at `3̂` and `4̂` with an inverted and a flipped guest, for every leg colour**: the host cut at `3̂` and `4̂` with the guest `J_B, I_B` (crossings
inverted, legs of the slot) between the projectors of the slot of `3̂` and the guest `J_C, I_C` (flipped, legs reversed)
between those of the slot of `4̂` is the double sum over the matching channels of both slots of the bubble
coefficients, the inverted guest `net15j a⁻¹ J_B` and the guest `net15j a J_C` with the channel colours over the
quantum dimensions, and the host `net15j a J` with `I 3`, `I 4` the channel colours. -/
theorem closedVal_net15jCut34_glue2_invflip_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I)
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
  have hr : 2 ≤ r := by omega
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
  rw [closedVal_net15jCut34_glue2_gen hθ₀ hr3 J I hJ hI hT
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
    have hs := schurCoef_midX3Q_inv_gen (k := ℂ) (aHalf θ₀) JB IB hTB (i := i)
      (by rw [b₁, b₂, b₃, b₄]; unfold IsTriad; omega) (by rw [b₁, b₂]; unfold IsTriad; omega)
      (by rw [b₁, b₂]; omega)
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
      rw [schurCoef_flip_midX3_gen hθ₀ hr J hJ JC IC hJC hIC hTC c₁ c₂ c₃ c₄ hia' hib' hjc' hjd'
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

set_option maxHeartbeats 400000 in
/-- **The host cut at `3̂` and `4̂` with an inverted and a flipped guest, over the tetrahedron colours, for every leg
colour**: the closed
glued host is the sum over the colours `e` of `3̂` and `e'` of `4̂` admissible within the level with the faces of their slots, of the weights
`Δ_e / (θ θ')` of the two glued tetrahedra, the inverted guest `net15j a⁻¹ J_B` and the flipped guest `net15j a J_C`
with those colours, and the host `net15j a J` with `I 3 = e`, `I 4 = e'`. -/
theorem closedVal_net15jCut34_glue2_invflip_colours_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I)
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
  have hr : 2 ≤ r := by omega
  rw [closedVal_net15jCut34_glue2_invflip_gen hθ₀ hr3 J I hJ hI hT JB IB hJB hIB hTB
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
