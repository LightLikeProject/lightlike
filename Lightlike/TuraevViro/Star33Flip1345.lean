import Lightlike.TuraevViro.Star33Flip0124
import Lightlike.TuraevViro.Star33MidX1Q
import Lightlike.TuraevViro.Star33MidX1QCont
import Lightlike.TuraevViro.Star33GlueCut1Inv
import Lightlike.TuraevViro.Star33Cut0Root

/-!
# The gluing of `01345` and `12345` along `1345`, the guest flipped

The tetrahedron `1345` is the slot `0̂` of the host `01345` (legs `(124, 234) → (123, 134)`, local) and the slot `1̂` of
the guest `12345` (legs `(234, 024) → (034, 023)`, local): both leg pairs are reversed against the host. The two
4-simplices have the same orientation status, so the guest enters flipped (`reflectOp` on both sides: the left-right
mirror with the crossings kept, a rotation by `π` in space), not crossed. The flip keeps the trace in every channel
(`mtr_flip_root`), so the Schur coefficient of the flipped band operator `midX1Q` of `12345` is the 15j network of
`12345` over the quantum dimension (`schurCoef_midX1Q_self`), with no twist
(`closedVal_net15jCut0_glue_root_flip1345`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **Gluing `01345` and `12345` along `1345` at the root of unity, the guest flipped.** The host `net15jCut0` is in
the labels `J, I` of `01345` (slot `0̂`: lower legs `(124, 234)`, upper legs `(123, 134)`, local), the guest in the labels
`J', I'` of `12345`, cut at its `1̂` (`midX1Q` with crossing coefficient `a`, lower legs `(234, 024)`, upper legs
`(034, 023)`) and flipped (`reflectOp` on both sides), with the shared faces identified (`e₁`–`e₄`). The closed glued
network is the channel sum of the host closed with `V_j W_i`, weighted by `κ_j⁻¹ κ_i⁻¹` and by the 15j network of
`12345` with the colour of the channel on the shared tetrahedron, over its quantum dimension: no twist phase.
Checked numerically before the proof: the flipped coefficient is that network to `2·10⁻¹⁴`, while the guest crossed
instead of flipped is off by `0.31`–`1.98`. -/
theorem closedVal_net15jCut0_glue_root_flip1345 {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {2, 3, 4}) (hc : 1 ≤ J {1, 2, 3})
    (hd' : 1 ≤ J {1, 3, 4}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (e₁ : J' {0, 2, 4} = J {1, 2, 4}) (e₂ : J' {2, 3, 4} = J {2, 3, 4}) (e₃ : J' {0, 2, 3} = J {1, 2, 3})
    (e₄ : J' {0, 3, 4} = J {1, 3, 4}) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) *
      (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) *
      Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
          (fun j => J {1, 2, 3} + J {1, 3, 4} - j ≤ r - 2),
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ *
            (closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) :
                Module.End ℂ (ModelSpace ℂ)) /
              chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) *
            closedVal (net15jCut0 (aHalf θ₀) J I (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j *
              Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)) else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  -- the guest band operator in the labels of the host: from `(234, 124)` to `(134, 123)`
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hXc0 : ∀ w, EntryCont (J {2, 3, 4} + J {1, 2, 4} + w) (J {1, 3, 4} + J {1, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_self J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4})
      (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) := fun θ =>
    ((hM θ).cast_counts (n' := J {1, 2, 4} + J {2, 3, 4}) (m' := J {1, 2, 3} + J {1, 3, 4}) (by ring) (by ring)).reflect
  have hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w)
      (fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul ((hXc0 w).cast_counts (n' := J {1, 2, 4} + J {2, 3, 4} + w)
      (m' := J {1, 2, 3} + J {1, 3, 4} + w) (by ring) (by ring))).mul (entryCont_reflectOp _ w θ₀)
  rw [closedVal_net15jCut0_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd' (X := fun θ =>
    reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
      reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) hX hXc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · congr 2
    have hJa := hJ {1, 2, 4}; have hJb := hJ {2, 3, 4}; have hJc := hJ {1, 2, 3}; have hJd := hJ {1, 3, 4}
    have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {2, 3, 4}); omega
    have hib : i ≤ J {2, 3, 4} := by have := min_le_right (J {1, 2, 4}) (J {2, 3, 4}); omega
    have hjc : j ≤ J {1, 2, 3} := by have := min_le_left (J {1, 2, 3}) (J {1, 3, 4}); omega
    have hjd : j ≤ J {1, 3, 4} := by have := min_le_right (J {1, 2, 3}) (J {1, 3, 4}); omega
    unfold schurCoef
    have hf := mtr_flip_root hθ₀ hr (a := J {2, 3, 4}) (b := J {1, 2, 4}) (c := J {1, 3, 4}) (d := J {1, 2, 3})
      (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hM hXc0
    rw [show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf] at hf
    rw [show (J {1, 2, 3} + J {1, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega, hf, ← aHalf_sq θ₀]
    have hs := schurCoef_midX1Q_self (k := ℂ) (aHalf θ₀) J' I' hT' (i := i)
      (by rw [e₂, e₁, e₃, e₄]; unfold IsTriad; omega) (by rw [e₂, e₁]; unfold IsTriad; omega)
      (by rw [e₃, e₄]; omega) (by rw [e₂, e₁]; omega) (by rw [e₂, e₁]; omega)
    unfold schurCoef at hs
    rw [e₂, e₁, e₃, e₄, show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf,
      show (J {1, 3, 4} + J {1, 2, 3} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega] at hs
    rw [hs]
  · rfl

/-- **A colouring where the flipped gluing along `1345` applies**: level `r = 5`, `θ₀ = π/5`, every face and
tetrahedron colour `2` on both 4-simplices (all hypotheses hold, so the statement is not vacuous). -/
example : True :=
  (fun _ => trivial) <|
  closedVal_net15jCut0_glue_root_flip1345 (r := 5) (Or.inl rfl) (by norm_num) (fun _ => 2) (fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (by unfold Net15jAdmissible IsTriad; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => 2) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (by unfold Net15jAdmissible IsTriad; norm_num) (θ₀ := Real.pi / (5 : ℕ)) rfl rfl rfl rfl

end Lightlike.TV
