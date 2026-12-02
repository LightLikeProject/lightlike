import Lightlike.TuraevViro.Star33Cut4Root
import Lightlike.TuraevViro.Star33GlueSchur

/-!
# Gluing in a slot of any closed word at a root of unity

The gluings at the slots of the 15j network (`closedVal_net15jCut4_glue_root` and its analogues) use of the host only
that it is a costate `T` above the slot and a state `B` below it, both words with continuous entries in the angle. Here
that is the hypothesis: for any such `T`, `B` and a slot at `s` with lower legs `(a, b)` and upper legs `(c, d)`, the
closed word with `Q(c, d) X Q(a, b)` in the slot is the sum over the common channels of `κ_j⁻¹ κ_i⁻¹ x_i` times the
closed word with `V_j W_i` in the slot (`closedVal_slot_glue_root`), and with the Schur coefficient of the word `X` for
`x` (`closedVal_slot_glue_root_schur`). The other slots of a host with several slots cut sit inside `T` or `B`, so this
glues one slot of such a host while the others carry any words.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- **Gluing in a slot of a closed word at the root of unity**: with a costate `T` above and a state `B` below the slot
at `s` (lower legs `(a, b)`, upper legs `(c, d)`), both words with continuous entries, a continuous family of words `X`
from the lower to the upper legs and the Schur hypothesis at `θ₀` on the channels within the level, the closed word
with `Q(c, d) X Q(a, b)` in the slot is the sum over the common channels of `κ_j⁻¹ κ_i⁻¹ x_i` times the closed word
with `V_j W_i` there. -/
theorem closedVal_slot_glue_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd' : 1 ≤ d) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2)
    (hd'' : d ≤ r - 2) {T B X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (c + d) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (c + d) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀)
    (hX : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (X θ)) (hXc : ∀ w, EntryCont (a + b + w) (c + d + w) X θ₀)
    (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
      Wop (qE θ₀) c d j * X θ₀ * Vop (qE θ₀) a b i =
        if a + b - 2 * i = c + d - 2 * j then x i • jwAt (qE θ₀) 0 (a + b - 2 * i) else 0) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) c d * X θ₀ * Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
          if a + b - 2 * i = c + d - 2 * j then
            (kapRec (qE θ₀) c d j)⁻¹ * (kapRec (qE θ₀) a b i)⁻¹ * x i *
              closedVal (T θ₀ * sh s (Vop (qE θ₀) c d j * Wop (qE θ₀) a b i) * B θ₀) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hQX : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (Qab (qE θ) c d * X θ) := fun θ =>
    (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)
  have hQXc : ∀ w, EntryCont (a + b + w) (c + d + w) (fun θ => Qab (qE θ) c d * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := c + d + w) (by omega) θ₀ (fun j hj => hd j (by have := max_le hc' hd''; omega))).mul
      (hXc w)
  refine cut_of_fusion_fun (qE θ₀) a b c d _ _ ?_ (fun Y => closedVal (T θ₀ * sh s Y * B θ₀)) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t' ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t' (by omega)
  · intro z Y
    simp only [sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · -- the lower projector pair fuses, `T · sh_s (Q(c, d) X)` above it
    have hTw : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ * sh s (Qab (qE θ) c d * X θ)) := fun θ =>
      (hT θ).mul ((((hQX θ).sh s).widen t).cast_counts (by omega) (by omega))
    have hTwc : ∀ w, EntryCont (s + (a + b) + t + w) w (fun θ => T θ * sh s (Qab (qE θ) c d * X θ)) θ₀ := fun w =>
      (hTc w).mul (((hQXc (t + w)).sh s).cast_counts (by omega) (by omega))
    have key := closedVal_mid_band_Qab_root hθ₀ hr ha hb ha' hb' hTw hB hTwc hBc
    simp only [sh_mul, mul_assoc] at key ⊢
    exact key
  · -- the upper projector pair fuses, `sh_s (X V W) · B` below it
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ a := by have := min_le_left a b; omega
    have hib : i ≤ b := by have := min_le_right a b; omega
    have hZ : ∀ θ, IsTLWord (qE θ) (a + b) (c + d)
        (X θ * (Vop (qE θ) a b i * Wop (qE θ) a b i)) := fun θ =>
      (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib)
    have hZc : ∀ w, EntryCont (a + b + w) (c + d + w)
        (fun θ => X θ * (Vop (qE θ) a b i * Wop (qE θ) a b i)) θ₀ := fun w =>
      (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w)
    have hBw : ∀ θ, IsTLWord (qE θ) 0 (s + (c + d) + t)
        (sh s (X θ * (Vop (qE θ) a b i * Wop (qE θ) a b i)) * B θ) := fun θ =>
      ((((hZ θ).sh s).widen t).cast_counts (by omega) (by omega)).mul (hB θ)
    have hBwc : ∀ w, EntryCont w (s + (c + d) + t + w)
        (fun θ => sh s (X θ * (Vop (qE θ) a b i * Wop (qE θ) a b i)) * B θ) θ₀ := fun w =>
      (((hZc (t + w)).sh s).cast_counts (by omega) (by omega)).mul (hBc w)
    have key := closedVal_mid_band_Qab_root hθ₀ hr hc hd' hc' hd'' hT hBw hTc hBwc
    simp only [sh_mul, mul_assoc] at key ⊢
    exact key

/-- **Gluing in a slot of a closed word at the root of unity, Schur discharged**: `closedVal_slot_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_slot_glue_root_schur (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd' : 1 ≤ d) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2)
    (hd'' : d ≤ r - 2) {T B X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (c + d) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (c + d) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀)
    (hX : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (X θ)) (hXc : ∀ w, EntryCont (a + b + w) (c + d + w) X θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) c d * X θ₀ * Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
          if a + b - 2 * i = c + d - 2 * j then
            (kapRec (qE θ₀) c d j)⁻¹ * (kapRec (qE θ₀) a b i)⁻¹ * schurCoef (qE θ₀) a b c d (X θ₀) i *
              closedVal (T θ₀ * sh s (Vop (qE θ₀) c d j * Wop (qE θ₀) a b i) * B θ₀) else 0 := by
  have hr3 : 3 ≤ r := by omega
  exact closedVal_slot_glue_root hθ₀ hr ha hb hc hd' ha' hb' hc' hd'' hT hB hTc hBc hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

end Lightlike.TV
