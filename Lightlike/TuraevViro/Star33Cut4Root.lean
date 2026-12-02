import Lightlike.TuraevViro.Star33Cut4Cont
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.Star33GlueSchur

/-!
# The gluing along `4̂` at the root of unity

The host at `4̂` is `Top4 · sh_P X · Bot4` with `P = 012 + 2·013 + 2·034`, the band of its slot in the middle of the
network (the strands of `023` behind it). The caps above the slot are a costate (`isTLWord_net15jCutTop4`), the
network below it is a state (`isTLWord_net15jCutBot4`, through the lower part `net15jLower` of the 15j network), both
with continuous entries in the angle. So the projector pairs of the lower legs `(013, 123)` and of the upper legs
`(012, 023)` fuse in place at the root of unity (`closedVal_net15jCut4_Qab_root`, `closedVal_net15jCut4_Qcd_root`, by
`closedVal_mid_band_Qab_root`), and the gluing along `4̂` holds at the root with Schur discharged
(`closedVal_net15jCut4_glue_root`, `closedVal_net15jCut4_glue_root_schur`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **The projector pair of the lower legs of `4̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut4_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Z θ₀ * Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ * closedVal (net15jCut4 (aHalf θ₀) J I
          (Z θ₀ * (Vop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i * Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i))) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 (aHalf θ) J * sh P (Z θ)) := fun θ => by
    have h1 := isTLWord_net15jCutTop4 (k := ℂ) (aHalf θ) J
    rw [aHalf_sq] at h1
    exact h1.mul ((((hZ θ).sh P).widen (J {0, 2, 3})).cast_counts (by omega) (by omega))
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutBot4 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot4 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => net15jCutTop4 (aHalf θ) J * sh P (Z θ)) θ₀ := fun w =>
    (entryCont_net15jCutTop4 J θ₀ w).mul (((hZc (J {0, 2, 3} + w)).sh P).cast_counts (by omega) (by omega))
  have hBc : ∀ w, EntryCont w (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutBot4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutBot4 J I θ₀ hd hJ' hI' hT w
  have key := closedVal_mid_band_Qab_root hθ₀ hr ha hb (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut4, sh_mul, mul_assoc]
  exact key

/-- **The projector pair of the upper legs of `4̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut4_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (hc : 1 ≤ J {0, 1, 2}) (hd' : 1 ≤ J {0, 2, 3})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * Z θ₀)) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 2} + J {0, 2, 3} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i)⁻¹ * closedVal (net15jCut4 (aHalf θ₀) J I
          ((Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i * Wop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i) * Z θ₀)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 (aHalf θ) J) := fun θ => by
    have h1 := isTLWord_net15jCutTop4 (k := ℂ) (aHalf θ) J
    rwa [aHalf_sq] at h1
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3})
      (sh P (Z θ) * net15jCutBot4 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot4 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact ((((hZ θ).sh P).widen (J {0, 2, 3})).cast_counts (by omega) (by omega)).mul h1
  have hTc : ∀ w, EntryCont (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop4 (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutTop4 J θ₀ w
  have hBc : ∀ w, EntryCont w (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => sh P (Z θ) * net15jCutBot4 (aHalf θ) J I) θ₀ := fun w =>
    (((hZc (J {0, 2, 3} + w)).sh P).cast_counts (by omega) (by omega)).mul
      (entryCont_net15jCutBot4 J I θ₀ hd hJ' hI' hT w)
  have key := closedVal_mid_band_Qab_root hθ₀ hr hc hd' (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut4, sh_mul, mul_assoc]
  exact key

/-- **Gluing along the tetrahedron `4̂` by the 4-band cut at the root of unity**: for a continuous family of words `X`
from the lower legs `(013, 123)` to the upper legs `(012, 023)` and the Schur hypothesis at `θ₀` on the channels within
the level, the network with `Q(012, 023) X Q(013, 123)` in its dumbbell of `4̂` is the sum over the common channels of
`κ_j⁻¹ κ_i⁻¹ x_i` times the network with `V_j W_i` there. -/
theorem closedVal_net15jCut4_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
        (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
      Wop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j * X θ₀ * Vop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i =
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          x i • jwAt (qE θ₀) 0 (J {0, 1, 3} + J {1, 2, 3} - 2 * i) else 0) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * X θ₀ *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ * x i *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJa := hJ {0, 1, 3}; have hJb := hJ {1, 2, 3}; have hJc := hJ {0, 1, 2}; have hJd := hJ {0, 2, 3}
  have hQc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w)
      (fun θ => Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := J {0, 1, 2} + J {0, 2, 3} + w) (by omega) θ₀
      (fun j hj => hd j (by have := max_le hJc hJd; omega))).mul (hXc w)
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_ (fun Y => closedVal (net15jCut4 (aHalf θ₀) J I Y)) ?_ (X θ₀) x
    ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t (by omega)
  · intro z Y
    simp only [net15jCut4, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jCut4_Qab_root hθ₀ hr J I hJ hI hT ha hb
      (Z := fun θ => Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)) hQc
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ J {0, 1, 3} := by have := min_le_left (J {0, 1, 3}) (J {1, 2, 3}); omega
    have hib : i ≤ J {1, 2, 3} := by have := min_le_right (J {0, 1, 3}) (J {1, 2, 3}); omega
    exact closedVal_net15jCut4_Qcd_root hθ₀ hr J I hJ hI hT hc hd'
      (Z := fun θ => X θ * (Vop (qE θ) (J {0, 1, 3}) (J {1, 2, 3}) i * Wop (qE θ) (J {0, 1, 3}) (J {1, 2, 3}) i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w))

/-- **Gluing along `4̂` at the root of unity, Schur discharged**: `closedVal_net15jCut4_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_net15jCut4_glue_root_schur {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) X θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * X θ₀ *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
            schurCoef (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) (J {0, 1, 2}) (J {0, 2, 3}) (X θ₀) i *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hr3 : 3 ≤ r := by have := hJ {0, 1, 3}; omega
  exact closedVal_net15jCut4_glue_root hθ₀ hr J I hJ hI hT ha hb hc hd' hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

end Lightlike.TV
