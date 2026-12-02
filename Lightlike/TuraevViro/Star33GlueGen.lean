import Lightlike.TuraevViro.Star33Glue01245
import Lightlike.TuraevViro.MidBandZeroLeg

/-!
# Gluing in a slot at a root of unity for every leg colour

The gluings in a slot of a closed word (`closedVal_slot_glue_root`) and in both slots of the host cut at `3̂` and `4̂`
(`closedVal_net15jCut34_glue2`) assume the legs of the slots coloured at least `1`, through the fusion of a band in the
middle of a closed word (`closedVal_mid_band_Qab_root`). With a leg coloured `0` the band has one channel and the
fusion is exact (`closedVal_mid_band_Qab_zero_leg`), so the fusion and both gluings hold for every leg colour within
the level (`closedVal_mid_band_Qab_root_gen`, `closedVal_slot_glue_root_gen`, `closedVal_slot_glue_root_schur_gen`,
`closedVal_net15jCut34_glue2_gen`), at a root of unity of level `r ≥ 3` for the Schur coefficients.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- **The fusion of a band in the middle of a closed word at the root of unity, for every leg colour.** -/
theorem closedVal_mid_band_Qab_root_gen (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b t : ℕ}
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  by_cases h0 : a = 0 ∨ b = 0
  · exact closedVal_mid_band_Qab_zero_leg hθ₀ hr h0 ha' hb'
  · exact closedVal_mid_band_Qab_root hθ₀ hr (by omega) (by omega) ha' hb' hT hB hTc hBc

theorem closedVal_slot_glue_root_gen (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c d : ℕ}
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2)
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
    have key := closedVal_mid_band_Qab_root_gen hθ₀ hr ha' hb' hTw hB hTwc hBc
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
    have key := closedVal_mid_band_Qab_root_gen hθ₀ hr hc' hd'' hT hBw hTc hBwc
    simp only [sh_mul, mul_assoc] at key ⊢
    exact key

/-- **Gluing in a slot of a closed word at the root of unity, Schur discharged**: `closedVal_slot_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_slot_glue_root_schur_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r) {s t a b c d : ℕ}
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2)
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
  exact closedVal_slot_glue_root_gen hθ₀ (by omega) ha' hb' hc' hd'' hT hB hTc hBc hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

section glue

/-- **Gluing in both slots of the host cut at `3̂` and `4̂` at the root of unity, for every leg colour**: with `Q X Q` in the slot of `3̂`
(lower legs `(124, 014)`, upper legs `(024, 012)`) and `Q Y Q` in the slot of `4̂` (lower legs `(013, 123)`, upper legs
`(012, 023)`), for continuous families of words `X`, `Y`, the closed host is the sum over the channels `(i, j)` of `3̂`
(outer) and `(i', j')` of `4̂` (inner) with matching colours of the bubble coefficients and the Schur coefficients of
`X` and `Y`, times the host with the channels in the slots. -/
theorem closedVal_net15jCut34_glue2_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) X θ₀)
    (hY : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (Y θ))
    (hYc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Y θ₀) :
    closedVal (net15jCut34 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) * X θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))
        (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * Y θ₀ * Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter
          (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
          if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
            (kapRec (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ *
              schurCoef (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2}) (X θ₀) i *
              ∑ i' ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
                  (fun i' => J {0, 1, 3} + J {1, 2, 3} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
                  (fun j' => J {0, 1, 2} + J {0, 2, 3} - j' ≤ r - 2),
                  if J {0, 1, 3} + J {1, 2, 3} - 2 * i' = J {0, 1, 2} + J {0, 2, 3} - 2 * j' then
                    (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i')⁻¹ *
                      schurCoef (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) (J {0, 1, 2}) (J {0, 2, 3}) (Y θ₀) i' *
                      closedVal (net15jCut34 (aHalf θ₀) J I
                        (Vop (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)
                        (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j' * Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i'))
                  else 0
          else 0 := by
  have hr : 2 ≤ r := by omega
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  -- the slot of `3̂`, with the slot of `4̂` inside the costate above it
  have hTw : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) +
      (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCut34Top (aHalf θ) J I (Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * Y θ *
        Qab (qE θ) (J {0, 1, 3}) (J {1, 2, 3}))) := fun θ => by
    have h1 := isTLWord_net15jCut34Top (k := ℂ) (aHalf θ) J I hT
      (Y := Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * Y θ * Qab (qE θ) (J {0, 1, 3}) (J {1, 2, 3}))
      (by rw [aHalf_sq]; exact isTLWord_QXQ _ (hY θ))
    rwa [aHalf_sq] at h1
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + (J {1, 2, 4} + J {0, 1, 4}) +
      (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) (net15jCutBot3 (aHalf θ) J) := fun θ => by
    have h1 := isTLWord_net15jCutBot3 (k := ℂ) (aHalf θ) J
    rwa [aHalf_sq] at h1
  have hTc := entryCont_net15jCut34Top J I θ₀ hd hJ' hI' hT
    (entryCont_QXQ hθ₀ hr (hJ _) (hJ _) (hJ _) (hJ _) hYc)
  have hBc := entryCont_net15jCutBot3 J θ₀
  rw [net15jCut34_eq_top, closedVal_slot_glue_root_schur_gen hθ₀ hr3 (hJ _) (hJ _) (hJ _) (hJ _)
    hTw hBw hTc hBc hX hXc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hch
  · congr 1
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {0, 1, 4}); omega
    have hib : i ≤ J {0, 1, 4} := by have := min_le_right (J {1, 2, 4}) (J {0, 1, 4}); omega
    have hjc : j ≤ J {0, 2, 4} := by have := min_le_left (J {0, 2, 4}) (J {0, 1, 2}); omega
    have hjd : j ≤ J {0, 1, 2} := by have := min_le_right (J {0, 2, 4}) (J {0, 1, 2}); omega
    -- the slot of `4̂`, with the channel of `3̂` inside the state below it
    have hVW : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2})
        (Vop (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i) := fun θ => by
      have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (m := J {0, 2, 4} + J {0, 1, 2} - 2 * j) hjc hjd
        (by omega)
      have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (m := J {1, 2, 4} + J {0, 1, 4} - 2 * i) hia hib
        (by omega)
      rw [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hVWc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w)
        (fun θ => Vop (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i) θ₀ :=
      fun w => by
      have hV := entryCont_sh_Vop (p := 0) (x := J {0, 2, 4}) (y := J {0, 1, 2}) (f := j)
        (m := J {0, 2, 4} + J {0, 1, 2} - 2 * j + w) (N := r - 1) θ₀ hjc hjd (by omega) (hJ' _) (hJ' _) (by omega) hd
      have hW := entryCont_sh_Wop (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4}) (f := i)
        (m := J {1, 2, 4} + J {0, 1, 4} - 2 * i + w) (N := r - 1) θ₀ hia hib (by omega) (hJ' _) (hJ' _) (by omega)
        hd
      simp only [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hTw4 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} +
        (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3}) 0 (net15jCutTop4 (aHalf θ) J) := fun θ => by
      have h1 := isTLWord_net15jCutTop4 (k := ℂ) (aHalf θ) J
      rwa [aHalf_sq] at h1
    have hBw4 : ∀ θ, IsTLWord (qE θ) 0 (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} +
        (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
        (net15jCut34Bot (aHalf θ) J I (Vop (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) j *
          Wop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i)) := fun θ => by
      have h1 := isTLWord_net15jCut34Bot (k := ℂ) (aHalf θ) J I hT
        (X := Vop (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i)
        (by rw [aHalf_sq]; exact hVW θ)
      rwa [aHalf_sq] at h1
    have hTc4 := entryCont_net15jCutTop4 J θ₀
    have hBc4 := entryCont_net15jCut34Bot J I θ₀ hd hJ' hI' hT hVWc
    have key := closedVal_slot_glue_root_schur_gen hθ₀ hr3 (hJ _) (hJ _) (hJ _) (hJ _)
      hTw4 hBw4 hTc4 hBc4 hY hYc
    rw [← net15jCut34_eq_top, net15jCut34_eq_bot, key]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [← net15jCut34_eq_bot]
    · rfl
  · rfl

end glue

end Lightlike.TV
