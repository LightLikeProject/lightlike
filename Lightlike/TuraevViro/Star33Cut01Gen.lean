import Lightlike.TuraevViro.Star33Cut01
import Lightlike.TuraevViro.Star33GlueGen3

/-!
# The host cut at `0̂` and `1̂` with an inverted and a flipped guest, for every leg colour

The band operator of the cut of `1̂` closed with a dumbbell, and its Schur coefficients, for every band width
(`mtr_midX1Q_gen`, `schurCoef_midX1Q_gen`, `schurCoef_midX1Q_self_gen`, `schurCoef_midX1Q_inv_gen`), from the rectangular
mid-band identity for every width. With the gluing in a slot for every leg colour (`closedVal_slot_glue_root_schur_gen`)
the gluing in both slots of the host cut at `0̂` and `1̂` (`closedVal_net15jCut01_glue2_gen`), the Schur coefficient of the
flipped band operator (`schurCoef_flip1345_root_gen`) and the glued host with the flipped guest in `0̂` and the inverted
guest in `1̂` (`closedVal_net15jCut01_glue_root_star_gen`) hold for every leg colour, at a root of unity of level
`r ≥ 3`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section gen

variable {k : Type*} [Field k]

/-- **The band operator of the cut of `1̂` with crossing coefficient `c`, closed with the dumbbell of colour `e`, is the
15j network with crossing coefficient `c` and `I 1 = e`**:
`tr_e (W(034, 023) · midX1Q · V(234, 024)) = ⟨net15jQ (a²) c (I 1 := e)⟩`. -/
theorem mtr_midX1Q_gen (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (J : Finset (Fin 5) → ℕ)
    (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) e) (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) e)
 :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) * midX1Q a c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 1 e) : Module.End k (ModelSpace k)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  obtain ⟨v1, v2, v3⟩ := he'.arms
  have hW : IsTLWord (a ^ 2) (J {0, 3, 4} + J {0, 2, 3}) e
      (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 3, 4}) (y := J {0, 2, 3})
      (f := (J {0, 3, 4} + J {0, 2, 3} - e) / 2) (m := e) u2 u3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {2, 3, 4} + J {0, 2, 4})
      (Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {2, 3, 4}) (y := J {0, 2, 4})
      (f := (J {2, 3, 4} + J {0, 2, 4} - e) / 2) (m := e) v2 v3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q a c J I : Module.End k (ModelSpace k)) :=
    midBandOpRect_word a (isTLWord_host1BotReflQ a c J I hT) (isTLWord_host1TopReflQ a J I c hT)
  rw [mul_assoc, mtr_mul_comm_word (a ^ 2) hW (hX.mul hV), mul_assoc]
  unfold midX1Q
  rw [← closedVal_mid_band_eq_mtr_rect_gen a (isTLWord_host1BotReflQ a c J I hT)
      (isTLWord_host1TopReflQ a J I c hT) (hV.mul hW)]
  obtain ⟨_, _, _, _, _, t0t, t3t, _, _, _⟩ := id hT
  rw [host1BotReflQ, host1TopReflQ, closedVal_host1Q_refl a hTL J I hT e he he',
    host1Q_Vop_mul_Wop a c J I e t0t t3t]

/-- **The Schur coefficient of the band operator of the cut of `1̂` with crossing coefficient `c`** in the channel `i`
is the 15j network with crossing coefficient `c` and `I 1 = 234 + 024 - 2i` over the quantum dimension. -/
theorem schurCoef_midX1Q_gen (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a c J I : Module.End k (ModelSpace k)) i =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) := by
  have h := mtr_midX1Q_gen (k := k) a hTL J I hT (J {2, 3, 4} + J {0, 2, 4} - 2 * i) he he'
  rw [show (J {2, 3, 4} + J {0, 2, 4} - (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) / 2 = i by
    omega] at h
  unfold schurCoef
  rw [h]

/-- **The Schur coefficient of the band operator of the cut of `1̂`** (crossing coefficient `a`) in the channel `i` is
the 15j network with `I 1 = 234 + 024 - 2i` over the quantum dimension. -/
theorem schurCoef_midX1Q_self_gen (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a (a : k) J I : Module.End k (ModelSpace k)) i =
      closedVal (net15j a J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) :=
  schurCoef_midX1Q_gen a (isTL_eA a) J I hT he he' hi

/-- **The Schur coefficient of the inverted band operator of the cut of `1̂`** in the channel `i` is the 15j network
with all crossings inverted, `net15j a⁻¹`, with `I 1 = 234 + 024 - 2i`, over the quantum dimension at `q = a²`. -/
theorem schurCoef_midX1Q_inv_gen (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a ((a : k)⁻¹) J I : Module.End k (ModelSpace k)) i =
      closedVal (net15j a⁻¹ J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) := by
  rw [schurCoef_midX1Q_gen a (isTL_eA_inv a) J I hT he he' hi,
    closedVal_net15jQ_sq_inv a J _ (net15jAdmissible_update1 hT he he')]

end gen

section glue

variable {r : ℕ} {θ₀ : ℝ}

/-- **Gluing in both slots of the host cut at `0̂` and `1̂` at the root of unity**: with `Q X Q` in the slot of `0̂`
(lower legs `(124, 234)`, upper legs `(123, 134)`) and `Q Y Q` in the slot of `1̂` (lower legs `(234, 024)`, upper legs
`(034, 023)`), for continuous families of words `X`, `Y`, the closed host is the sum over the channels `(i, j)` of `1̂`
(outer) and `(i', j')` of `0̂` (inner) with matching colours of the bubble coefficients and the Schur coefficients of
`Y` and `X`, times the host with the channels in the slots. -/
theorem closedVal_net15jCut01_glue2_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I)
    {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) X θ₀)
    (hY : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (Y θ))
    (hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) Y θ₀) :
    closedVal (net15jCut01 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) * X θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))
        (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * Y θ₀ * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
          if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
            (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
              schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (Y θ₀) i *
              ∑ i' ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
                  (fun i' => J {1, 2, 4} + J {2, 3, 4} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
                  (fun j' => J {1, 2, 3} + J {1, 3, 4} - j' ≤ r - 2),
                  if J {1, 2, 4} + J {2, 3, 4} - 2 * i' = J {1, 2, 3} + J {1, 3, 4} - 2 * j' then
                    (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')⁻¹ *
                      schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (X θ₀) i' *
                      closedVal (net15jCut01 (aHalf θ₀) J I
                        (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j' * Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')
                        (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i))
                  else 0
          else 0 := by
  have hr : 2 ≤ r := by omega
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  -- the slot of `1̂`, with `Q X Q` in the state below it
  have hTw : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {0, 3, 4} + J {0, 2, 3}) + 0) 0 (net15jCutTop01 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutTop01 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1; exact h1.cast_counts (by omega) rfl
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {2, 3, 4} + J {0, 2, 4}) + 0)
      (net15jCut01Bot (aHalf θ) J I (Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ *
        Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))) := fun θ => by
    have h1 := isTLWord_net15jCut01Bot (k := ℂ) (aHalf θ) J I hT
      (X := Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ * Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))
      (by rw [aHalf_sq]; exact isTLWord_QXQ (qE θ) (hX θ))
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {0, 3, 4} + J {0, 2, 3}) + 0 + w) w (fun θ => net15jCutTop01 (aHalf θ) J I) θ₀ := fun w =>
    (entryCont_net15jCutTop01 J I θ₀ hd hJ' hI' hT w).cast_counts (by omega) rfl
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {2, 3, 4} + J {0, 2, 4}) + 0 + w)
      (fun θ => net15jCut01Bot (aHalf θ) J I (Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ *
        Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))) θ₀ :=
    entryCont_net15jCut01Bot J I θ₀ hd hJ' hI' hT
      (entryCont_QXQ hθ₀ hr (hJ _) (hJ _) (hJ _) (hJ _) hXc)
  have key := closedVal_slot_glue_root_schur_gen hθ₀ hr3 (hJ _) (hJ _) (hJ _) (hJ _)
    hTw hBw hTc hBc hY hYc
  rw [net15jCut01_eq_bot, key]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hch
  · refine congrArg (fun z : ℂ => (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ *
      (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
      schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (Y θ₀) i * z) ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hjc : j ≤ J {0, 3, 4} := by have := min_le_left (J {0, 3, 4}) (J {0, 2, 3}); omega
    have hjd : j ≤ J {0, 2, 3} := by have := min_le_right (J {0, 3, 4}) (J {0, 2, 3}); omega
    -- the slot of `0̂`, with the channel of `1̂` inside the costate above it
    have hVW : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
        (Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i) := fun θ => by
      have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (m := J {0, 3, 4} + J {0, 2, 3} - 2 * j) hjc hjd
        (by omega)
      have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (m := J {2, 3, 4} + J {0, 2, 4} - 2 * i) hia hib
        (by omega)
      rw [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hVWc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
        (fun θ => Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i) θ₀ :=
      fun w => by
      have hV := entryCont_sh_Vop (p := 0) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (f := j)
        (m := J {0, 3, 4} + J {0, 2, 3} - 2 * j + w) (N := r - 1) θ₀ hjc hjd (by omega) (hJ' _) (hJ' _) (by omega) hd
      have hW := entryCont_sh_Wop (p := 0) (x := J {2, 3, 4}) (y := J {0, 2, 4}) (f := i)
        (m := J {2, 3, 4} + J {0, 2, 4} - 2 * i + w) (N := r - 1) θ₀ hia hib (by omega) (hJ' _) (hJ' _) (by omega)
        hd
      simp only [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hTw0 : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) +
        (J {2, 3, 4} + J {0, 2, 4})) 0
        (net15jCut01Top (aHalf θ) J I (Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j *
          Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i)) := fun θ => by
      have h1 := isTLWord_net15jCut01Top (k := ℂ) (aHalf θ) J I hT
        (Y := Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i)
        (by rw [aHalf_sq]; exact hVW θ)
      rwa [aHalf_sq] at h1
    have hBw0 : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) +
        (J {2, 3, 4} + J {0, 2, 4})) (net15jCutBot0 (aHalf θ) J I) := fun θ => by
      have h1 := isTLWord_net15jCutBot0 (k := ℂ) (aHalf θ) J I hT
      rwa [aHalf_sq] at h1
    have hTc0 := entryCont_net15jCut01Top J I θ₀ hd hJ' hI' hT hVWc
    have hBc0 := entryCont_net15jCutBot0 J I θ₀ hd hJ' hI' hT
    have key0 := closedVal_slot_glue_root_schur_gen hθ₀ hr3 (hJ _) (hJ _) (hJ _) (hJ _)
      hTw0 hBw0 hTc0 hBc0 hX hXc
    rw [← net15jCut01_eq_bot, net15jCut01_eq_top, key0]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [← net15jCut01_eq_top]
    · rfl
  · rfl

/-- The Schur coefficient of the flipped band operator of `12345` at its `1̂`, in the labels of the slot `0̂` of `01345`:
the 15j network of `12345` with the channel on the shared tetrahedron, over the quantum dimension. -/
theorem schurCoef_flip1345_root_gen (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (e₁ : J' {0, 2, 4} = J {1, 2, 4}) (e₂ : J' {2, 3, 4} = J {2, 3, 4}) (e₃ : J' {0, 2, 3} = J {1, 2, 3})
    (e₄ : J' {0, 3, 4} = J {1, 3, 4}) {i j : ℕ}
    (hia : i ≤ J {1, 2, 4}) (hib : i ≤ J {2, 3, 4}) (hjc : j ≤ J {1, 2, 3}) (hjd : j ≤ J {1, 3, 4})
    (hch : J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j)
    (hle : J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2) :
    schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4})
        (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
          reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) i =
      closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) :
          Module.End ℂ (ModelSpace ℂ)) /
        chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {2, 3, 4} - 2 * i) := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hXc0 : ∀ w, EntryCont (J {2, 3, 4} + J {1, 2, 4} + w) (J {1, 3, 4} + J {1, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_self J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hJa := hJ {1, 2, 4}; have hJb := hJ {2, 3, 4}; have hJc := hJ {1, 2, 3}; have hJd := hJ {1, 3, 4}
  unfold schurCoef
  have hf := mtr_flip_root hθ₀ hr (a := J {2, 3, 4}) (b := J {1, 2, 4}) (c := J {1, 3, 4}) (d := J {1, 2, 3})
    (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hM hXc0
  rw [show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf] at hf
  rw [show (J {1, 2, 3} + J {1, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega, hf, ← aHalf_sq θ₀]
  have hs := schurCoef_midX1Q_self_gen (k := ℂ) (aHalf θ₀) J' I' hT' (i := i)
    (by rw [e₂, e₁, e₃, e₄]; unfold IsTriad; omega) (by rw [e₂, e₁]; unfold IsTriad; omega)
    (by rw [e₂, e₁]; omega)
  unfold schurCoef at hs
  rw [e₂, e₁, e₃, e₄, show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf,
    show (J {1, 3, 4} + J {1, 2, 3} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega] at hs
  rw [hs]

/-- **The host `01345` of the star after the 3-3 move around `σ = 012`, both guests glued, at a root of unity.** The
host is in the labels `J, I` of `01345`. The guest `12345` (labels `J', I'`) is glued along `1345` into the slot `0̂`,
its band operator at `1̂` (`midX1Q` with crossing coefficient `a`) flipped. The guest `02345` (labels `J'', I''`) is
glued along `0345` into the slot `1̂` with the same leg order and all crossings inverted (`midX1Q` with coefficient
`a⁻¹`), its orientation status being opposite to the host's. The closed glued network is the double channel sum, outer
over the channels of `1̂` and inner over those of `0̂`, of the host closed with the two channels, weighted by the bubble
coefficients and by the 15j networks of `02345` (at `a⁻¹`) and of `12345` (at `a`) with the channel on the shared
tetrahedron, over the quantum dimensions. -/
theorem closedVal_net15jCut01_glue_root_star_gen (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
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
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
          if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
            (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
              (closedVal (net15j (aHalf θ₀)⁻¹ J'' (Function.update I'' 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
                  Module.End ℂ (ModelSpace ℂ)) /
                chebD (loopVal (qE θ₀)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) *
              ∑ i' ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
                  (fun i' => J {1, 2, 4} + J {2, 3, 4} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
                  (fun j' => J {1, 2, 3} + J {1, 3, 4} - j' ≤ r - 2),
                  if J {1, 2, 4} + J {2, 3, 4} - 2 * i' = J {1, 2, 3} + J {1, 3, 4} - 2 * j' then
                    (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')⁻¹ *
                      (closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 (J {1, 2, 4} + J {2, 3, 4} - 2 * i')) :
                          Module.End ℂ (ModelSpace ℂ)) /
                        chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {2, 3, 4} - 2 * i')) *
                      closedVal (net15jCut01 (aHalf θ₀) J I
                        (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j' * Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')
                        (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i))
                  else 0
          else 0 := by
  have hr : 2 ≤ r := by omega
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hJr'' : ∀ s, J'' s ≤ r - 1 := fun s => (hJ'' s).trans (by omega)
  have hIr'' : ∀ m, I'' m ≤ r - 1 := fun m => (hI'' m).trans (by omega)
  -- the flipped guest `12345` at `0̂`
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4})
      (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) := fun θ =>
    ((hM θ).cast_counts (n' := J {1, 2, 4} + J {2, 3, 4}) (m' := J {1, 2, 3} + J {1, 3, 4}) (by ring) (by ring)).reflect
  have hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w)
      (fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul ((entryCont_midX1Q_self J' I' hT' hJr' hIr' hd w).cast_counts
      (n' := J {1, 2, 4} + J {2, 3, 4} + w) (m' := J {1, 2, 3} + J {1, 3, 4} + w)
      (by rw [e₂, e₁]; ring) (by rw [e₄, e₃]; ring))).mul (entryCont_reflectOp _ w θ₀)
  -- the inverted guest `02345` at `1̂`
  have hY : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' hT''
    rwa [f₁, f₂, f₃, f₄, aHalf_sq] at h
  have hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_inv J'' I'' hT'' hJr'' hIr'' hd w).cast_counts (by rw [f₁, f₂]) (by rw [f₃, f₄])
  rw [closedVal_net15jCut01_glue2_gen hθ₀ hr3 J I hJ hI hT
    (X := fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
      reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4}))
    (Y := fun θ => midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') hX hXc hY hYc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hs := schurCoef_midX1Q_inv_gen (k := ℂ) (aHalf θ₀) J'' I'' hT'' (i := i)
      (by rw [f₁, f₂, f₃, f₄]; unfold IsTriad; omega) (by rw [f₁, f₂]; unfold IsTriad; omega)
      (by rw [f₁, f₂]; omega)
    rw [f₁, f₂, f₃, f₄, aHalf_sq] at hs
    rw [hs]
    refine congrArg (fun z : ℂ => (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ *
      (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
      (closedVal (net15j (aHalf θ₀)⁻¹ J'' (Function.update I'' 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End ℂ (ModelSpace ℂ)) /
        chebD (loopVal (qE θ₀)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) * z) ?_
    refine Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j' hj' => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi' hj'
    split_ifs with hch'
    · rw [schurCoef_flip1345_root_gen hθ₀ hr J hJ J' I' hJ' hI' hT' e₁ e₂ e₃ e₄
        (by have := min_le_left (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_left (J {1, 2, 3}) (J {1, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 3}) (J {1, 3, 4}); omega) hch' hi'.2]
    · rfl
  · rfl

end glue

end Lightlike.TV
