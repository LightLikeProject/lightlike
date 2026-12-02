import Lightlike.TuraevViro.MidBandRectGen
import Lightlike.TuraevViro.Star33Cut34InvFlip

/-!
# The Schur coefficients of the band operators of the cut of `3̂` for every leg colour

The closings of the band operators of the cut of `3̂` with a dumbbell (`mtr_midX3`, `mtr_midX3Q`) and so their Schur
coefficients as networks over the quantum dimension (`schurCoef_midX3Q_inv`, `schurCoef_flip_midX3`) assumed both leg
pairs of the band not empty. The rectangular mid-band identity holds for every band width
(`closedVal_mid_band_eq_mtr_rect_gen`), so do these (`mtr_midX3_gen`, `mtr_midX3Q_gen`, `schurCoef_midX3Q_gen`,
`schurCoef_midX3Q_inv_gen`, `schurCoef_flip_midX3_gen`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section gen

variable {k : Type*} [Field k]

/-- **The band operator closed with the dumbbell of colour `e` is the 15j network with `I 3 = e`, for every leg colour**:
`tr_e (W(024, 012) · midX3 · V(124, 014)) = ⟨net15j (I 3 := e)⟩`. -/
theorem mtr_midX3_gen (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) e)
 :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) * midX3 a J I *
        Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) =
      closedVal (net15j a J (Function.update I 3 e) : Module.End k (ModelSpace k)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  obtain ⟨v1, v2, v3⟩ := he'.arms
  have hW : IsTLWord (a ^ 2) (J {0, 2, 4} + J {0, 1, 2}) e
      (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 2, 4}) (y := J {0, 1, 2})
      (f := (J {0, 2, 4} + J {0, 1, 2} - e) / 2) (m := e) u2 u3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {1, 2, 4} + J {0, 1, 4})
      (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4})
      (f := (J {1, 2, 4} + J {0, 1, 4} - e) / 2) (m := e) v2 v3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (midX3 a J I : Module.End k
    (ModelSpace k)) :=
    midBandOpRect_word a (isTLWord_host3BotRefl a J) (isTLWord_host3TopRefl a J I hT)
  rw [mul_assoc, mtr_mul_comm_word (a ^ 2) hW (hX.mul hV), mul_assoc]
  unfold midX3
  rw [← closedVal_mid_band_eq_mtr_rect_gen a (isTLWord_host3BotRefl a J) (isTLWord_host3TopRefl a J I hT)
      (hV.mul hW)]
  rw [host3BotRefl, host3TopRefl, closedVal_host3_refl a J I hT e he he', net15jCut3_Vop_mul_Wop a J I e he]

theorem mtr_midX3Q_gen (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) e)
 :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) * midX3Q a c J I *
        Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 3 e) : Module.End k (ModelSpace k)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  obtain ⟨v1, v2, v3⟩ := he'.arms
  have hW : IsTLWord (a ^ 2) (J {0, 2, 4} + J {0, 1, 2}) e
      (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 2, 4}) (y := J {0, 1, 2})
      (f := (J {0, 2, 4} + J {0, 1, 2} - e) / 2) (m := e) u2 u3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {1, 2, 4} + J {0, 1, 4})
      (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4})
      (f := (J {1, 2, 4} + J {0, 1, 4} - e) / 2) (m := e) v2 v3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (midX3Q a c J I : Module.End k
    (ModelSpace k)) :=
    midBandOpRect_word a (isTLWord_host3BotReflQ a c J) (isTLWord_host3TopReflQ a J I c hT)
  rw [mul_assoc, mtr_mul_comm_word (a ^ 2) hW (hX.mul hV), mul_assoc]
  unfold midX3Q
  rw [← closedVal_mid_band_eq_mtr_rect_gen a (isTLWord_host3BotReflQ a c J) (isTLWord_host3TopReflQ a J I c hT)
      (hV.mul hW)]
  rw [host3BotReflQ, host3TopReflQ, closedVal_host3Q_refl a hTL J I hT e he he', host3Q_Vop_mul_Wop a c J I e he]

/-- **The Schur coefficient of the band operator of the cut of `3̂` with crossing coefficient `c`** in the channel `i` is
the 15j network with crossing coefficient `c` and
`I 3 = 124 + 014 - 2i` over the quantum dimension. -/
theorem schurCoef_midX3Q_gen (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (hi : 2 * i ≤ J {1, 2, 4} + J {0, 1, 4}) :
    schurCoef (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2}) (midX3Q a c J I : Module.End k (ModelSpace
      k)) i =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) : Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {1, 2, 4} + J {0, 1, 4} - 2 * i) := by
  have h := mtr_midX3Q_gen (k := k) a hTL J I hT (J {1, 2, 4} + J {0, 1, 4} - 2 * i) he he'
  rw [show (J {1, 2, 4} + J {0, 1, 4} - (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) / 2 = i by
    omega] at h
  unfold schurCoef
  rw [h]

/-- **The Schur coefficient of the inverted band operator of the cut of `3̂`** in the channel `i` is the 15j network
with all crossings inverted, `net15j a⁻¹`, with `I 3 = 124 + 014 - 2i`, over the quantum dimension at `q = a²`. -/
theorem schurCoef_midX3Q_inv_gen (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (hi : 2 * i ≤ J {1, 2, 4} + J {0, 1, 4}) :
    schurCoef (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2})
        (midX3Q a ((a : k)⁻¹) J I : Module.End k (ModelSpace k)) i =
      closedVal (net15j a⁻¹ J (Function.update I 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {1, 2, 4} + J {0, 1, 4} - 2 * i) := by
  rw [schurCoef_midX3Q_gen a (isTL_eA_inv a) J I hT he he' hi,
    closedVal_net15jQ_sq_inv a J _ (net15jAdmissible_update3 hT he he')]

end gen

variable {r : ℕ} {θ₀ : ℝ}

/-- **The Schur coefficient of the flipped band operator of the cut of `3̂`** in a channel `i` that matches a channel `j`
of the other legs is the 15j network with `I 3 = 013 + 123 - 2i` over the quantum dimension, for a guest whose legs
are those of the slot of `4̂` reversed. -/
theorem schurCoef_flip_midX3_gen (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 1, 4} = J {0, 1, 3})
    (e₂ : J' {1, 2, 4} = J {1, 2, 3}) (e₃ : J' {0, 1, 2} = J {0, 1, 2}) (e₄ : J' {0, 2, 4} = J {0, 2, 3})
    {i j : ℕ}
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
  have hm := mtr_midX3_gen (k := ℂ) (aHalf θ₀) J' I' hT' (J {0, 1, 3} + J {1, 2, 3} - 2 * i)
    (by rw [e₄, e₃]; unfold IsTriad; omega) (by rw [e₂, e₁]; unfold IsTriad; omega)
  rw [e₁, e₂, e₃, e₄,
    show (J {0, 2, 3} + J {0, 1, 2} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j by omega,
    show (J {1, 2, 3} + J {0, 1, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = i by omega] at hm
  rw [hm]

end Lightlike.TV
