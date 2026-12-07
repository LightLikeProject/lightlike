import Lightlike.TuraevViro.Star33Cut1RSchur
import Lightlike.TuraevViro.Star33BeforeCY

/-!
# The glued host before the 3-3 move with the cut words as guests

The band operator of the cut of `1̂` (`midX1Q`) and the cut word at `1̂` (`net15jCut1RQ`) have the same Schur values,
for any crossing coefficient of a Temperley–Lieb family (`mtr_midX1Q_eq_net15jCut1RQ`,
`schurCoef_midX1Q_eq_net15jCut1RQ`), also flipped at a root of unity (`schurCoef_flip_midX1Q_eq_net15jCut1RQ`). So the
host cut at `0̂` and `1̂` with the flipped and the inverted guest has the same closed value with the cut words in place of
the band operators (`closedVal_net15jCut01_glue_root_standin`), and so has the glued host `01245` before the move
(`closedVal_star33BeforeWord_eq_S`, with the stand-in word `star33BeforeWordS`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

section core

variable {k : Type*} [Field k]

/-- **The band operator and the cut word of `1̂` have the same traces against the dumbbells.** -/
theorem mtr_midX1Q_eq_net15jCut1RQ (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i j e : ℕ}
    (he : J {2, 3, 4} + J {0, 2, 4} - 2 * i = e) (he' : J {0, 3, 4} + J {0, 2, 3} - 2 * j = e)
    (hi1 : i ≤ J {2, 3, 4}) (hi2 : i ≤ J {0, 2, 4}) (hj1 : j ≤ J {0, 3, 4}) (hj2 : j ≤ J {0, 2, 3})
    (hd : ∀ m, m < max (J {2, 3, 4}) (J {0, 2, 4}) → chebD (loopVal (a ^ 2)) m ≠ 0)
    (hde : ∀ m, m < e → chebD (loopVal (a ^ 2)) m ≠ 0) :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * midX1Q a c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) =
      mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * net15jCut1RQ (a ^ 2) c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) := by
  rw [mtr_Wop_net15jCut1RQ_Vop J I a hTL hT he he' hi1 hi2 hj1 hj2 hd hde]
  have hi : i = (J {2, 3, 4} + J {0, 2, 4} - e) / 2 := by omega
  have hj : j = (J {0, 3, 4} + J {0, 2, 3} - e) / 2 := by omega
  rw [hi, hj]
  exact mtr_midX1Q_gen a hTL J I hT e (by unfold IsTriad; omega) (by unfold IsTriad; omega)

/-- **The band operator and the cut word of `1̂` have the same Schur coefficients** in every channel `i` matched by a
channel `j` of the upper legs. -/
theorem schurCoef_midX1Q_eq_net15jCut1RQ (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i j : ℕ}
    (hi1 : i ≤ J {2, 3, 4}) (hi2 : i ≤ J {0, 2, 4}) (hj1 : j ≤ J {0, 3, 4}) (hj2 : j ≤ J {0, 2, 3})
    (hch : J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j)
    (hd : ∀ m, m < max (J {2, 3, 4}) (J {0, 2, 4}) → chebD (loopVal (a ^ 2)) m ≠ 0)
    (hde : ∀ m, m < J {2, 3, 4} + J {0, 2, 4} - 2 * i → chebD (loopVal (a ^ 2)) m ≠ 0) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (midX1Q a c J I) i =
      schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (net15jCut1RQ (a ^ 2) c J I) i := by
  unfold schurCoef
  rw [show (J {0, 3, 4} + J {0, 2, 3} - (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) / 2 = j by omega,
    mtr_midX1Q_eq_net15jCut1RQ a hTL J I hT rfl hch.symm hi1 hi2 hj1 hj2 hd hde]

/-- The cut word at `1̂` does not read the colour of `1̂`. -/
lemma net15jCut1RQ_update1 (q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    (net15jCut1RQ q c J (Function.update I 1 x) : Module.End k (ModelSpace k)) = net15jCut1RQ q c J I := rfl

end core

section glue

variable {r : ℕ} {θ₀ : ℝ}

/-- **The flipped band operator and the flipped cut word of `1̂` have the same Schur coefficients** in the labels of
the slot `0̂` of the host, at a root of unity. -/
theorem schurCoef_flip_midX1Q_eq_net15jCut1RQ (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ)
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
      schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4})
        (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ (qE θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
          reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) i := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hXc : ∀ w, EntryCont (J {2, 3, 4} + J {1, 2, 4} + w) (J {1, 3, 4} + J {1, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_self J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hM' : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_net15jCut1RQ J' I' (qE θ) ((aHalf θ : ℂˣ) : ℂ) hT'
    rw [e₁, e₂, e₃, e₄] at h
    exact h.cast_counts (add_comm _ _) rfl
  have hXc' : ∀ w, EntryCont (J {2, 3, 4} + J {1, 2, 4} + w) (J {1, 3, 4} + J {1, 2, 3} + w)
      (fun θ => (net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    ((entryCont_net15jCut1R J' I' θ₀ w hd hJr hIr hT').congr fun θ => by
      rw [net15jCut1R_eq_net15jCut1RQ, aHalf_sq]).cast_counts (by rw [e₂, e₁]; ring) (by rw [e₄, e₃])
  have hJa := hJ {1, 2, 4}; have hJb := hJ {2, 3, 4}; have hJc := hJ {1, 2, 3}; have hJd := hJ {1, 3, 4}
  unfold schurCoef
  have hf := mtr_flip_root hθ₀ hr (a := J {2, 3, 4}) (b := J {1, 2, 4}) (c := J {1, 3, 4}) (d := J {1, 2, 3})
    (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hM hXc
  have hf' := mtr_flip_root hθ₀ hr (a := J {2, 3, 4}) (b := J {1, 2, 4}) (c := J {1, 3, 4}) (d := J {1, 2, 3})
    (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hM' hXc'
  rw [show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by omega] at hf hf'
  rw [show (J {1, 2, 3} + J {1, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega, hf, hf']
  have hc := mtr_midX1Q_eq_net15jCut1RQ (k := ℂ) (aHalf θ₀) (isTL_eA (aHalf θ₀)) J' I' hT' (i := i) (j := j)
    (e := J {1, 2, 4} + J {2, 3, 4} - 2 * i) (by rw [e₂, e₁]; omega) (by rw [e₄, e₃]; omega)
    (by rw [e₂]; exact hib) (by rw [e₁]; exact hia) (by rw [e₄]; exact hjd) (by rw [e₃]; exact hjc)
    (fun m hm => by
      rw [aHalf_sq]
      exact hd m (lt_of_lt_of_le hm (max_le ((hJ' _).trans (by omega)) ((hJ' _).trans (by omega)))))
    (fun m hm => by rw [aHalf_sq]; exact hd m (by omega))
  rw [e₁, e₂, e₃, e₄, aHalf_sq] at hc
  rw [hc]

/-- **The host cut at `0̂` and `1̂` with the cut words of `1̂` as guests**: with the flipped guest in `0̂` and the
inverted guest in `1̂`, the closed glued host is the same with the cut words `net15jCut1RQ` in place of the band
operators `midX1Q`, at a root of unity of level `r ≥ 3`. -/
theorem closedVal_net15jCut01_glue_root_standin (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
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
      closedVal (net15jCut01 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) *
          (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ (qE θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
            reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) *
          Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))
        (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * net15jCut1RQ (qE θ₀) ((aHalf θ₀ : ℂ))⁻¹ J'' I'' *
          Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) := by
  have hr : 2 ≤ r := by omega
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hJr'' : ∀ s, J'' s ≤ r - 1 := fun s => (hJ'' s).trans (by omega)
  have hIr'' : ∀ m, I'' m ≤ r - 1 := fun m => (hI'' m).trans (by omega)
  -- the flipped guests at `0̂`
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
  have hM' : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_net15jCut1RQ J' I' (qE θ) ((aHalf θ : ℂˣ) : ℂ) hT'
    rwa [e₁, e₂, e₃, e₄] at h
  have hX' : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4})
      (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) := fun θ =>
    ((hM' θ).cast_counts (n' := J {1, 2, 4} + J {2, 3, 4}) (m' := J {1, 2, 3} + J {1, 3, 4}) rfl (by ring)).reflect
  have hXc' : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w)
      (fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul (((entryCont_net15jCut1R J' I' θ₀ w hd hJr' hIr' hT').congr fun θ => by
      rw [net15jCut1R_eq_net15jCut1RQ, aHalf_sq]).cast_counts
      (n' := J {1, 2, 4} + J {2, 3, 4} + w) (m' := J {1, 2, 3} + J {1, 3, 4} + w)
      (by rw [e₁, e₂]) (by rw [e₄, e₃]; ring))).mul (entryCont_reflectOp _ w θ₀)
  -- the inverted guests at `1̂`
  have hY : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' hT''
    rwa [f₁, f₂, f₃, f₄, aHalf_sq] at h
  have hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_inv J'' I'' hT'' hJr'' hIr'' hd w).cast_counts (by rw [f₁, f₂]) (by rw [f₃, f₄])
  have hY' : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (net15jCut1RQ (qE θ) ((aHalf θ : ℂ))⁻¹ J'' I'') := by
    intro θ
    have h := isTLWord_net15jCut1RQ J'' I'' (qE θ) ((aHalf θ : ℂ))⁻¹ hT''
    rw [f₁, f₂, f₃, f₄] at h
    exact h.cast_counts (add_comm _ _) rfl
  have hYc' : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jCut1RQ (qE θ) ((aHalf θ : ℂ))⁻¹ J'' I'' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    ((entryCont_net15jCut1RQ_inv J'' I'' θ₀ w hd hJr'' hIr'' hT'').congr fun θ => by
      rw [Units.val_inv_eq_inv_val]).cast_counts (by rw [f₁, f₂]; ring) (by rw [f₃, f₄])
  rw [closedVal_net15jCut01_glue2_gen hθ₀ hr3 J I hJ hI hT
      (X := fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4}))
      (Y := fun θ => midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') hX hXc hY hYc,
    closedVal_net15jCut01_glue2_gen hθ₀ hr3 J I hJ hI hT
      (X := fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ (qE θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4}))
      (Y := fun θ => net15jCut1RQ (qE θ) ((aHalf θ : ℂ))⁻¹ J'' I'') hX' hXc' hY' hYc']
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hjc : j ≤ J {0, 3, 4} := by have := min_le_left (J {0, 3, 4}) (J {0, 2, 3}); omega
    have hjd : j ≤ J {0, 2, 3} := by have := min_le_right (J {0, 3, 4}) (J {0, 2, 3}); omega
    have hs := schurCoef_midX1Q_eq_net15jCut1RQ (k := ℂ) (aHalf θ₀) (isTL_eA_inv (aHalf θ₀)) J'' I'' hT''
      (i := i) (j := j) (by rw [f₁]; exact hia) (by rw [f₂]; exact hib) (by rw [f₃]; exact hjc)
      (by rw [f₄]; exact hjd) (by rw [f₁, f₂, f₃, f₄]; exact hch)
      (fun m hm => by
        rw [aHalf_sq]
        exact hd m (lt_of_lt_of_le hm (max_le ((hJ'' _).trans (by omega)) ((hJ'' _).trans (by omega)))))
      (fun m hm => by rw [aHalf_sq]; exact hd m (by rw [f₁, f₂] at hm; omega))
    rw [f₁, f₂, f₃, f₄, aHalf_sq] at hs
    rw [hs]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j' hj' => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hi' hj'
    split_ifs with hch'
    · rw [schurCoef_flip_midX1Q_eq_net15jCut1RQ hθ₀ hr J hJ J' I' hJ' hI' hT' e₁ e₂ e₃ e₄
        (by have := min_le_left (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_left (J {1, 2, 3}) (J {1, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 3}) (J {1, 3, 4}); omega) hch' hi'.2]
    · rfl
  · rfl

end glue

section star

variable {r : ℕ}

/-- **The stand-in glued host `01245` before the move**: the word `star33BeforeWord` with the band operators `midX1Q`
of the guests replaced by the cut words `net15jCut1RQ` with the same crossing coefficients. -/
noncomputable def star33BeforeWordS (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  net15jCut01 (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁))
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 3}) (revJ (locCol v01245 c₁) {1, 3, 4}) *
      (reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 3} + revJ (locCol v01245 c₁) {1, 3, 4}) *
        net15jCut1RQ (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ) (revJ (locCol v01234 c₁))
          (revI (locTet v01234 c₁)) *
        reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 4} + revJ (locCol v01245 c₁) {2, 3, 4})) *
      Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {2, 3, 4}))
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 3}) *
      net15jCut1RQ (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (revJ (locCol v01235 c₁))
        (revI (locTet v01235 c₁)) *
      Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {2, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 4}))

/-- **The glued host `01245` before the move and its stand-in have the same closed value**, for every colouring of the
star within the level that admits the glued host, `r ≥ 3`. -/
theorem closedVal_star33BeforeWord_eq_S (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
    closedVal (star33BeforeWord r c₁) = closedVal (star33BeforeWordS r c₁) := by
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hc₀ : ∀ F, star33ColB c₁ z0 y0 F ≤ r - 2 := by
    intro F; simp only [star33ColB, Function.update_apply]; split_ifs
    · exact hz0'
    · exact hy0'
    · exact hc₁ F
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  have key := closedVal_net15jCut01_glue_root_standin (θ₀ := -(Real.pi / r)) (Or.inr rfl) hr3
    (revJ (locCol v01245 c₁)) (revI (locTet v01245 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
    (net15jAdmissible_of_qAdm (net15jQAdm_rev hNA))
    (revJ (locCol v01234 c₁)) (revI (locTet v01234 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
    (net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)) e₁ e₂ e₃ e₄
    (revJ (locCol v01235 c₁)) (revI (locTet v01235 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
    (net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)) f₁ f₂ f₃ f₄
  rw [hIA, hIB, hIC] at key
  simp only [net15jCut01_update, midX1Q_update1, net15jCut1RQ_update1] at key
  unfold star33BeforeWord star33BeforeWordS
  exact key

end star

end Lightlike.TV
