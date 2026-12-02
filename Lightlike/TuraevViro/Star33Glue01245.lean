import Lightlike.TuraevViro.Star33Cut34
import Lightlike.TuraevViro.Star33SlotGlue
import Lightlike.TuraevViro.Star33Cut4Cont

/-!
# Gluing in both slots of the host cut at `3̂` and `4̂` at a root of unity

The host `net15jCut34` is, around its slot of `3̂`, the costate `net15jCut34Top` (everything above, with the slot of `4̂`
inside) over the cups `net15jCutBot3`; around its slot of `4̂`, the caps `net15jCutTop4` over the state
`net15jCut34Bot` (everything below, with the slot of `3̂` inside) (`net15jCut34_eq_top`, `net15jCut34_eq_bot`). Both
are words with continuous entries for continuous words in the other slot. So the gluing in a slot of any closed word
(`closedVal_slot_glue_root_schur`) applies in each slot in turn: with `Q X Q` in the slot of `3̂` and `Q Y Q` in the slot
of `4̂`, the closed host is the double sum over the channels of the two slots of the products of the bubble coefficients
and the Schur coefficients of `X` and `Y`, times the host with the channels in the slots (`closedVal_net15jCut34_glue2`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section parts

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The host cut at `3̂` and `4̂` above the slot of `3̂`, with `Y` in the slot of `4̂`. -/
noncomputable def net15jCut34Top (Y : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop4 a J * sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) Y * net15jCutMid4 a J I *
    nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (2 * J {0, 2, 4} + J {0, 1, 2}) (net15jCutTop3Low a J I)

/-- The host cut at `3̂` and `4̂` below the slot of `4̂`, with `X` in the slot of `3̂`. -/
noncomputable def net15jCut34Bot (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutMid4 a J I * nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (2 * J {0, 2, 4} + J {0, 1, 2}) (net15jCutTop3Low a J I) *
    sh (J {0, 2, 4}) X * net15jCutBot3 a J

theorem net15jCut34_eq_top (X Y : Module.End k (ModelSpace k)) :
    net15jCut34 a J I X Y = net15jCut34Top a J I Y * sh (J {0, 2, 4}) X * net15jCutBot3 a J := by
  simp only [net15jCut34, net15jCut34Top, mul_assoc]

theorem net15jCut34_eq_bot (X Y : Module.End k (ModelSpace k)) :
    net15jCut34 a J I X Y =
      net15jCutTop4 a J * sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) Y * net15jCut34Bot a J I X := by
  simp only [net15jCut34, net15jCut34Bot, mul_assoc]

theorem isTLWord_net15jCut34Top (hT : Net15jAdmissible J I) {Y : Module.End k (ModelSpace k)}
    (hY : IsTLWord (a ^ 2) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) Y) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) +
      (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) 0 (net15jCut34Top a J I Y) := by
  have hL := isTLWord_net15jCutTop3Low (k := k) a J I hT
  have hT4 := isTLWord_net15jCutTop4 (k := k) a J
  obtain ⟨_, t2, _, t2', _, _, _, _, _, _⟩ := hT
  have hM := isTLWord_net15jCutMid4 (k := k) a J I t2' t2
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have l : IsTLWord q (h + (h + A) + (i + c + 2 * j + h)) (h + h + (A + c + E + F + D + G))
      (sh (2 * h + A) (net15jCutTop3Low a J I)) :=
    (hL.sh (2 * h + A)).cast_counts (by omega) (by omega)
  have cp : IsTLWord q (h + h + (A + c + E + F + D + G)) (A + c + E + F + D + G) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + c + E + F + D + G) (by omega) h).cast_counts (by omega) rfl
  have m : IsTLWord q (A + c + E + F + D + G) (A + 2 * B + 2 * D + (B + E) + G) (net15jCutMid4 a J I) :=
    hM.cast_counts (by omega) rfl
  have y : IsTLWord q (A + 2 * B + 2 * D + (B + E) + G) (A + 2 * B + 2 * D + (A + G) + G)
      (sh (A + 2 * B + 2 * D) Y) :=
    ((hY.sh (A + 2 * B + 2 * D)).widen G).cast_counts (by omega) (by omega)
  exact ((((hT4.mul y).mul m).mul cp).mul l)

theorem isTLWord_net15jCut34Bot (hT : Net15jAdmissible J I) {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) X) :
    IsTLWord (a ^ 2) 0 (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) +
      J {0, 2, 3}) (net15jCut34Bot a J I X) := by
  have hB := isTLWord_net15jCutBot3 (k := k) a J
  have hL := isTLWord_net15jCutTop3Low (k := k) a J I hT
  obtain ⟨_, t2, _, t2', _, _, _, _, _, _⟩ := hT
  have hM := isTLWord_net15jCutMid4 (k := k) a J I t2' t2
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have x : IsTLWord q (h + (i + c) + (i + c + 2 * j + h)) (h + (h + A) + (i + c + 2 * j + h)) (sh h X) :=
    ((hX.sh h).widen (i + c + 2 * j + h)).cast_counts (by omega) (by omega)
  have l : IsTLWord q (h + (h + A) + (i + c + 2 * j + h)) (h + h + (A + c + E + F + D + G))
      (sh (2 * h + A) (net15jCutTop3Low a J I)) :=
    (hL.sh (2 * h + A)).cast_counts (by omega) (by omega)
  have cp : IsTLWord q (h + h + (A + c + E + F + D + G)) (A + c + E + F + D + G) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + c + E + F + D + G) (by omega) h).cast_counts (by omega) rfl
  have m : IsTLWord q (A + c + E + F + D + G) (A + 2 * B + 2 * D + (B + E) + G) (net15jCutMid4 a J I) :=
    hM.cast_counts (by omega) rfl
  exact (((m.mul cp).mul l).mul x).mul hB

end parts

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCut34Top (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) {Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hYc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Y θ₀) (w : ℕ) :
    EntryCont (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) +
      (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => net15jCut34Top (aHalf θ) J I (Y θ)) θ₀ := by
  have hL := entryCont_net15jCutTop3Low J I θ₀ w hd hJ hI hT
  have hT4 := entryCont_net15jCutTop4 J θ₀ w
  obtain ⟨_, t2, _, t2', _, _, _, _, _, _⟩ := hT
  have hM := entryCont_net15jCutMid4 J I θ₀ hd hJ hI t2' t2 w
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have l := (hL.sh (2 * h + A)).cast_counts (show _ = h + (h + A) + (i + c + 2 * j + h) + w by omega)
    (show _ = h + h + (A + c + E + F + D + G) + w by omega)
  have cp := (entryCont_nestCap' (l := 0) (m := A + c + E + F + D + G + w) (by omega) θ₀ h).cast_counts
    (show _ = h + h + (A + c + E + F + D + G) + w by omega) rfl
  have m := hM.cast_counts (show _ = A + c + E + F + D + G + w by omega) rfl
  have y := ((hYc (G + w)).sh (A + 2 * B + 2 * D)).cast_counts
    (show _ = A + 2 * B + 2 * D + (B + E) + G + w by omega)
    (show _ = A + 2 * B + 2 * D + (A + G) + G + w by omega)
  refine ((((hT4.mul y).mul m).mul cp).mul l).congr fun θ => ?_
  simp only [net15jCut34Top, aHalf_sq]
  rfl

theorem entryCont_net15jCut34Bot (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) X θ₀) (w : ℕ) :
    EntryCont w (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => net15jCut34Bot (aHalf θ) J I (X θ)) θ₀ := by
  have hB := entryCont_net15jCutBot3 J θ₀ w
  have hL := entryCont_net15jCutTop3Low J I θ₀ w hd hJ hI hT
  obtain ⟨_, t2, _, t2', _, _, _, _, _, _⟩ := hT
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have hM := entryCont_net15jCutMid4 J I θ₀ hd hJ hI t2' t2 w
  have x := ((hXc (i + c + 2 * j + h + w)).sh h).cast_counts
    (show _ = h + (i + c) + (i + c + 2 * j + h) + w by omega)
    (show _ = h + (h + A) + (i + c + 2 * j + h) + w by omega)
  have l := (hL.sh (2 * h + A)).cast_counts (show _ = h + (h + A) + (i + c + 2 * j + h) + w by omega)
    (show _ = h + h + (A + c + E + F + D + G) + w by omega)
  have cp := (entryCont_nestCap' (l := 0) (m := A + c + E + F + D + G + w) (by omega) θ₀ h).cast_counts
    (show _ = h + h + (A + c + E + F + D + G) + w by omega) rfl
  have m := hM.cast_counts (show _ = A + c + E + F + D + G + w by omega) rfl
  refine ((((m.mul cp).mul l).mul x).mul (hB.cast_counts rfl (by omega))).congr fun θ => ?_
  simp only [net15jCut34Bot, aHalf_sq]
  rfl

end cont

section glue

variable {r : ℕ} {θ₀ : ℝ}

lemma isTLWord_QXQ (q : ℂˣ) {a b c d : ℕ} {X : Module.End ℂ (ModelSpace ℂ)} (hX : IsTLWord q (a + b) (c + d) X) :
    IsTLWord q (a + b) (c + d) (Qab q c d * X * Qab q a b) :=
  ((isTLWord_Qab q c d).mul hX).mul (isTLWord_Qab q a b)

lemma entryCont_QXQ (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c d : ℕ} (ha' : a ≤ r - 2) (hb' : b ≤ r - 2)
    (hc' : c ≤ r - 2) (hd'' : d ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hXc : ∀ w, EntryCont (a + b + w) (c + d + w) X θ₀) (w : ℕ) :
    EntryCont (a + b + w) (c + d + w) (fun θ => Qab (qE θ) c d * X θ * Qab (qE θ) a b) θ₀ :=
  ((entryCont_Qab (N := c + d + w) (by omega) θ₀ fun j hj => hθ₀.chebD_ne hr (by
      have := max_le hc' hd''; omega)).mul (hXc w)).mul
    (entryCont_Qab (N := a + b + w) (by omega) θ₀ fun j hj => hθ₀.chebD_ne hr (by
      have := max_le ha' hb'; omega))

/-- **Gluing in both slots of the host cut at `3̂` and `4̂` at the root of unity**: with `Q X Q` in the slot of `3̂`
(lower legs `(124, 014)`, upper legs `(024, 012)`) and `Q Y Q` in the slot of `4̂` (lower legs `(013, 123)`, upper legs
`(012, 023)`), for continuous families of words `X`, `Y`, the closed host is the sum over the channels `(i, j)` of `3̂`
(outer) and `(i', j')` of `4̂` (inner) with matching colours of the bubble coefficients and the Schur coefficients of
`X` and `Y`, times the host with the channels in the slots. -/
theorem closedVal_net15jCut34_glue2 (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (h124 : 1 ≤ J {1, 2, 4}) (h014 : 1 ≤ J {0, 1, 4}) (h024 : 1 ≤ J {0, 2, 4})
    (h012 : 1 ≤ J {0, 1, 2}) (h013 : 1 ≤ J {0, 1, 3}) (h123 : 1 ≤ J {1, 2, 3}) (h023 : 1 ≤ J {0, 2, 3})
    {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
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
  rw [net15jCut34_eq_top, closedVal_slot_glue_root_schur hθ₀ hr h124 h014 h024 h012 (hJ _) (hJ _) (hJ _) (hJ _)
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
    have key := closedVal_slot_glue_root_schur hθ₀ hr h013 h123 h012 h023 (hJ _) (hJ _) (hJ _) (hJ _)
      hTw4 hBw4 hTc4 hBc4 hY hYc
    rw [← net15jCut34_eq_top, net15jCut34_eq_bot, key]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [← net15jCut34_eq_bot]
    · rfl
  · rfl

end glue

end Lightlike.TV
