import Lightlike.TuraevViro.Star33AfterCYUnfold
import Lightlike.TuraevViro.Star33GlueGen3
import Lightlike.TuraevViro.LadderCoefTL
import Lightlike.TuraevViro.HexagonRoot

/-!
# The terms of the 3-3 star around `345` against the glued host

For a colouring `c₁` of the star with `345` and `2345` coloured, `star33ColT c₁ z y` colours `0345` by `z` and `1345`
by `y`. The three vertices of the star at `star33ColT c₁ z y` are the networks of the glued host `01345`: the host
`01345` with `I 3 = z`, `I 4 = y`, the guest `02345` with crossings inverted and `I 3 = z`, the guest `12345` with
`I 3 = y`, in reversed colourings at `q = e^{-iπ/r}`, or `0` off the admissible colourings (`star33_vertexA`,
`star33_vertexB`, `star33_vertexC`). Their admissibility is a part not involving `z, y` and the admissibility of `z` at the
slot of `0345` (`star33Slot3`) and of `y` at the slot of `1345` (`star33Slot4`) (`star33_adm_A`, `star33_adm_B`,
`star33_adm_C`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ}

/-- The colouring `c₁` with `0345` coloured `z` and `1345` coloured `y`. -/
def star33ColT (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update c₁ {1, 3, 4, 5} y) {0, 3, 4, 5} z

/-- `z` is admissible at the slot of `0345`: with the faces `034, 045` and `035, 345`. -/
def star33Slot3 (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) : Prop :=
  qAdm r (c₁ {0, 3, 4}) (c₁ {0, 4, 5}) z ∧ qAdm r (c₁ {0, 3, 5}) (c₁ {3, 4, 5}) z

/-- `y` is admissible at the slot of `1345`: with the faces `145, 134` and `345, 135`. -/
def star33Slot4 (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) : Prop :=
  qAdm r (c₁ {1, 4, 5}) (c₁ {1, 3, 4}) y ∧ qAdm r (c₁ {3, 4, 5}) (c₁ {1, 3, 5}) y

instance (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) : Decidable (star33Slot3 r c₁ z) := by
  unfold star33Slot3; infer_instance

instance (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) : Decidable (star33Slot4 r c₁ y) := by
  unfold star33Slot4; infer_instance

lemma injective_v01345 : Function.Injective v01345 := by decide
lemma injective_v02345 : Function.Injective v02345 := by decide
lemma injective_v12345 : Function.Injective v12345 := by decide

lemma locCol_colT (v : Fin 5 → Fin 6) (hv : Function.Injective v) (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ)
    (F : Finset (Fin 5)) (hF : #F = 3) : locCol v (star33ColT c₁ z y) F = locCol v c₁ F := by
  rw [star33ColT, locCol_update_tet v hv _ (by decide) _ F hF, locCol_update_tet v hv _ (by decide) _ F hF]

lemma locTet_A_colT (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v01345 (star33ColT c₁ z y) = Function.update (Function.update (locTet v01345 c₁) 0 y) 1 z := by
  rw [star33ColT, locTet_01345_0345, locTet_01345_1345]

lemma locTet_B_colT (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v02345 (star33ColT c₁ z y) = Function.update (locTet v02345 c₁) 1 z := by
  rw [star33ColT, locTet_02345_0345, locTet_02345_1345]

lemma locTet_C_colT (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v12345 (star33ColT c₁ z y) = Function.update (locTet v12345 c₁) 1 y := by
  rw [star33ColT, locTet_12345_0345, locTet_12345_1345]

/-! ### The faces of the three 4-simplices in global labels -/

lemma faces_A (c : Finset (Fin 6) → ℕ) :
    locCol v01345 c {2, 3, 4} = c {3, 4, 5} ∧ locCol v01345 c {0, 2, 4} = c {0, 3, 5} ∧
    locCol v01345 c {0, 3, 4} = c {0, 4, 5} ∧ locCol v01345 c {0, 2, 3} = c {0, 3, 4} ∧
    locCol v01345 c {1, 2, 4} = c {1, 3, 5} ∧ locCol v01345 c {1, 2, 3} = c {1, 3, 4} ∧
    locCol v01345 c {1, 3, 4} = c {1, 4, 5} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma faces_B (c : Finset (Fin 6) → ℕ) :
    locCol v02345 c {2, 3, 4} = c {3, 4, 5} ∧ locCol v02345 c {0, 2, 4} = c {0, 3, 5} ∧
    locCol v02345 c {0, 3, 4} = c {0, 4, 5} ∧ locCol v02345 c {0, 2, 3} = c {0, 3, 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma faces_C (c : Finset (Fin 6) → ℕ) :
    locCol v12345 c {2, 3, 4} = c {3, 4, 5} ∧ locCol v12345 c {0, 2, 4} = c {1, 3, 5} ∧
    locCol v12345 c {0, 3, 4} = c {1, 4, 5} ∧ locCol v12345 c {0, 2, 3} = c {1, 3, 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma faces_revA (c : Finset (Fin 6) → ℕ) :
    star33RevJ v01345 c {1, 2, 4} = c {0, 3, 4} ∧ star33RevJ v01345 c {0, 1, 4} = c {0, 4, 5} ∧
    star33RevJ v01345 c {0, 2, 4} = c {0, 3, 5} ∧ star33RevJ v01345 c {0, 1, 2} = c {3, 4, 5} ∧
    star33RevJ v01345 c {0, 1, 3} = c {1, 4, 5} ∧ star33RevJ v01345 c {1, 2, 3} = c {1, 3, 4} ∧
    star33RevJ v01345 c {0, 2, 3} = c {1, 3, 5} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [star33RevJ, revJ, locCol] <;> congr 1 <;> decide

/-! ### Admissibility of the three vertices -/

/-- The host `01345`: a part away from `0345, 1345`, and the two slots. -/
theorem star33_adm_A (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    Net15jQAdm r (locCol v01345 c₁) (Function.update (Function.update (locTet v01345 c₁) 0 y) 1 z) ↔
      Net15jQAdmOff01 r (locCol v01345 c₁) (locTet v01345 c₁) ∧ star33Slot3 r c₁ z ∧ star33Slot4 r c₁ y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := faces_A c₁
  rw [net15jQAdm_iff_off01, net15jQAdmOff01_update]
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 5) ≠ 1 by decide), a1, a2, a3, a4, a5, a6,
    a7, star33Slot3, star33Slot4]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h0, ⟨qAdm_swap.mp h4, qAdm_swap.mp h3⟩, ⟨qAdm_swap.mp h2, qAdm_swap.mp h1⟩⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h0, ⟨qAdm_swap.mp h4, qAdm_swap.mp h3⟩, qAdm_swap.mp h2, qAdm_swap.mp h1⟩

/-- The guest `02345`: a part away from `0345`, and the slot of `0345`. -/
theorem star33_adm_B (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) :
    Net15jQAdm r (locCol v02345 c₁) (Function.update (locTet v02345 c₁) 1 z) ↔
      Net15jQAdmOff1 r (locCol v02345 c₁) (locTet v02345 c₁) ∧ star33Slot3 r c₁ z := by
  obtain ⟨b1, b2, b3, b4⟩ := faces_B c₁
  rw [net15jQAdm_iff_off1, net15jQAdmOff1_update]
  simp only [Function.update_self, b1, b2, b3, b4, star33Slot3]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, qAdm_swap.mp h2, qAdm_swap.mp h1⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, qAdm_swap.mp h2, qAdm_swap.mp h1⟩

/-- The guest `12345`: a part away from `1345`, and the slot of `1345`. -/
theorem star33_adm_C (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) :
    Net15jQAdm r (locCol v12345 c₁) (Function.update (locTet v12345 c₁) 1 y) ↔
      Net15jQAdmOff1 r (locCol v12345 c₁) (locTet v12345 c₁) ∧ star33Slot4 r c₁ y := by
  obtain ⟨c1, c2, c3, c4⟩ := faces_C c₁
  rw [net15jQAdm_iff_off1, net15jQAdmOff1_update]
  simp only [Function.update_self, c1, c2, c3, c4, star33Slot4]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2, h1⟩

end Lightlike.TV
