import Mathlib
import Lightlike.TuraevViro.CraneYetterThreeWeight
import Lightlike.TuraevViro.CraneYetterWeightFourGlobal

/-!
# The Crane–Yetter vertex at `r = 3` as a table of six bits

On a local colouring of a 4-simplex by `{0, 1}` with the theta parities of its five tetrahedra, the integer sign
`cy3Eps` and the exponent `cy3Exp` of the vertex at `r = 3` (`cyVertexLoc_three`) are functions of the six colours
through the vertex `0` (`cy3_bits`, `cy3_of_parity`), tabulated in `vtx3Sg` and `vtx3E`; on a 4-simplex of any complex
they are functions of `simpBits` (`cy3_locJ_of_parity`), as the vertex at `r = 4` (`cyVertexAt_four_of_parity`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-- The sign of the vertex at `r = 3` on the local cocycle with the bit index `n` (`bitIdx`). -/
def vtx3Sg (n : ℕ) : ℤ := ([1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1] : List ℤ).getD n 0

/-- The exponent of `q^{1/2}` of the vertex at `r = 3` on the local cocycle with the bit index `n`. -/
def vtx3E (n : ℕ) : ℤ := ([0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 3, 0, 0, -3, 6, 0, 0, 0, 0, 3, -3, 0, 0, 6, 0, 0, 3, 0, 0, -3, 6, 0, 0, 0, 0, 3, -3, 0, 0, 6] : List ℤ).getD n 0

/-- **The vertex at `r = 3` on a local cocycle** given by six bits: its tabulated sign and exponent. -/
theorem cy3_bits (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x0 x1 x2 x3 x4 x5 : ℕ)
    (b0 : x0 ≤ 1) (b1 : x1 ≤ 1) (b2 : x2 ≤ 1) (b3 : x3 ≤ 1) (b4 : x4 ≤ 1) (b5 : x5 ≤ 1)
    (h012 : J {0, 1, 2} = x0) (h013 : J {0, 1, 3} = x1) (h014 : J {0, 1, 4} = x2) (h023 : J {0, 2, 3} = x3)
    (h024 : J {0, 2, 4} = x4) (h034 : J {0, 3, 4} = x5)
    (h123 : J {1, 2, 3} = ((x0 + x1 + x3) % 2)) (h124 : J {1, 2, 4} = ((x0 + x2 + x4) % 2))
    (h134 : J {1, 3, 4} = ((x1 + x2 + x5) % 2)) (h234 : J {2, 3, 4} = ((x3 + x4 + x5) % 2))

    (hI0 : I 0 = ((((x3 + x4 + x5) % 2) + ((x0 + x2 + x4) % 2)) % 2)) (hI1 : I 1 = ((((x3 + x4 + x5) % 2) + x4) % 2)) (hI2 : I 2 = ((((x1 + x2 + x5) % 2) + x2) % 2)) (hI3 : I 3 = ((((x0 + x2 + x4) % 2) + x2) % 2)) (hI4 : I 4 = ((((x0 + x1 + x3) % 2) + x1) % 2)) :
    cy3Eps J I = vtx3Sg (bitIdx x0 x1 x2 x3 x4 x5) ∧ cy3Exp J I = vtx3E (bitIdx x0 x1 x2 x3 x4 x5) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b0 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b1 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b2 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b3 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b4 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b5 with rfl | rfl <;>
  norm_num at h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4 <;>
  simp only [cy3Eps, cy3Exp, cyA, cyB, cyC, cyS, cyP, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234,
    hI0, hI1, hI2, hI3, hI4] <;>
  decide +kernel

/-- **The vertex at `r = 3` on a colouring of a 4-simplex by `{0, 1}` with the theta parities** of its five
tetrahedra: the tabulated sign and exponent of its six bits through the vertex `0`. -/
theorem cy3_of_parity (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ012 : J {0, 1, 2} ≤ 1) (hJ013 : J {0, 1, 3} ≤ 1) (hJ014 : J {0, 1, 4} ≤ 1) (hJ023 : J {0, 2, 3} ≤ 1) (hJ024 : J {0, 2, 4} ≤ 1) (hJ034 : J {0, 3, 4} ≤ 1) (hJ123 : J {1, 2, 3} ≤ 1) (hJ124 : J {1, 2, 4} ≤ 1) (hJ134 : J {1, 3, 4} ≤ 1) (hJ234 : J {2, 3, 4} ≤ 1)
    (hI0 : I 0 ≤ 1) (hI1 : I 1 ≤ 1) (hI2 : I 2 ≤ 1) (hI3 : I 3 ≤ 1) (hI4 : I 4 ≤ 1)
    (p0a : (I 0 + J {2, 3, 4} + J {1, 2, 4}) % 2 = 0) (p0b : (I 0 + J {1, 3, 4} + J {1, 2, 3}) % 2 = 0) (p1a : (I 1 + J {2, 3, 4} + J {0, 2, 4}) % 2 = 0) (p1b : (I 1 + J {0, 3, 4} + J {0, 2, 3}) % 2 = 0) (p2a : (I 2 + J {1, 3, 4} + J {0, 1, 4}) % 2 = 0) (p2b : (I 2 + J {0, 3, 4} + J {0, 1, 3}) % 2 = 0) (p3a : (I 3 + J {1, 2, 4} + J {0, 1, 4}) % 2 = 0) (p3b : (I 3 + J {0, 2, 4} + J {0, 1, 2}) % 2 = 0) (p4a : (I 4 + J {1, 2, 3} + J {0, 1, 3}) % 2 = 0) (p4b : (I 4 + J {0, 2, 3} + J {0, 1, 2}) % 2 = 0) :
    cy3Eps J I = vtx3Sg (bitIdx (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 2, 3}) (J {0, 2, 4})
      (J {0, 3, 4})) ∧
    cy3Exp J I = vtx3E (bitIdx (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 2, 3}) (J {0, 2, 4})
      (J {0, 3, 4})) := by
  have e123 : J {1, 2, 3} = ((J {0, 1, 2}) + (J {0, 1, 3}) + (J {0, 2, 3})) % 2 := by
    have h := par_dep (hI4) (hJ123) (hJ013) (hJ023) (hJ012) p4a p4b
    rw [h]; congr 1; ring
  have e124 : J {1, 2, 4} = ((J {0, 1, 2}) + (J {0, 1, 4}) + (J {0, 2, 4})) % 2 := by
    have h := par_dep (hI3) (hJ124) (hJ014) (hJ024) (hJ012) p3a p3b
    rw [h]; congr 1; ring
  have e134 : J {1, 3, 4} = ((J {0, 1, 3}) + (J {0, 1, 4}) + (J {0, 3, 4})) % 2 := by
    have h := par_dep (hI2) (hJ134) (hJ014) (hJ034) (hJ013) p2a p2b
    rw [h]; congr 1; ring
  have e234 : J {2, 3, 4} = ((J {0, 2, 3}) + (J {0, 2, 4}) + (J {0, 3, 4})) % 2 := by
    have h := par_dep (hI1) (hJ234) (hJ024) (hJ034) (hJ023) p1a p1b
    rw [h]; congr 1; ring
  exact cy3_bits J I _ _ _ _ _ _ hJ012 hJ013 hJ014 hJ023 hJ024 hJ034 rfl rfl rfl rfl rfl rfl
    e123 e124 e134 e234
    (by rw [par_forced hI0 hJ234 hJ124 p0a, e234, e124]) (by rw [par_forced hI1 hJ234 hJ024 p1a, e234]) (by rw [par_forced hI2 hJ134 hJ014 p2a, e134]) (by rw [par_forced hI3 hJ124 hJ014 p3a, e124]) (by rw [par_forced hI4 hJ123 hJ013 p4a, e123])



variable {V : Type*} [LinearOrder V]

/-- **The vertex of a 4-simplex `s` of any complex at `r = 3`**, on a colouring by `{0, 1}` whose five tetrahedra of `s`
satisfy the theta parities: the tabulated sign and exponent of its six bits through its lowest vertex. -/
theorem cy3_locJ_of_parity (col : Finset V → ℕ) (hc : ∀ f, col f ≤ 1) {s : Finset V} (h : #s = 5)
    (hpar : ∀ m : Fin 5, ∀ h4 : #(s.erase (s.orderEmbOfFin h m)) = 4,
      (col (s.erase (s.orderEmbOfFin h m)) + col ((s.erase (s.orderEmbOfFin h m)).erase
          ((s.erase (s.orderEmbOfFin h m)).orderEmbOfFin h4 0)) +
        col ((s.erase (s.orderEmbOfFin h m)).erase ((s.erase (s.orderEmbOfFin h m)).orderEmbOfFin h4 2))) % 2 = 0 ∧
      (col (s.erase (s.orderEmbOfFin h m)) + col ((s.erase (s.orderEmbOfFin h m)).erase
          ((s.erase (s.orderEmbOfFin h m)).orderEmbOfFin h4 1)) +
        col ((s.erase (s.orderEmbOfFin h m)).erase ((s.erase (s.orderEmbOfFin h m)).orderEmbOfFin h4 3))) % 2 = 0)  :
    cy3Eps (locJ col s h) (locI col s h) = vtx3Sg (simpBits col s) ∧
      cy3Exp (locJ col s h) (locI col s h) = vtx3E (simpBits col s) := by
  unfold simpBits
  rw [dite_eq_left h]
  exact cy3_of_parity (fun F => col (F.map (s.orderEmbOfFin h).toEmbedding))
    (fun m => col (s.erase (s.orderEmbOfFin h m))) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
    (hc _) (hc _) (hc _) (hc _) (hc _)
    (by have hh := (hpar 0 (card_erase_five h 0)).1; rw [face_map h 0 0, face_map h 0 2, loc_face_0_0, loc_face_0_2] at hh; exact hh)
    (by have hh := (hpar 0 (card_erase_five h 0)).2; rw [face_map h 0 1, face_map h 0 3, loc_face_0_1, loc_face_0_3] at hh; exact hh)
    (by have hh := (hpar 1 (card_erase_five h 1)).1; rw [face_map h 1 0, face_map h 1 2, loc_face_1_0, loc_face_1_2] at hh; exact hh)
    (by have hh := (hpar 1 (card_erase_five h 1)).2; rw [face_map h 1 1, face_map h 1 3, loc_face_1_1, loc_face_1_3] at hh; exact hh)
    (by have hh := (hpar 2 (card_erase_five h 2)).1; rw [face_map h 2 0, face_map h 2 2, loc_face_2_0, loc_face_2_2] at hh; exact hh)
    (by have hh := (hpar 2 (card_erase_five h 2)).2; rw [face_map h 2 1, face_map h 2 3, loc_face_2_1, loc_face_2_3] at hh; exact hh)
    (by have hh := (hpar 3 (card_erase_five h 3)).1; rw [face_map h 3 0, face_map h 3 2, loc_face_3_0, loc_face_3_2] at hh; exact hh)
    (by have hh := (hpar 3 (card_erase_five h 3)).2; rw [face_map h 3 1, face_map h 3 3, loc_face_3_1, loc_face_3_3] at hh; exact hh)
    (by have hh := (hpar 4 (card_erase_five h 4)).1; rw [face_map h 4 0, face_map h 4 2, loc_face_4_0, loc_face_4_2] at hh; exact hh)
    (by have hh := (hpar 4 (card_erase_five h 4)).2; rw [face_map h 4 1, face_map h 4 3, loc_face_4_1, loc_face_4_3] at hh; exact hh)

end Lightlike.TV
