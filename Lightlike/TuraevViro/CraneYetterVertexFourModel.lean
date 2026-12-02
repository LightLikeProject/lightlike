import Mathlib
import Lightlike.TuraevViro.CraneYetterVertexFour

/-!
# The Crane–Yetter vertex at `q = e^{iπ/4}` as a function of six bits

A `ℤ/2` 2-cocycle on the triangles of a 4-simplex is determined by its six values `x₀, …, x₅` on the triangles
`012, 013, 014, 023, 024, 034` through the vertex `0` (the cocycle conditions on the four tetrahedra through `0` give
the other four triangles), and the tetrahedron colours are forced by the theta parities. On such a colouring
`cyVertexLoc 4` is the tabulated monomial `vtx4Sg · √2^{vtx4A} · ζ^{vtx4B}` (`cyVertexLoc_four_bits`), from the 64 local
identities `cyVertexLoc_four_k`.
-/

open Finset Lightlike.TV

noncomputable section

namespace Lightlike.TV

/-- The index `x₀ + 2x₁ + … + 32x₅` of six bits. -/
def bitIdx (x0 x1 x2 x3 x4 x5 : ℕ) : ℕ := x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5

/-- The sign of the vertex at `r = 4` on the local cocycle with bit index `n`. -/
def vtx4Sg (n : ℕ) : ℤ := ([1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1] : List ℤ).getD n 0

/-- The power of `√2` of the vertex at `r = 4` on the local cocycle with bit index `n`. -/
def vtx4A (n : ℕ) : ℕ := ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 1] : List ℕ).getD n 0

/-- The power of `ζ = e^{iπ/16}` of the vertex at `r = 4` on the local cocycle with bit index `n`. -/
def vtx4B (n : ℕ) : ℕ := ([0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 12, 0, 0, 0, 0, 6, 10, 0, 0, 12, 0, 0, 6, 0, 0, 10, 12, 0, 0, 0, 0, 6, 10, 0, 0, 12] : List ℕ).getD n 0

/-- **The vertex at `r = 4` on a local cocycle, as a function of its six bits through the vertex `0`.** -/
theorem cyVertexLoc_four_bits (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x0 x1 x2 x3 x4 x5 : ℕ)
    (b0 : x0 ≤ 1) (b1 : x1 ≤ 1) (b2 : x2 ≤ 1) (b3 : x3 ≤ 1) (b4 : x4 ≤ 1) (b5 : x5 ≤ 1)
    (h012 : J {0, 1, 2} = x0) (h013 : J {0, 1, 3} = x1) (h014 : J {0, 1, 4} = x2) (h023 : J {0, 2, 3} = x3)
    (h024 : J {0, 2, 4} = x4) (h034 : J {0, 3, 4} = x5)
    (h123 : J {1, 2, 3} = ((x0 + x1 + x3) % 2)) (h124 : J {1, 2, 4} = ((x0 + x2 + x4) % 2))
    (h134 : J {1, 3, 4} = ((x1 + x2 + x5) % 2)) (h234 : J {2, 3, 4} = ((x3 + x4 + x5) % 2))

    (hI0 : I 0 = ((((x3 + x4 + x5) % 2) + ((x0 + x2 + x4) % 2)) % 2)) (hI1 : I 1 = ((((x3 + x4 + x5) % 2) + x4) % 2)) (hI2 : I 2 = ((((x1 + x2 + x5) % 2) + x2) % 2)) (hI3 : I 3 = ((((x0 + x2 + x4) % 2) + x2) % 2)) (hI4 : I 4 = ((((x0 + x1 + x3) % 2) + x1) % 2)) :
    cyVertexLoc 4 J I = ((vtx4Sg (bitIdx x0 x1 x2 x3 x4 x5) : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (vtx4A (bitIdx x0 x1 x2 x3 x4 x5)) *
      zeta32 ^ (vtx4B (bitIdx x0 x1 x2 x3 x4 x5)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b0 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b1 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b2 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b3 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b4 with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b5 with rfl | rfl <;>
  norm_num at h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4 ⊢ <;>
  simp only [bitIdx, vtx4Sg, vtx4A, vtx4B] <;> norm_num <;>
  first
  | (rw [cyVertexLoc_four_0 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_32 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_16 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_48 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_8 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_40 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_24 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_56 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_4 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_36 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_20 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_52 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_12 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_44 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_28 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_60 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_2 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_34 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_18 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_50 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_10 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_42 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_26 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_58 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_6 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_38 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_22 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_54 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_14 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_46 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_30 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_62 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_1 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_33 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_17 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_49 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_9 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_41 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_25 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_57 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_5 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_37 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_21 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_53 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_13 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_45 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_29 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_61 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_3 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_35 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_19 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_51 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_11 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_43 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_27 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_59 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_7 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_39 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_23 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_55 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_15 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_47 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_31 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)
  | (rw [cyVertexLoc_four_63 J I h012 h013 h014 h023 h024 h034 h123 h124 h134 h234 hI0 hI1 hI2 hI3 hI4]; norm_num; done)

/-- Two theta parities through the same tetrahedron colour give the third face of a cocycle. -/
lemma par_dep {i a p q r : ℕ} (hi : i ≤ 1) (ha : a ≤ 1) (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (h1 : (i + a + p) % 2 = 0) (h2 : (i + q + r) % 2 = 0) :
    a = (p + q + r) % 2 := by
  interval_cases i <;> interval_cases a <;> interval_cases p <;> interval_cases q <;> interval_cases r <;> simp_all

/-- A theta parity forces the tetrahedron colour. -/
lemma par_forced {i a b : ℕ} (hi : i ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (h : (i + a + b) % 2 = 0) : i = (a + b) % 2 := by
  interval_cases i <;> interval_cases a <;> interval_cases b <;> simp_all


/-- **The vertex at `r = 4` on a colouring of a 4-simplex by `{0, 1}` with the theta parities** of its five
tetrahedra: the tabulated monomial of its six bits through the vertex `0`. -/
theorem cyVertexLoc_four_of_parity (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ012 : J {0, 1, 2} ≤ 1) (hJ013 : J {0, 1, 3} ≤ 1) (hJ014 : J {0, 1, 4} ≤ 1) (hJ023 : J {0, 2, 3} ≤ 1) (hJ024 : J {0, 2, 4} ≤ 1) (hJ034 : J {0, 3, 4} ≤ 1) (hJ123 : J {1, 2, 3} ≤ 1) (hJ124 : J {1, 2, 4} ≤ 1) (hJ134 : J {1, 3, 4} ≤ 1) (hJ234 : J {2, 3, 4} ≤ 1)
    (hI0 : I 0 ≤ 1) (hI1 : I 1 ≤ 1) (hI2 : I 2 ≤ 1) (hI3 : I 3 ≤ 1) (hI4 : I 4 ≤ 1)
    (p0a : (I 0 + J {2, 3, 4} + J {1, 2, 4}) % 2 = 0) (p0b : (I 0 + J {1, 3, 4} + J {1, 2, 3}) % 2 = 0) (p1a : (I 1 + J {2, 3, 4} + J {0, 2, 4}) % 2 = 0) (p1b : (I 1 + J {0, 3, 4} + J {0, 2, 3}) % 2 = 0) (p2a : (I 2 + J {1, 3, 4} + J {0, 1, 4}) % 2 = 0) (p2b : (I 2 + J {0, 3, 4} + J {0, 1, 3}) % 2 = 0) (p3a : (I 3 + J {1, 2, 4} + J {0, 1, 4}) % 2 = 0) (p3b : (I 3 + J {0, 2, 4} + J {0, 1, 2}) % 2 = 0) (p4a : (I 4 + J {1, 2, 3} + J {0, 1, 3}) % 2 = 0) (p4b : (I 4 + J {0, 2, 3} + J {0, 1, 2}) % 2 = 0) :
    cyVertexLoc 4 J I = ((vtx4Sg (bitIdx (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 2, 3}) (J {0, 2, 4})
        (J {0, 3, 4})) : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (vtx4A (bitIdx (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4})
        (J {0, 2, 3}) (J {0, 2, 4}) (J {0, 3, 4}))) * zeta32 ^ (vtx4B (bitIdx (J {0, 1, 2}) (J {0, 1, 3})
        (J {0, 1, 4}) (J {0, 2, 3}) (J {0, 2, 4}) (J {0, 3, 4}))) := by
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
  exact cyVertexLoc_four_bits J I _ _ _ _ _ _ hJ012 hJ013 hJ014 hJ023 hJ024 hJ034 rfl rfl rfl rfl rfl rfl
    e123 e124 e134 e234
    (by rw [par_forced hI0 hJ234 hJ124 p0a, e234, e124]) (by rw [par_forced hI1 hJ234 hJ024 p1a, e234]) (by rw [par_forced hI2 hJ134 hJ014 p2a, e134]) (by rw [par_forced hI3 hJ124 hJ014 p3a, e124]) (by rw [par_forced hI4 hJ123 hJ013 p4a, e123])


end Lightlike.TV
