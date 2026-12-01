import Mathlib
import Lightlike.TuraevViro.CraneYetterRootFour

/-!
# The Crane–Yetter vertex at `q = e^{iπ/4}` on the 64 local cocycle colourings

For each of the 64 colourings of the triangles of a 4-simplex by `{0, 1}` that are `ℤ/2` 2-cocycles, with the
tetrahedron colours they force, the vertex `cyVertexLoc 4` is a monomial `± √2^a ζ^b`, `ζ = e^{iπ/16}`
(`cyVertexLoc_four_0` to `cyVertexLoc_four_63`). Each identity is proved by evaluating the Kauffman–Lins theta and
tetrahedral graphs at `r = 4`, writing `√2 = ζ⁴ - ζ¹²` and reducing the powers of `ζ` by `ζ¹⁶ = -1`: since `1, ζ, …, ζ¹⁵`
are linearly independent over `ℚ`, the two sides then agree as polynomials of degree below 16.
-/

open Finset Lightlike.TV

noncomputable section

namespace Lightlike.TV

lemma qfact_four_zero : qfact 4 0 = 1 := by simp [qfact]
lemma qfact_four_one : qfact 4 1 = 1 := by simp [qfact, qnum_four_one]
lemma qfact_four_two : qfact 4 2 = Real.sqrt 2 := by simp [qfact, Finset.prod_range_succ, qnum_four_one, qnum_four_two]
lemma qfact_four_three : qfact 4 3 = Real.sqrt 2 := by
  simp [qfact, Finset.prod_range_succ, qnum_four_one, qnum_four_two, qnum_four_three]
lemma qfact_four_four : qfact 4 4 = 0 := by simp [qfact, Finset.prod_range_succ, qnum_four_four]

lemma z32_16 : zeta32 ^ 16 = -zeta32 ^ 0 := by
  rw [show 16 = 0 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_17 : zeta32 ^ 17 = -zeta32 ^ 1 := by
  rw [show 17 = 1 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_18 : zeta32 ^ 18 = -zeta32 ^ 2 := by
  rw [show 18 = 2 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_19 : zeta32 ^ 19 = -zeta32 ^ 3 := by
  rw [show 19 = 3 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_20 : zeta32 ^ 20 = -zeta32 ^ 4 := by
  rw [show 20 = 4 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_21 : zeta32 ^ 21 = -zeta32 ^ 5 := by
  rw [show 21 = 5 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_22 : zeta32 ^ 22 = -zeta32 ^ 6 := by
  rw [show 22 = 6 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_23 : zeta32 ^ 23 = -zeta32 ^ 7 := by
  rw [show 23 = 7 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_24 : zeta32 ^ 24 = -zeta32 ^ 8 := by
  rw [show 24 = 8 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_25 : zeta32 ^ 25 = -zeta32 ^ 9 := by
  rw [show 25 = 9 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_26 : zeta32 ^ 26 = -zeta32 ^ 10 := by
  rw [show 26 = 10 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_27 : zeta32 ^ 27 = -zeta32 ^ 11 := by
  rw [show 27 = 11 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_28 : zeta32 ^ 28 = -zeta32 ^ 12 := by
  rw [show 28 = 12 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_29 : zeta32 ^ 29 = -zeta32 ^ 13 := by
  rw [show 29 = 13 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_30 : zeta32 ^ 30 = -zeta32 ^ 14 := by
  rw [show 30 = 14 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_31 : zeta32 ^ 31 = -zeta32 ^ 15 := by
  rw [show 31 = 15 + 16 * 1 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_32 : zeta32 ^ 32 = zeta32 ^ 0 := by
  rw [show 32 = 0 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_33 : zeta32 ^ 33 = zeta32 ^ 1 := by
  rw [show 33 = 1 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_34 : zeta32 ^ 34 = zeta32 ^ 2 := by
  rw [show 34 = 2 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_35 : zeta32 ^ 35 = zeta32 ^ 3 := by
  rw [show 35 = 3 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_36 : zeta32 ^ 36 = zeta32 ^ 4 := by
  rw [show 36 = 4 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_37 : zeta32 ^ 37 = zeta32 ^ 5 := by
  rw [show 37 = 5 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_38 : zeta32 ^ 38 = zeta32 ^ 6 := by
  rw [show 38 = 6 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_39 : zeta32 ^ 39 = zeta32 ^ 7 := by
  rw [show 39 = 7 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_40 : zeta32 ^ 40 = zeta32 ^ 8 := by
  rw [show 40 = 8 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_41 : zeta32 ^ 41 = zeta32 ^ 9 := by
  rw [show 41 = 9 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_42 : zeta32 ^ 42 = zeta32 ^ 10 := by
  rw [show 42 = 10 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_43 : zeta32 ^ 43 = zeta32 ^ 11 := by
  rw [show 43 = 11 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_44 : zeta32 ^ 44 = zeta32 ^ 12 := by
  rw [show 44 = 12 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_45 : zeta32 ^ 45 = zeta32 ^ 13 := by
  rw [show 45 = 13 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_46 : zeta32 ^ 46 = zeta32 ^ 14 := by
  rw [show 46 = 14 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_47 : zeta32 ^ 47 = zeta32 ^ 15 := by
  rw [show 47 = 15 + 16 * 2 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_48 : zeta32 ^ 48 = -zeta32 ^ 0 := by
  rw [show 48 = 0 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_49 : zeta32 ^ 49 = -zeta32 ^ 1 := by
  rw [show 49 = 1 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_50 : zeta32 ^ 50 = -zeta32 ^ 2 := by
  rw [show 50 = 2 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_51 : zeta32 ^ 51 = -zeta32 ^ 3 := by
  rw [show 51 = 3 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_52 : zeta32 ^ 52 = -zeta32 ^ 4 := by
  rw [show 52 = 4 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_53 : zeta32 ^ 53 = -zeta32 ^ 5 := by
  rw [show 53 = 5 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_54 : zeta32 ^ 54 = -zeta32 ^ 6 := by
  rw [show 54 = 6 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_55 : zeta32 ^ 55 = -zeta32 ^ 7 := by
  rw [show 55 = 7 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_56 : zeta32 ^ 56 = -zeta32 ^ 8 := by
  rw [show 56 = 8 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_57 : zeta32 ^ 57 = -zeta32 ^ 9 := by
  rw [show 57 = 9 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_58 : zeta32 ^ 58 = -zeta32 ^ 10 := by
  rw [show 58 = 10 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_59 : zeta32 ^ 59 = -zeta32 ^ 11 := by
  rw [show 59 = 11 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_60 : zeta32 ^ 60 = -zeta32 ^ 12 := by
  rw [show 60 = 12 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_61 : zeta32 ^ 61 = -zeta32 ^ 13 := by
  rw [show 61 = 13 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_62 : zeta32 ^ 62 = -zeta32 ^ 14 := by
  rw [show 62 = 14 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_63 : zeta32 ^ 63 = -zeta32 ^ 15 := by
  rw [show 63 = 15 + 16 * 3 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_64 : zeta32 ^ 64 = zeta32 ^ 0 := by
  rw [show 64 = 0 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_65 : zeta32 ^ 65 = zeta32 ^ 1 := by
  rw [show 65 = 1 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_66 : zeta32 ^ 66 = zeta32 ^ 2 := by
  rw [show 66 = 2 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_67 : zeta32 ^ 67 = zeta32 ^ 3 := by
  rw [show 67 = 3 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_68 : zeta32 ^ 68 = zeta32 ^ 4 := by
  rw [show 68 = 4 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_69 : zeta32 ^ 69 = zeta32 ^ 5 := by
  rw [show 69 = 5 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_70 : zeta32 ^ 70 = zeta32 ^ 6 := by
  rw [show 70 = 6 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_71 : zeta32 ^ 71 = zeta32 ^ 7 := by
  rw [show 71 = 7 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_72 : zeta32 ^ 72 = zeta32 ^ 8 := by
  rw [show 72 = 8 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_73 : zeta32 ^ 73 = zeta32 ^ 9 := by
  rw [show 73 = 9 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_74 : zeta32 ^ 74 = zeta32 ^ 10 := by
  rw [show 74 = 10 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_75 : zeta32 ^ 75 = zeta32 ^ 11 := by
  rw [show 75 = 11 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_76 : zeta32 ^ 76 = zeta32 ^ 12 := by
  rw [show 76 = 12 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_77 : zeta32 ^ 77 = zeta32 ^ 13 := by
  rw [show 77 = 13 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_78 : zeta32 ^ 78 = zeta32 ^ 14 := by
  rw [show 78 = 14 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_79 : zeta32 ^ 79 = zeta32 ^ 15 := by
  rw [show 79 = 15 + 16 * 4 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_80 : zeta32 ^ 80 = -zeta32 ^ 0 := by
  rw [show 80 = 0 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_81 : zeta32 ^ 81 = -zeta32 ^ 1 := by
  rw [show 81 = 1 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_82 : zeta32 ^ 82 = -zeta32 ^ 2 := by
  rw [show 82 = 2 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_83 : zeta32 ^ 83 = -zeta32 ^ 3 := by
  rw [show 83 = 3 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_84 : zeta32 ^ 84 = -zeta32 ^ 4 := by
  rw [show 84 = 4 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_85 : zeta32 ^ 85 = -zeta32 ^ 5 := by
  rw [show 85 = 5 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_86 : zeta32 ^ 86 = -zeta32 ^ 6 := by
  rw [show 86 = 6 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_87 : zeta32 ^ 87 = -zeta32 ^ 7 := by
  rw [show 87 = 7 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_88 : zeta32 ^ 88 = -zeta32 ^ 8 := by
  rw [show 88 = 8 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_89 : zeta32 ^ 89 = -zeta32 ^ 9 := by
  rw [show 89 = 9 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_90 : zeta32 ^ 90 = -zeta32 ^ 10 := by
  rw [show 90 = 10 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_91 : zeta32 ^ 91 = -zeta32 ^ 11 := by
  rw [show 91 = 11 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_92 : zeta32 ^ 92 = -zeta32 ^ 12 := by
  rw [show 92 = 12 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_93 : zeta32 ^ 93 = -zeta32 ^ 13 := by
  rw [show 93 = 13 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_94 : zeta32 ^ 94 = -zeta32 ^ 14 := by
  rw [show 94 = 14 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num

lemma z32_95 : zeta32 ^ 95 = -zeta32 ^ 15 := by
  rw [show 95 = 15 + 16 * 5 by norm_num, pow_add, pow_mul, zeta32_pow_sixteen]; norm_num


/-- The vertex at `r = 4` on the local cocycle colouring number 0. -/
theorem cyVertexLoc_four_0 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 0 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 1. -/
theorem cyVertexLoc_four_1 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 2. -/
theorem cyVertexLoc_four_2 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 3. -/
theorem cyVertexLoc_four_3 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 4. -/
theorem cyVertexLoc_four_4 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 5. -/
theorem cyVertexLoc_four_5 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 6. -/
theorem cyVertexLoc_four_6 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 7. -/
theorem cyVertexLoc_four_7 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 8. -/
theorem cyVertexLoc_four_8 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 9. -/
theorem cyVertexLoc_four_9 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 10. -/
theorem cyVertexLoc_four_10 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 11. -/
theorem cyVertexLoc_four_11 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 12. -/
theorem cyVertexLoc_four_12 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 13. -/
theorem cyVertexLoc_four_13 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 14. -/
theorem cyVertexLoc_four_14 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 15. -/
theorem cyVertexLoc_four_15 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 16. -/
theorem cyVertexLoc_four_16 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 17. -/
theorem cyVertexLoc_four_17 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 18. -/
theorem cyVertexLoc_four_18 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 19. -/
theorem cyVertexLoc_four_19 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 20. -/
theorem cyVertexLoc_four_20 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 21. -/
theorem cyVertexLoc_four_21 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 22. -/
theorem cyVertexLoc_four_22 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 23. -/
theorem cyVertexLoc_four_23 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 24. -/
theorem cyVertexLoc_four_24 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 25. -/
theorem cyVertexLoc_four_25 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 26. -/
theorem cyVertexLoc_four_26 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 27. -/
theorem cyVertexLoc_four_27 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 28. -/
theorem cyVertexLoc_four_28 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 29. -/
theorem cyVertexLoc_four_29 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 30. -/
theorem cyVertexLoc_four_30 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 31. -/
theorem cyVertexLoc_four_31 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 0) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 32. -/
theorem cyVertexLoc_four_32 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 33. -/
theorem cyVertexLoc_four_33 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 34. -/
theorem cyVertexLoc_four_34 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 35. -/
theorem cyVertexLoc_four_35 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 36. -/
theorem cyVertexLoc_four_36 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 37. -/
theorem cyVertexLoc_four_37 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 38. -/
theorem cyVertexLoc_four_38 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 12 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 39. -/
theorem cyVertexLoc_four_39 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 40. -/
theorem cyVertexLoc_four_40 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 41. -/
theorem cyVertexLoc_four_41 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 42. -/
theorem cyVertexLoc_four_42 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 43. -/
theorem cyVertexLoc_four_43 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 44. -/
theorem cyVertexLoc_four_44 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 10 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 45. -/
theorem cyVertexLoc_four_45 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 46. -/
theorem cyVertexLoc_four_46 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 47. -/
theorem cyVertexLoc_four_47 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 0) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 12 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 48. -/
theorem cyVertexLoc_four_48 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 49. -/
theorem cyVertexLoc_four_49 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 50. -/
theorem cyVertexLoc_four_50 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 51. -/
theorem cyVertexLoc_four_51 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 52. -/
theorem cyVertexLoc_four_52 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 53. -/
theorem cyVertexLoc_four_53 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 10 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 54. -/
theorem cyVertexLoc_four_54 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 0) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 12 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 55. -/
theorem cyVertexLoc_four_55 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 0) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 0)
    (hI0 : I 0 = 1) (hI1 : I 1 = 1) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 56. -/
theorem cyVertexLoc_four_56 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 57. -/
theorem cyVertexLoc_four_57 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 58. -/
theorem cyVertexLoc_four_58 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 59. -/
theorem cyVertexLoc_four_59 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 0) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 60. -/
theorem cyVertexLoc_four_60 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 10 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 61. -/
theorem cyVertexLoc_four_61 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 0) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 0) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 1) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 62. -/
theorem cyVertexLoc_four_62 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 0) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 0) (h124 : J {1, 2, 4} = 0) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 1) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 1) (hI4 : I 4 = 1) :
    cyVertexLoc 4 J I = (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * zeta32 ^ 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


/-- The vertex at `r = 4` on the local cocycle colouring number 63. -/
theorem cyVertexLoc_four_63 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h012 : J {0, 1, 2} = 1) (h013 : J {0, 1, 3} = 1) (h014 : J {0, 1, 4} = 1) (h023 : J {0, 2, 3} = 1) (h024 : J {0, 2, 4} = 1) (h034 : J {0, 3, 4} = 1) (h123 : J {1, 2, 3} = 1) (h124 : J {1, 2, 4} = 1) (h134 : J {1, 3, 4} = 1) (h234 : J {2, 3, 4} = 1)
    (hI0 : I 0 = 0) (hI1 : I 1 = 0) (hI2 : I 2 = 0) (hI3 : I 3 = 0) (hI4 : I 4 = 0) :
    cyVertexLoc 4 J I = (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 1 * zeta32 ^ 12 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hz := zeta32_ne_zero
  simp only [cyVertexLoc, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234, hI0, hI1, hI2, hI3, hI4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_five, Matrix.cons_val, qHalf_four, Rbr_four]
  norm_num [qAdm, Lightlike.Pentagon.Tri, tlTet, tlTheta, tlDelta, qfact_four_zero, qfact_four_one, qfact_four_two,
    qfact_four_three, qfact_four_four, qnum_four_one, qnum_four_two, qnum_four_three, qnum_four_four,
    Fin.prod_univ_four, Fin.prod_univ_three]
  try field_simp
  try simp only [sqrt_two_eq_zeta32]
  try ring_nf
  try simp only [z32_16, z32_17, z32_18, z32_19, z32_20, z32_21, z32_22, z32_23, z32_24, z32_25, z32_26, z32_27, z32_28, z32_29, z32_30, z32_31, z32_32, z32_33, z32_34, z32_35, z32_36, z32_37, z32_38, z32_39, z32_40, z32_41, z32_42, z32_43, z32_44, z32_45, z32_46, z32_47, z32_48, z32_49, z32_50, z32_51, z32_52, z32_53, z32_54, z32_55, z32_56, z32_57, z32_58, z32_59, z32_60, z32_61, z32_62, z32_63, z32_64, z32_65, z32_66, z32_67, z32_68, z32_69, z32_70, z32_71, z32_72, z32_73, z32_74, z32_75, z32_76, z32_77, z32_78, z32_79, z32_80, z32_81, z32_82, z32_83, z32_84, z32_85, z32_86, z32_87, z32_88, z32_89, z32_90, z32_91, z32_92, z32_93, z32_94, z32_95]
  try ring_nf


end Lightlike.TV
