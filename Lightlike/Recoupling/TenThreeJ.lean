import Lightlike.Recoupling.Simplex

/-!
# The contraction of ten 3j symbols over the 4-simplex is the 15j symbol

The 4-valent intertwiner `fourJ` is a normalised pair of 3j symbols joined by one index. Dropping
the normalisation `√(k + 1)` leaves `fourJ3`, two 3j symbols joined by one index. Contracting five
such pairs, one per vertex of the 4-simplex, along the ten edges of `K₅` is a contraction of ten
3j symbols (two per vertex), `tenThreeJSimplex`. It differs from `fifteenJSimplex` by the product
of the five normalisations, so it is the 15j symbol of the first kind itself:

`tenThreeJSimplex = {15j}(a, b, c)`, `a = (i₀, j₀₂, i₂, j₂₄, i₄)`,
`b = (j₁₄, i₁, j₁₃, i₃, j₀₃)`, `c = (j₀₁, j₁₂, j₂₃, j₃₄, j₀₄)`.

## Main results

- `fourJ3`, `fourJ_eq_sqrt_mul_fourJ3`: the unnormalised intertwiner, and `fourJ = √(k+1) · fourJ3`.
- `tenThreeJSimplex`: the contraction of ten 3j symbols over the 4-simplex.
- `fifteenJSimplex_eq_mul_tenThreeJ`: `fifteenJSimplex = Π_a √(i_a + 1) · tenThreeJSimplex`.
- `tenThreeJSimplex_eq`: `tenThreeJSimplex = fifteenJ a b c`, for all spins.
-/

open PhyslibAlpha.Sl2 Finset Lightlike.Pentagon

namespace Lightlike.Recoupling

/-- The **unnormalised 4-valent intertwiner**: two 3j symbols joined by one index (doubled spins and
projections), `Σ_μ (-1)^((k - μ)/2) (j₁ j₂ k; m₁ m₂ μ) (k j₃ j₄; -μ m₃ m₄)`. -/
noncomputable def fourJ3 (j₁ j₂ j₃ j₄ k : ℕ) (m₁ m₂ m₃ m₄ : ℤ) : ℝ :=
  ∑ μ ∈ Icc (-(k : ℤ)) k,
    (-1 : ℝ) ^ (((k : ℤ) - μ) / 2) * threeJ j₁ j₂ k m₁ m₂ μ * threeJ k j₃ j₄ (-μ) m₃ m₄

/-- The normalised intertwiner is `√(k + 1)` times the unnormalised one. -/
lemma fourJ_eq_sqrt_mul_fourJ3 (j₁ j₂ j₃ j₄ k : ℕ) (m₁ m₂ m₃ m₄ : ℤ) :
    fourJ j₁ j₂ j₃ j₄ k m₁ m₂ m₃ m₄ =
      Real.sqrt ((k : ℝ) + 1) * fourJ3 j₁ j₂ j₃ j₄ k m₁ m₂ m₃ m₄ := rfl

/-- The **contraction of ten 3j symbols over the 4-simplex**: the contraction `fifteenJSimplex` of
five 4-valent intertwiners on `K₅`, with each normalised intertwiner replaced by the pair of 3j
symbols joined by one index (`fourJ3`, two 3j symbols per vertex, doubled units). Edge `ab`
(`a < b`) has spin `j_ab`, projection `m_ab` at `a` and `-m_ab` at `b`, and sign
`(-1)^(j_ab - m_ab)`; the pair at vertex `a` has legs `a+1, a+2, a+3, a+4` (mod 5) and virtual spin
`i_a` on the leg pair `(a+1, a+2)`. -/
noncomputable def tenThreeJSimplex
    (j₀₁ j₀₂ j₀₃ j₀₄ j₁₂ j₁₃ j₁₄ j₂₃ j₂₄ j₃₄ i₀ i₁ i₂ i₃ i₄ : ℕ) : ℝ :=
  ∑ m₀₁ ∈ Icc (-(j₀₁ : ℤ)) j₀₁, ∑ m₀₂ ∈ Icc (-(j₀₂ : ℤ)) j₀₂, ∑ m₀₃ ∈ Icc (-(j₀₃ : ℤ)) j₀₃,
  ∑ m₀₄ ∈ Icc (-(j₀₄ : ℤ)) j₀₄, ∑ m₁₂ ∈ Icc (-(j₁₂ : ℤ)) j₁₂, ∑ m₁₃ ∈ Icc (-(j₁₃ : ℤ)) j₁₃,
  ∑ m₁₄ ∈ Icc (-(j₁₄ : ℤ)) j₁₄, ∑ m₂₃ ∈ Icc (-(j₂₃ : ℤ)) j₂₃, ∑ m₂₄ ∈ Icc (-(j₂₄ : ℤ)) j₂₄,
  ∑ m₃₄ ∈ Icc (-(j₃₄ : ℤ)) j₃₄,
    edgeSign j₀₁ m₀₁ * edgeSign j₀₂ m₀₂ * edgeSign j₀₃ m₀₃ * edgeSign j₀₄ m₀₄ *
      edgeSign j₁₂ m₁₂ * edgeSign j₁₃ m₁₃ * edgeSign j₁₄ m₁₄ * edgeSign j₂₃ m₂₃ *
      edgeSign j₂₄ m₂₄ * edgeSign j₃₄ m₃₄ *
    (fourJ3 j₀₁ j₀₂ j₀₃ j₀₄ i₀ m₀₁ m₀₂ m₀₃ m₀₄ *
      fourJ3 j₁₂ j₁₃ j₁₄ j₀₁ i₁ m₁₂ m₁₃ m₁₄ (-m₀₁) *
      fourJ3 j₂₃ j₂₄ j₀₂ j₁₂ i₂ m₂₃ m₂₄ (-m₀₂) (-m₁₂) *
      fourJ3 j₃₄ j₀₃ j₁₃ j₂₃ i₃ m₃₄ (-m₀₃) (-m₁₃) (-m₂₃) *
      fourJ3 j₀₄ j₁₄ j₂₄ j₃₄ i₄ (-m₀₄) (-m₁₄) (-m₂₄) (-m₃₄))

/-- **The 4-simplex contraction of normalised intertwiners is the product of the five
normalisations times the contraction of ten 3j symbols**:
`fifteenJSimplex = √(i₀+1) ⋯ √(i₄+1) · tenThreeJSimplex`. The constant factor comes out of each of
the ten sums in turn. -/
theorem fifteenJSimplex_eq_mul_tenThreeJ
    (j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4 : ℕ) :
    fifteenJSimplex j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4 =
      Real.sqrt ((i0 : ℝ) + 1) * Real.sqrt ((i1 : ℝ) + 1) * Real.sqrt ((i2 : ℝ) + 1) *
        Real.sqrt ((i3 : ℝ) + 1) * Real.sqrt ((i4 : ℝ) + 1) *
        tenThreeJSimplex j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4 := by
  unfold fifteenJSimplex tenThreeJSimplex
  rw [mul_sum]
  refine sum_congr rfl fun m01 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m02 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m03 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m04 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m12 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m13 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m14 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m23 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m24 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m34 _ => ?_
  simp only [fourJ_eq_sqrt_mul_fourJ3]
  ring

/-- **The contraction of ten 3j symbols over the 4-simplex is the 15j symbol of the first kind**
(doubled units): `tenThreeJSimplex = {15j}(a, b, c)` with rows `a = (i₀, j₀₂, i₂, j₂₄, i₄)`,
`b = (j₁₄, i₁, j₁₃, i₃, j₀₃)`, `c = (j₀₁, j₁₂, j₂₃, j₃₄, j₀₄)`, for all spins. The normalisation
`Π_a √(i_a + 1)` of the intertwiners in `fifteenJSimplex_eq` is a positive factor and cancels. -/
theorem tenThreeJSimplex_eq (j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4 : ℕ) :
    tenThreeJSimplex j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4 =
      fifteenJ ![i0, j02, i2, j24, i4] ![j14, i1, j13, i3, j03] ![j01, j12, j23, j34, j04] := by
  have h := fifteenJSimplex_eq j01 j02 j03 j04 j12 j13 j14 j23 j24 j34 i0 i1 i2 i3 i4
  rw [fifteenJSimplex_eq_mul_tenThreeJ, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h
  have hpos : 0 < Real.sqrt ((i0 : ℝ) + 1) * Real.sqrt ((i1 : ℝ) + 1) * Real.sqrt ((i2 : ℝ) + 1) *
      Real.sqrt ((i3 : ℝ) + 1) * Real.sqrt ((i4 : ℝ) + 1) := by positivity
  exact mul_left_cancel₀ hpos.ne' h

end Lightlike.Recoupling
