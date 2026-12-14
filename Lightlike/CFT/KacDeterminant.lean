import Lightlike.CFT.Virasoro

/-!
# The Kac determinant at levels 1 and 2

Let `V` be a module of the Virasoro algebra with a contravariant bilinear form `B`, `B(Lₙ x, y) = B(x, L₋ₙ y)`
(`IsContravariant`), and `v ∈ V` a highest-weight vector of central charge `c` and weight `h`: `Lₙ v = 0` for `n > 0`,
`L₀ v = h v`, `C v = c v` (`IsHighestWeight`). Over a field of characteristic zero, from the Virasoro relations
alone:

* level 1: `B(L₋₁ v, L₋₁ v) = 2h B(v, v)` (`gram_level_one`);
* level 2, in the basis `L₋₂ v, L₋₁² v`: `B(L₋₂ v, L₋₂ v) = (4h + c/2) B(v, v)`, `B(L₋₂ v, L₋₁² v) = B(L₋₁² v, L₋₂ v) =
  6h B(v, v)` and `B(L₋₁² v, L₋₁² v) = 4h(1 + 2h) B(v, v)` (`gram_level_two`), so the Gram determinant is
  `2(16h³ - 10h² + 2h²c + hc) B(v, v)² = 2h(16h² + 2(c - 5)h + c) B(v, v)²` (`det_gram_level_two`).

This is the computation of Ginsparg, *Applied conformal field theory*, §4.2, eq. (4.4b), for a highest-weight state with
`⟨h|h⟩ = 1`; it holds in every module with a contravariant form. The Verma module of highest weight `(c, h)` with its
Shapovalov form is one: it is constructed in `Lightlike.CFT.Verma`, which applies these results to it for every `c, h`
(`verma_det_gram_level_two`). Trust check: for every `c` the level-2 determinant factors as
`32 h (h - h₊)(h - h₋)` with `h± = (5 - c ± s)/16` for a square root `s` of `(1 - c)(25 - c)`, the weights `h₁,₂` and
`h₂,₁` of the Kac table (`det_gram_level_two_factor`; for real `c ≤ 1`, `det_gram_level_two_factor_real`).
-/

namespace Lightlike.CFT

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule (virasoro K) V]
  [LieModule K (virasoro K) V]

/-- `v` is a **highest-weight vector** of central charge `c` and weight `h`: `Lₙ v = 0` for `n > 0`, `L₀ v = h v` and
`C v = c v`. -/
structure IsHighestWeight (v : V) (c h : K) : Prop where
  lie_pos : ∀ n : ℤ, 0 < n → ⁅virL K n, v⁆ = 0
  lie_zero : ⁅virL K 0, v⁆ = h • v
  lie_C : ⁅virC K, v⁆ = c • v

/-- A bilinear form on a Virasoro module is **contravariant** when `Lₙ` is adjoint to `L₋ₙ`: `B(Lₙ x, y) = B(x, L₋ₙ y)`. -/
def IsContravariant (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ (n : ℤ) (x y : V), B ⁅virL K n, x⁆ y = B x ⁅virL K (-n), y⁆

omit [CharZero K] in
/-- The commutator of two generators acting on a vector. -/
lemma virL_lie_virL_lie (m n : ℤ) (x : V) :
    ⁅virL K m, ⁅virL K n, x⁆⁆ =
      ((m - n : ℤ) : K) • ⁅virL K (m + n), x⁆ + (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) • ⁅virC K, x⁆ +
        ⁅virL K n, ⁅virL K m, x⁆⁆ := by
  rw [leibniz_lie, lie_virL, add_lie, smul_lie, smul_lie]

section hw

variable {v : V} {c h : K} (hv : IsHighestWeight v c h)
include hv

omit [CharZero K] in
lemma hw_L0_Lm1 : ⁅virL K 0, ⁅virL K (-1), v⁆⁆ = (h + 1) • ⁅virL K (-1), v⁆ := by
  rw [virL_lie_virL_lie, hv.lie_zero, lie_smul]
  norm_num
  module

lemma hw_L1_Lm1 : ⁅virL K 1, ⁅virL K (-1), v⁆⁆ = (2 * h) • v := by
  rw [virL_lie_virL_lie, hv.lie_pos 1 one_pos, lie_zero]
  norm_num [hv.lie_zero]
  module

omit [CharZero K] in
lemma hw_L2_Lm1 : ⁅virL K 2, ⁅virL K (-1), v⁆⁆ = 0 := by
  rw [virL_lie_virL_lie, hv.lie_pos 2 two_pos, lie_zero]
  norm_num [hv.lie_pos 1 one_pos]

omit [CharZero K] in
lemma hw_L1_Lm2 : ⁅virL K 1, ⁅virL K (-2), v⁆⁆ = (3 : K) • ⁅virL K (-1), v⁆ := by
  rw [virL_lie_virL_lie, hv.lie_pos 1 one_pos, lie_zero]
  norm_num

lemma hw_L2_Lm2 : ⁅virL K 2, ⁅virL K (-2), v⁆⁆ = (4 * h + c / 2) • v := by
  rw [virL_lie_virL_lie, hv.lie_pos 2 two_pos, lie_zero]
  norm_num [hv.lie_zero, hv.lie_C]
  module

lemma hw_L1_Lm1Lm1 :
    ⁅virL K 1, ⁅virL K (-1), ⁅virL K (-1), v⁆⁆⁆ = (4 * h + 2) • ⁅virL K (-1), v⁆ := by
  rw [virL_lie_virL_lie, hw_L1_Lm1 hv]
  norm_num [hw_L0_Lm1 hv]
  module

lemma hw_L2_Lm1Lm1 : ⁅virL K 2, ⁅virL K (-1), ⁅virL K (-1), v⁆⁆⁆ = (6 * h) • v := by
  rw [virL_lie_virL_lie, hw_L2_Lm1 hv]
  norm_num [hw_L1_Lm1 hv]
  module

end hw

variable {B : V →ₗ[K] V →ₗ[K] K}

/-- **The Gram matrix at level 1**: `B(L₋₁ v, L₋₁ v) = 2h B(v, v)`. -/
theorem gram_level_one (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    B ⁅virL K (-1), v⁆ ⁅virL K (-1), v⁆ = 2 * h * B v v := by
  rw [hB, neg_neg, hw_L1_Lm1 hv, map_smul, smul_eq_mul]

/-- **The Gram matrix at level 2** in the basis `L₋₂ v`, `L₋₁² v`: `4h + c/2`, `6h`, `6h`, `4h(1 + 2h)` times `B(v, v)`
(Ginsparg §4.2). -/
theorem gram_level_two (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    B ⁅virL K (-2), v⁆ ⁅virL K (-2), v⁆ = (4 * h + c / 2) * B v v ∧
    B ⁅virL K (-2), v⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ = 6 * h * B v v ∧
    B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-2), v⁆ = 6 * h * B v v ∧
    B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ = 4 * h * (1 + 2 * h) * B v v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB, neg_neg, hw_L2_Lm2 hv, map_smul, smul_eq_mul]
  · rw [hB, neg_neg, hw_L2_Lm1Lm1 hv, map_smul, smul_eq_mul]
  · rw [hB, neg_neg, hw_L1_Lm2 hv, map_smul, smul_eq_mul, gram_level_one hB hv]; ring
  · rw [hB, neg_neg, hw_L1_Lm1Lm1 hv, map_smul, smul_eq_mul, gram_level_one hB hv]; ring

/-- **The Kac determinant at level 2**: the Gram determinant in the basis `L₋₂ v`, `L₋₁² v` is
`2(16h³ - 10h² + 2h²c + hc) B(v, v)²` (Ginsparg, eq. (4.4b), with `⟨h|h⟩ = 1`). -/
theorem det_gram_level_two (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    Matrix.det !![B ⁅virL K (-2), v⁆ ⁅virL K (-2), v⁆, B ⁅virL K (-2), v⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆;
      B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-2), v⁆,
      B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆] =
      2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) * B v v ^ 2 := by
  obtain ⟨g1, g2, g3, g4⟩ := gram_level_two hB hv
  rw [Matrix.det_fin_two_of, g1, g2, g3, g4]
  ring

/-- **Trust check: the zeros of the level-2 determinant are the Kac weights.** For every `c` and every square root
`s` of `(1 - c)(25 - c)`, `2(16h³ - 10h² + 2h²c + hc) = 32 h (h - h₊)(h - h₋)` with `h± = (5 - c ± s)/16`, over
any field of characteristic zero (for real `c ≤ 1`, `s = √((1 - c)(25 - c))`, as in `det_gram_level_two_factor_real`). -/
theorem det_gram_level_two_factor {c h s : K} (hs : s ^ 2 = (1 - c) * (25 - c)) :
    2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) =
      32 * h * (h - (5 - c + s) / 16) * (h - (5 - c - s) / 16) := by
  linear_combination (h / 8) * hs

/-- The real case of `det_gram_level_two_factor`: for real `c ≤ 1` the square root is `√((1 - c)(25 - c))`. -/
theorem det_gram_level_two_factor_real {c : ℝ} (hc : c ≤ 1) (h : ℝ) :
    2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) =
      32 * h * (h - (5 - c + √((1 - c) * (25 - c))) / 16) * (h - (5 - c - √((1 - c) * (25 - c))) / 16) :=
  det_gram_level_two_factor (Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)))

/-! ### Non-vacuity -/

/-- The one-dimensional trivial module of the Virasoro algebra. -/
abbrev virTriv (K : Type*) [Field K] := TrivialLieModule K (virasoro K) K

omit [CharZero K] in
/-- **Non-vacuity in the simplest module**: in the trivial module, `1` is a highest-weight vector of central charge and
weight `0`, and the product `B(x, y) = xy` is a contravariant form with `B(1, 1) = 1`. The models for every `c, h` are
the Verma modules with their Shapovalov forms, in `Lightlike.CFT.Verma` (`vermaVac_isHighestWeight`,
`vermaShap_isContravariant`). -/
theorem triv_highestWeight_contravariant :
    IsHighestWeight (V := virTriv K) ((TrivialLieModule.equiv K (virasoro K) K).symm 1) (0 : K) 0 ∧
      IsContravariant (V := virTriv K)
        ((LinearMap.mul K K).compl₁₂ (TrivialLieModule.equiv K (virasoro K) K).toLinearMap
          (TrivialLieModule.equiv K (virasoro K) K).toLinearMap) ∧
      (LinearMap.mul K K).compl₁₂ (TrivialLieModule.equiv K (virasoro K) K).toLinearMap
          (TrivialLieModule.equiv K (virasoro K) K).toLinearMap
          ((TrivialLieModule.equiv K (virasoro K) K).symm 1) ((TrivialLieModule.equiv K (virasoro K) K).symm 1) = 1 := by
  refine ⟨⟨fun n _ => ?_, ?_, ?_⟩, fun n x y => ?_, ?_⟩ <;>
    simp [LieModule.IsTrivial.trivial]

end Lightlike.CFT
