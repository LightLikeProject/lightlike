import Lightlike.GR.AdSConformalBoundary.NullDirection

/-!
# A Lorentz transformation moves the future null directions, in every dimension

The statements of `NullDirection.lean` for Minkowski space `ℝ^{1,d}` of any dimension `d + 1`: a Lorentz matrix `Λ`
(`Λᵀ η Λ = η`) with `Λ 0 0 > 0` sends the future null vector `(1, n)`, `n` a unit vector of `ℝ^d`, to `K (1, n')` with
`K > 0` the time component of `Λ (1, n)` and `n'` its spatial part over `K`, again a unit vector. This is the action
of the orthochronous Lorentz group on the sphere `S^{d-1}` of future null directions with its positive rescaling.

* `NullDir.nullDirFactor_pos`, `NullDir.mulVec_nullVec_eq`, `NullDir.sum_sq_nullDirMap`: the three statements;
* `NullDir.nullDirFactor_three`, `NullDir.nullDirMap_three`: for `d = 3` the factor and the map are those of
  `NullDirection.lean`.
-/

open Matrix

noncomputable section

namespace Lightlike.NullDir

variable {d : ℕ}

/-- The future null vector `(1, n)` of `ℝ^{1,d}` for a direction `n ∈ ℝ^d`. -/
def nullVec (n : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 n

/-- The Minkowski square `-w₀² + Σᵢ wᵢ²` on `ℝ^{1,d}`. -/
def minkSq (w : Fin (d + 1) → ℝ) : ℝ := -(w 0) ^ 2 + ∑ i : Fin d, (w i.succ) ^ 2

lemma minkSq_eq_dot (w : Fin (d + 1) → ℝ) : minkSq w = w ⬝ᵥ (eta (d + 1) *ᵥ w) := by
  simp [minkSq, eta, mulVec_diagonal, dotProduct, Fin.sum_univ_succ, etaDiag]
  ring

/-- A Lorentz matrix preserves the Minkowski square. -/
theorem minkSq_mulVec {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1))
    (v : Fin (d + 1) → ℝ) : minkSq (Λ *ᵥ v) = minkSq v := by
  have h : Λ *ᵥ v ⬝ᵥ eta (d + 1) *ᵥ (Λ *ᵥ v) = v ⬝ᵥ (Λᵀ * eta (d + 1) * Λ) *ᵥ v := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [minkSq_eq_dot, minkSq_eq_dot, h, hΛ]

/-- The vector `(1, n)` is null for a unit vector `n`. -/
theorem minkSq_nullVec {n : Fin d → ℝ} (hn : ∑ i, n i ^ 2 = 1) : minkSq (nullVec n) = 0 := by
  simp [minkSq, nullVec, hn]

/-- A Lorentz matrix also satisfies `Λ η Λᵀ = η`. -/
theorem lorentz_row {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1)) :
    Λ * eta (d + 1) * Λᵀ = eta (d + 1) := by
  have h1 : (eta (d + 1) * Λᵀ * eta (d + 1)) * Λ = 1 := by
    calc (eta (d + 1) * Λᵀ * eta (d + 1)) * Λ = eta (d + 1) * (Λᵀ * eta (d + 1) * Λ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΛ, eta_mul_eta]
  have h2 : Λ * (eta (d + 1) * Λᵀ * eta (d + 1)) = 1 := mul_eq_one_comm.mp h1
  calc Λ * eta (d + 1) * Λᵀ = Λ * (eta (d + 1) * Λᵀ * eta (d + 1)) * eta (d + 1) := by
        simp only [Matrix.mul_assoc, eta_mul_eta, Matrix.mul_one]
    _ = eta (d + 1) := by rw [h2, Matrix.one_mul]

/-- The first row of a Lorentz matrix: `Σ_j Λ₀ⱼ² = Λ₀₀² - 1`. -/
theorem lorentz_row_zero {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1)) :
    ∑ i : Fin d, Λ 0 i.succ ^ 2 = Λ 0 0 ^ 2 - 1 := by
  have h := congrFun (congrFun (lorentz_row hΛ) 0) 0
  simp only [Matrix.mul_apply, eta, Matrix.diagonal_apply, transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_succ, etaDiag] at h
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false] at h
  have : ∑ i : Fin d, Λ 0 i.succ ^ 2 = ∑ i : Fin d, Λ 0 i.succ * 1 * Λ 0 i.succ :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

/-- The time component of `Λ (1, n)` is positive when `Λ₀₀ > 0` and `n` is a unit vector. -/
theorem mulVec_nullVec_zero_pos {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1)) (h0 : 0 < Λ 0 0) {n : Fin d → ℝ} (hn : ∑ i, n i ^ 2 = 1) :
    0 < (Λ *ᵥ nullVec n) 0 := by
  have hexp : (Λ *ᵥ nullVec n) 0 = Λ 0 0 + ∑ i : Fin d, Λ 0 i.succ * n i := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, nullVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => Λ 0 i.succ) n
  rw [lorentz_row_zero hΛ, hn, mul_one] at hcs
  have hlt : (∑ i : Fin d, Λ 0 i.succ * n i) ^ 2 < Λ 0 0 ^ 2 := by linarith
  have habs := abs_lt_of_sq_lt_sq hlt h0.le
  rw [hexp]
  linarith [(abs_lt.mp habs).1]

/-- The factor `K` with `Λ (1, n) = K (1, n')`: the time component of `Λ (1, n)`. -/
def nullDirFactor (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (n : Fin d → ℝ) : ℝ := (Λ *ᵥ nullVec n) 0

/-- The direction `n'` with `Λ (1, n) = K (1, n')`: the spatial part of `Λ (1, n)` over `K`. -/
def nullDirMap (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (n : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (Λ *ᵥ nullVec n) i.succ / nullDirFactor Λ n

/-- **The factor `K` is positive**, in every dimension. -/
theorem nullDirFactor_pos {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1))
    (h0 : 0 < Λ 0 0) {n : Fin d → ℝ} (hn : ∑ i, n i ^ 2 = 1) : 0 < nullDirFactor Λ n :=
  mulVec_nullVec_zero_pos hΛ h0 hn

/-- **`Λ (1, n) = K (1, n')`**, in every dimension. -/
theorem mulVec_nullVec_eq {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1))
    (h0 : 0 < Λ 0 0) {n : Fin d → ℝ} (hn : ∑ i, n i ^ 2 = 1) :
    Λ *ᵥ nullVec n = nullDirFactor Λ n • nullVec (nullDirMap Λ n) := by
  have hK := (nullDirFactor_pos hΛ h0 hn).ne'
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [nullVec, nullDirFactor]
  · simp [nullVec, nullDirMap]
    field_simp

/-- **`n'` is again a unit vector**, in every dimension. -/
theorem sum_sq_nullDirMap {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : Λᵀ * eta (d + 1) * Λ = eta (d + 1))
    (h0 : 0 < Λ 0 0) {n : Fin d → ℝ} (hn : ∑ i, n i ^ 2 = 1) :
    ∑ i, nullDirMap Λ n i ^ 2 = 1 := by
  have hK := nullDirFactor_pos hΛ h0 hn
  have hnull := minkSq_mulVec hΛ (nullVec n)
  rw [minkSq_nullVec hn] at hnull
  have h0' : (Λ *ᵥ nullVec n) 0 = nullDirFactor Λ n := rfl
  simp only [minkSq, h0'] at hnull
  simp only [nullDirMap, div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_pos hK 2).ne']
  linarith

/-- For `d = 3` the factor is that of `NullDirection.lean`. -/
theorem nullDirFactor_three (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) :
    nullDirFactor (d := 3) Λ n = Lightlike.nullDirFactor Λ n := rfl

/-- For `d = 3` the direction map is that of `NullDirection.lean`. -/
theorem nullDirMap_three (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) :
    nullDirMap (d := 3) Λ n = Lightlike.nullDirMap Λ n := rfl

/-- Non-vacuity in `ℝ^{1,1}`: the boost with `cosh = 5/4`, `sinh = 3/4` sends the null direction `+1` to itself with
the Doppler factor `2`. -/
theorem nullDirFactor_boost_two :
    nullDirFactor (d := 1) !![5 / 4, 3 / 4; 3 / 4, 5 / 4] ![1] = 2 := by
  simp [nullDirFactor, nullVec, mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

end Lightlike.NullDir
