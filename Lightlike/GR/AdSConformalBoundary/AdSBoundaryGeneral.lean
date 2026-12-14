import Lightlike.GR.AdSConformalBoundary.NullConeSummary

/-!
# The isometries of anti-de Sitter space act conformally on its boundary, in every dimension

The statements of `NullCone.lean`, `NullConeAction.lean` and `NullConeConformal.lean` for `AdS_{d+1}`, `d ≥ 1`: the
isometry group `O(2, d)` of `ℝ^{2,d}` with `η' = diag(-1, -1, 1, …, 1)` acts on the projectivised null cone, with the
section `X = (cos τ, sin τ, ω)`, `ω ∈ S^{d-1}`, the conformal boundary `S¹ × S^{d-1}` of anti-de Sitter space. A matrix
`Λ` with `Λᵀ η' Λ = η'` sends `X` to `ρ X'` with `ρ > 0` and `X'` again of this form; this is a group action, and the
boundary metric `-dτ² + dΩ²` is multiplied by `ρ⁻²` (`AdSGen.ads_isometry_conformal_boundary`).

For `d = 3` the form, the section and the factor are those of `NullCone.lean` (`AdSGen.eta2_three`,
`AdSGen.nullVec_three`, `AdSGen.factor_three`).
-/

open Matrix

noncomputable section

namespace Lightlike.AdSGen

variable {d : ℕ}

/-- The diagonal of `η' = diag(-1, -1, 1, …, 1)`. -/
def etaDiag2 (i : Fin (d + 2)) : ℝ := if (i : ℕ) < 2 then -1 else 1

/-- The form `η' = diag(-1, -1, 1, …, 1)` of `ℝ^{2,d}`. -/
def eta2 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := diagonal etaDiag2

lemma eta2_mul_eta2 : (eta2 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) * eta2 = 1 := by
  rw [eta2, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  unfold etaDiag2
  split_ifs <;> norm_num

/-- The bilinear form of `η'`. -/
def dot (x y : Fin (d + 2) → ℝ) : ℝ := x ⬝ᵥ (eta2 *ᵥ y)

lemma dot_eq (x y : Fin (d + 2) → ℝ) :
    dot x y = -(x 0 * y 0) - x 1 * y 1 + ∑ i : Fin d, x i.succ.succ * y i.succ.succ := by
  simp only [dot, eta2, mulVec_diagonal, dotProduct, Fin.sum_univ_succ, etaDiag2, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one]
  have h1 : ((1 : Fin (d + 2)) : ℕ) = 1 := rfl
  simp only [h1, show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, if_true]
  have h : ∀ i : Fin d, ¬ ((i : ℕ) + 1 + 1 < 2) := fun i => by omega
  simp only [h, if_false]
  ring

/-- The square `-w₀² - w₁² + Σᵢ w_{i+2}²` of `ℝ^{2,d}`. -/
def sq (w : Fin (d + 2) → ℝ) : ℝ := -(w 0) ^ 2 - (w 1) ^ 2 + ∑ i : Fin d, (w i.succ.succ) ^ 2

lemma sq_eq_dot (w : Fin (d + 2) → ℝ) : sq w = dot w w := by
  rw [dot_eq, sq]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_mulVec {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2)
    (v w : Fin (d + 2) → ℝ) : dot (Λ *ᵥ v) (Λ *ᵥ w) = dot v w := by
  unfold dot
  have h : Λ *ᵥ v ⬝ᵥ eta2 *ᵥ (Λ *ᵥ w) = v ⬝ᵥ (Λᵀ * eta2 * Λ) *ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [h, hΛ]

/-- A matrix with `Λᵀ η' Λ = η'` preserves the square. -/
theorem sq_mulVec {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2)
    (v : Fin (d + 2) → ℝ) : sq (Λ *ᵥ v) = sq v := by
  rw [sq_eq_dot, sq_eq_dot, dot_mulVec hΛ]

/-- The point `X = (cos τ, sin τ, ω)` of the projectivised null cone. -/
def nullVec (τ : ℝ) (ω : Fin d → ℝ) : Fin (d + 2) → ℝ := Fin.cons (Real.cos τ) (Fin.cons (Real.sin τ) ω)

@[simp] lemma nullVec_zero (τ : ℝ) (ω : Fin d → ℝ) : nullVec τ ω 0 = Real.cos τ := rfl
@[simp] lemma nullVec_one (τ : ℝ) (ω : Fin d → ℝ) : nullVec τ ω 1 = Real.sin τ := rfl
@[simp] lemma nullVec_succ_succ (τ : ℝ) (ω : Fin d → ℝ) (i : Fin d) : nullVec τ ω i.succ.succ = ω i := rfl

/-- `X` is null for a unit vector `ω`. -/
theorem sq_nullVec (τ : ℝ) {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) : sq (nullVec τ ω) = 0 := by
  simp only [sq, nullVec_zero, nullVec_one, nullVec_succ_succ, hω]
  nlinarith [Real.sin_sq_add_cos_sq τ]

/-- A matrix with `Λᵀ η' Λ = η'` is injective. -/
theorem mulVec_eq_zero {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2)
    {v : Fin (d + 2) → ℝ} (h : Λ *ᵥ v = 0) : v = 0 := by
  have h1 : (eta2 * Λᵀ * eta2) * Λ = 1 := by
    calc (eta2 * Λᵀ * eta2) * Λ = eta2 * (Λᵀ * eta2 * Λ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΛ, eta2_mul_eta2]
  calc v = ((eta2 * Λᵀ * eta2) * Λ) *ᵥ v := by rw [h1, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]

/-- The factor `ρ`: the length of the first two components of `Λ X`. -/
def factor (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) : ℝ :=
  Real.sqrt ((Λ *ᵥ nullVec τ ω) 0 ^ 2 + (Λ *ᵥ nullVec τ ω) 1 ^ 2)

theorem factor_sq (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) :
    factor Λ τ ω ^ 2 = (Λ *ᵥ nullVec τ ω) 0 ^ 2 + (Λ *ᵥ nullVec τ ω) 1 ^ 2 := by
  unfold factor
  exact Real.sq_sqrt (by positivity)

/-- **The factor `ρ` is positive.** -/
theorem factor_pos {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) : 0 < factor Λ τ ω := by
  unfold factor
  apply Real.sqrt_pos.mpr
  by_contra hle
  push_neg at hle
  set w := Λ *ᵥ nullVec τ ω with hw
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hn : sq w = 0 := by rw [hw, sq_mulVec hΛ]; exact sq_nullVec τ hω
  simp only [sq, h0, h1] at hn
  have hs : ∑ i : Fin d, w i.succ.succ ^ 2 = 0 := by linarith
  have hi : ∀ i : Fin d, w i.succ.succ = 0 := fun i =>
    pow_eq_zero_iff (n := 2) two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j.succ.succ)).mp hs i (Finset.mem_univ i))
  have hz : w = 0 := by
    ext j
    refine Fin.cases h0 (fun j => Fin.cases ?_ (fun i => hi i) j) j
    simpa [Fin.succ_zero_eq_one] using h1
  have hX := mulVec_eq_zero hΛ hz
  have e0 := congrFun hX 0
  have e1 := congrFun hX 1
  simp only [nullVec_zero, nullVec_one, Pi.zero_apply] at e0 e1
  nlinarith [Real.sin_sq_add_cos_sq τ]

/-- The angle `τ'` of the image: the argument of `(ΛX)₀ + i (ΛX)₁`. -/
def angle (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) : ℝ :=
  Complex.arg ⟨(Λ *ᵥ nullVec τ ω) 0, (Λ *ᵥ nullVec τ ω) 1⟩

/-- The direction `ω'` of the image: the last `d` components of `Λ X` over `ρ`. -/
def dir (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (Λ *ᵥ nullVec τ ω) i.succ.succ / factor Λ τ ω

theorem factor_eq_norm (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) :
    ‖(⟨(Λ *ᵥ nullVec τ ω) 0, (Λ *ᵥ nullVec τ ω) 1⟩ : ℂ)‖ = factor Λ τ ω := by
  rw [Complex.norm_def, Complex.normSq_apply, factor]
  congr 1
  ring

theorem cos_angle {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) :
    Real.cos (angle Λ τ ω) = (Λ *ᵥ nullVec τ ω) 0 / factor Λ τ ω := by
  have hρ := factor_pos hΛ τ hω
  have hne : (⟨(Λ *ᵥ nullVec τ ω) 0, (Λ *ᵥ nullVec τ ω) 1⟩ : ℂ) ≠ 0 := by
    intro h
    rw [← norm_eq_zero, factor_eq_norm] at h
    exact hρ.ne' h
  rw [angle, Complex.cos_arg hne, factor_eq_norm]

theorem sin_angle {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) :
    Real.sin (angle Λ τ ω) = (Λ *ᵥ nullVec τ ω) 1 / factor Λ τ ω := by
  rw [angle, Complex.sin_arg, factor_eq_norm]

/-- **`Λ (cos τ, sin τ, ω) = ρ (cos τ', sin τ', ω')`.** -/
theorem mulVec_nullVec_eq {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) :
    Λ *ᵥ nullVec τ ω = factor Λ τ ω • nullVec (angle Λ τ ω) (dir Λ τ ω) := by
  have hρ := (factor_pos hΛ τ hω).ne'
  ext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · rw [Pi.smul_apply, nullVec_zero, cos_angle hΛ τ hω, smul_eq_mul]; field_simp
  · rw [Fin.succ_zero_eq_one, Pi.smul_apply, nullVec_one, sin_angle hΛ τ hω, smul_eq_mul]; field_simp
  · rw [Pi.smul_apply, nullVec_succ_succ, smul_eq_mul, dir]; field_simp

/-- **`ω'` is again a unit vector.** -/
theorem sum_sq_dir {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) : ∑ i, dir Λ τ ω i ^ 2 = 1 := by
  have hρ := factor_pos hΛ τ hω
  have hn : sq (Λ *ᵥ nullVec τ ω) = 0 := by rw [sq_mulVec hΛ]; exact sq_nullVec τ hω
  have hρ2 := factor_sq Λ τ ω
  simp only [dir, div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_pos hρ 2).ne', hρ2]
  simp only [sq] at hn
  linarith

theorem factor_one (τ : ℝ) (ω : Fin d → ℝ) : factor 1 τ ω = 1 := by
  simp [factor]

/-! ### The group action -/

theorem lorentz_mul {Λ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2)
    (hM : Mᵀ * eta2 * M = eta2) : (Λ * M)ᵀ * eta2 * (Λ * M) = eta2 := by
  calc (Λ * M)ᵀ * eta2 * (Λ * M) = Mᵀ * (Λᵀ * eta2 * Λ) * M := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = eta2 := by rw [hΛ, hM]

theorem nullVec_eq_of_smul_eq {a b τ τ' : ℝ} {ω ω' : Fin d → ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a • nullVec τ ω = b • nullVec τ' ω') : a = b ∧ nullVec τ ω = nullVec τ' ω' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, nullVec_zero, nullVec_one] at h0 h1
  have hsq : a ^ 2 = b ^ 2 := by
    have e1 : (a * Real.cos τ) ^ 2 + (a * Real.sin τ) ^ 2 = a ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq τ]
    have e2 : (b * Real.cos τ') ^ 2 + (b * Real.sin τ') ^ 2 = b ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq τ']
    rw [← e1, ← e2, h0, h1]
  have hab : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  subst hab
  exact ⟨rfl, smul_right_injective (Fin (d + 2) → ℝ) ha.ne' h⟩

/-- The factor law `ρ_{ΛM}(X) = ρ_Λ(M X) ρ_M(X)` and the group law `(ΛM) X = Λ (M X)`. -/
theorem factor_mul {Λ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2)
    (hM : Mᵀ * eta2 * M = eta2) (τ : ℝ) {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) :
    factor (Λ * M) τ ω = factor Λ (angle M τ ω) (dir M τ ω) * factor M τ ω ∧
    nullVec (angle (Λ * M) τ ω) (dir (Λ * M) τ ω) =
      nullVec (angle Λ (angle M τ ω) (dir M τ ω)) (dir Λ (angle M τ ω) (dir M τ ω)) := by
  have hω' := sum_sq_dir hM τ hω
  have hΛM := lorentz_mul hΛ hM
  have e1 := mulVec_nullVec_eq hΛM τ hω
  have e2 := mulVec_nullVec_eq hM τ hω
  have e3 := mulVec_nullVec_eq hΛ (angle M τ ω) hω'
  have hM' : (Λ * M) *ᵥ nullVec τ ω = (factor Λ (angle M τ ω) (dir M τ ω) * factor M τ ω) •
      nullVec (angle Λ (angle M τ ω) (dir M τ ω)) (dir Λ (angle M τ ω) (dir M τ ω)) := by
    rw [← mulVec_mulVec, e2, mulVec_smul, e3, smul_smul, mul_comm]
  rw [e1] at hM'
  exact nullVec_eq_of_smul_eq (factor_pos hΛM τ hω)
    (mul_pos (factor_pos hΛ _ hω') (factor_pos hM τ hω)) hM'

theorem nullVec_one_act (τ : ℝ) {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) :
    nullVec (angle 1 τ ω) (dir 1 τ ω) = nullVec τ ω := by
  have hΛ : (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)ᵀ * eta2 * 1 = eta2 := by simp
  have e := mulVec_nullVec_eq hΛ τ hω
  rw [one_mulVec, factor_one, one_smul] at e
  exact e.symm

/-! ### Conformality -/

/-- The tangent vector `T = (-a sin τ, a cos τ, v)` of the section at `(τ, ω)` for `dτ = a`, `dω = v`. -/
def tan (τ a : ℝ) (v : Fin d → ℝ) : Fin (d + 2) → ℝ := Fin.cons (-(a * Real.sin τ)) (Fin.cons (a * Real.cos τ) v)

@[simp] lemma tan_zero (τ a : ℝ) (v : Fin d → ℝ) : tan τ a v 0 = -(a * Real.sin τ) := rfl
@[simp] lemma tan_one (τ a : ℝ) (v : Fin d → ℝ) : tan τ a v 1 = a * Real.cos τ := rfl
@[simp] lemma tan_succ_succ (τ a : ℝ) (v : Fin d → ℝ) (i : Fin d) : tan τ a v i.succ.succ = v i := rfl

theorem sq_tan (τ a : ℝ) (v : Fin d → ℝ) : sq (tan τ a v) = -a ^ 2 + ∑ i, v i ^ 2 := by
  simp only [sq, tan_zero, tan_one, tan_succ_succ]
  nlinarith [Real.sin_sq_add_cos_sq τ]

theorem dot_nullVec_tan (τ a : ℝ) {ω v : Fin d → ℝ} (hv : ∑ i, ω i * v i = 0) :
    dot (nullVec τ ω) (tan τ a v) = 0 := by
  simp only [dot_eq, nullVec_zero, nullVec_one, nullVec_succ_succ, tan_zero, tan_one, tan_succ_succ, hv]
  ring

/-- The image curve `t ↦ Λ (X + t T)`. -/
def curve (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) (a : ℝ) (v : Fin d → ℝ) (t : ℝ) :
    Fin (d + 2) → ℝ := Λ *ᵥ (nullVec τ ω + t • tan τ a v)

theorem curve_apply (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) (a : ℝ) (v : Fin d → ℝ)
    (t : ℝ) (j : Fin (d + 2)) :
    curve Λ τ ω a v t j = (Λ *ᵥ nullVec τ ω) j + t * (Λ *ᵥ tan τ a v) j := by
  simp [curve, mulVec_add, mulVec_smul]

/-- The angular velocity `dτ' = (w₀ q₁ - w₁ q₀) / ρ²`. -/
def angleDeriv (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) (a : ℝ) (v : Fin d → ℝ) : ℝ :=
  ((Λ *ᵥ nullVec τ ω) 0 * (Λ *ᵥ tan τ a v) 1 - (Λ *ᵥ nullVec τ ω) 1 * (Λ *ᵥ tan τ a v) 0) / factor Λ τ ω ^ 2

/-- The velocity `dω'ᵢ = (q_{i+2} ρ² - w_{i+2} (w₀ q₀ + w₁ q₁)) / ρ³` of the direction. -/
def dirDeriv (Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (τ : ℝ) (ω : Fin d → ℝ) (a : ℝ) (v : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  ((Λ *ᵥ tan τ a v) i.succ.succ * factor Λ τ ω ^ 2 -
      (Λ *ᵥ nullVec τ ω) i.succ.succ *
        ((Λ *ᵥ nullVec τ ω) 0 * (Λ *ᵥ tan τ a v) 0 + (Λ *ᵥ nullVec τ ω) 1 * (Λ *ᵥ tan τ a v) 1)) /
    factor Λ τ ω ^ 3

/-- The `k`-th component of the image curve over `ρ(t)` has derivative `(q_k ρ² - w_k (w₀ q₀ + w₁ q₁)) / ρ³` at `0`. -/
theorem hasDerivAt_curveRatio {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) (a : ℝ) (v : Fin d → ℝ) (k : Fin (d + 2)) :
    HasDerivAt (fun t : ℝ => curve Λ τ ω a v t k /
        Real.sqrt (curve Λ τ ω a v t 0 ^ 2 + curve Λ τ ω a v t 1 ^ 2))
      (((Λ *ᵥ tan τ a v) k * factor Λ τ ω ^ 2 -
        (Λ *ᵥ nullVec τ ω) k * ((Λ *ᵥ nullVec τ ω) 0 * (Λ *ᵥ tan τ a v) 0 +
          (Λ *ᵥ nullVec τ ω) 1 * (Λ *ᵥ tan τ a v) 1)) / factor Λ τ ω ^ 3) 0 := by
  have hP : 0 < (Λ *ᵥ nullVec τ ω) 0 ^ 2 + (Λ *ᵥ nullVec τ ω) 1 ^ 2 := by
    rw [← factor_sq]; exact pow_pos (factor_pos hΛ τ hω) 2
  have h := hasDerivAt_adsRatio (c := (Λ *ᵥ nullVec τ ω) k) (d := (Λ *ᵥ tan τ a v) k)
    (p := (Λ *ᵥ nullVec τ ω) 0) (r := (Λ *ᵥ tan τ a v) 0) (s := (Λ *ᵥ nullVec τ ω) 1)
    (u := (Λ *ᵥ tan τ a v) 1) hP
  simp only [curve_apply]
  rw [factor_sq]
  convert h using 1
  simp only [factor]

/-- **The direction of the image curve has velocity `dirDeriv`**: `dω'ᵢ` is the derivative at `0` of
`(Λ (X + tT))_{i+2} / ρ(t)`. -/
theorem hasDerivAt_dirCurve {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) (a : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => curve Λ τ ω a v t i.succ.succ /
        Real.sqrt (curve Λ τ ω a v t 0 ^ 2 + curve Λ τ ω a v t 1 ^ 2))
      (dirDeriv Λ τ ω a v i) 0 :=
  hasDerivAt_curveRatio hΛ τ hω a v i.succ.succ

/-- **`d cos τ' = -sin τ' dτ'`**: the derivative at `0` of `(Λ (X + tT))₀ / ρ(t)` is `-sin τ' · angleDeriv`. -/
theorem hasDerivAt_cos_curve {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) (a : ℝ) (v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => curve Λ τ ω a v t 0 /
        Real.sqrt (curve Λ τ ω a v t 0 ^ 2 + curve Λ τ ω a v t 1 ^ 2))
      (-(Real.sin (angle Λ τ ω)) * angleDeriv Λ τ ω a v) 0 := by
  have hρ := factor_pos hΛ τ hω
  have h := hasDerivAt_curveRatio hΛ τ hω a v 0
  convert h using 1
  rw [sin_angle hΛ τ hω]
  have h2 := factor_sq Λ τ ω
  unfold angleDeriv
  field_simp
  rw [h2]
  ring

/-- **`d sin τ' = cos τ' dτ'`**: the derivative at `0` of `(Λ (X + tT))₁ / ρ(t)` is `cos τ' · angleDeriv`. -/
theorem hasDerivAt_sin_curve {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) (a : ℝ) (v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => curve Λ τ ω a v t 1 /
        Real.sqrt (curve Λ τ ω a v t 0 ^ 2 + curve Λ τ ω a v t 1 ^ 2))
      (Real.cos (angle Λ τ ω) * angleDeriv Λ τ ω a v) 0 := by
  have hρ := factor_pos hΛ τ hω
  have h := hasDerivAt_curveRatio hΛ τ hω a v 1
  convert h using 1
  rw [cos_angle hΛ τ hω]
  have h2 := factor_sq Λ τ ω
  unfold angleDeriv
  field_simp
  rw [h2]
  ring

/-- **Conformality on the boundary**: `-(dτ')² + |dω'|² = (-a² + |v|²) / ρ²` for a unit `ω` and `v ⊥ ω`. -/
theorem bdyMetric_conformal {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) (τ : ℝ)
    {ω v : Fin d → ℝ} (hω : ∑ i, ω i ^ 2 = 1) (hv : ∑ i, ω i * v i = 0) (a : ℝ) :
    -(angleDeriv Λ τ ω a v) ^ 2 + ∑ i, dirDeriv Λ τ ω a v i ^ 2 =
      (-a ^ 2 + ∑ i, v i ^ 2) / factor Λ τ ω ^ 2 := by
  have hρ := factor_pos hΛ τ hω
  have hρ2 := factor_sq Λ τ ω
  set w := Λ *ᵥ nullVec τ ω with hw
  set q := Λ *ᵥ tan τ a v with hq
  have h1 : sq w = 0 := by rw [hw, sq_mulVec hΛ]; exact sq_nullVec τ hω
  have h2 : sq q = -a ^ 2 + ∑ i, v i ^ 2 := by rw [hq, sq_mulVec hΛ]; exact sq_tan τ a v
  have h3 : dot w q = 0 := by
    rw [hw, hq, dot_mulVec hΛ]; exact dot_nullVec_tan τ a hv
  rw [dot_eq] at h3
  simp only [sq] at h1 h2
  have hPpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by rw [← hρ2]; exact pow_pos hρ 2
  have hexp : ∑ i : Fin d, (q i.succ.succ * (w 0 ^ 2 + w 1 ^ 2) - w i.succ.succ * (w 0 * q 0 + w 1 * q 1)) ^ 2 =
      (w 0 ^ 2 + w 1 ^ 2) ^ 2 * ∑ i : Fin d, q i.succ.succ ^ 2 -
        2 * (w 0 ^ 2 + w 1 ^ 2) * (w 0 * q 0 + w 1 * q 1) * ∑ i : Fin d, w i.succ.succ * q i.succ.succ +
        (w 0 * q 0 + w 1 * q 1) ^ 2 * ∑ i : Fin d, w i.succ.succ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnum : ∑ i : Fin d, (q i.succ.succ * (w 0 ^ 2 + w 1 ^ 2) - w i.succ.succ * (w 0 * q 0 + w 1 * q 1)) ^ 2 =
      (w 0 ^ 2 + w 1 ^ 2) ^ 2 * (-a ^ 2 + ∑ i, v i ^ 2) + (w 0 ^ 2 + w 1 ^ 2) * (w 0 * q 1 - w 1 * q 0) ^ 2 := by
    rw [hexp]
    generalize (-a ^ 2 + ∑ i, v i ^ 2) = D at h2 ⊢
    linear_combination (w 0 ^ 2 + w 1 ^ 2) ^ 2 * h2 -
      2 * (w 0 ^ 2 + w 1 ^ 2) * (w 0 * q 0 + w 1 * q 1) * h3 + (w 0 * q 0 + w 1 * q 1) ^ 2 * h1
  have h6 : (factor Λ τ ω ^ 3) ^ 2 = (w 0 ^ 2 + w 1 ^ 2) ^ 3 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hρ2]
  unfold angleDeriv dirDeriv
  simp only [div_pow, ← Finset.sum_div, ← hw, ← hq, h6, hρ2]
  rw [hnum]
  field_simp
  ring

/-- **The isometry group of `AdS_{d+1}` acts conformally on its conformal boundary**, for every `d ≥ 1`: the action
on `(cos τ, sin τ, ω)` is well defined (`ρ > 0`, the image of the same form), it is a group action, and the boundary
metric `-dτ² + dΩ²` is multiplied by `ρ⁻²`. -/
theorem ads_isometry_conformal_boundary {Λ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ} (hΛ : Λᵀ * eta2 * Λ = eta2) :
    ∀ (τ : ℝ) (ω : Fin d → ℝ), ∑ i, ω i ^ 2 = 1 →
      (0 < factor Λ τ ω ∧ ∑ i, dir Λ τ ω i ^ 2 = 1 ∧
        Λ *ᵥ nullVec τ ω = factor Λ τ ω • nullVec (angle Λ τ ω) (dir Λ τ ω)) ∧
      (∀ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ, Mᵀ * eta2 * M = eta2 →
        nullVec (angle (Λ * M) τ ω) (dir (Λ * M) τ ω) =
          nullVec (angle Λ (angle M τ ω) (dir M τ ω)) (dir Λ (angle M τ ω) (dir M τ ω))) ∧
      (∀ (a : ℝ) (v : Fin d → ℝ), ∑ i, ω i * v i = 0 →
        -(angleDeriv Λ τ ω a v) ^ 2 + ∑ i, dirDeriv Λ τ ω a v i ^ 2 =
          (-a ^ 2 + ∑ i, v i ^ 2) / factor Λ τ ω ^ 2) := by
  intro τ ω hω
  exact ⟨⟨factor_pos hΛ τ hω, sum_sq_dir hΛ τ hω, mulVec_nullVec_eq hΛ τ hω⟩,
    fun M hM => (factor_mul hΛ hM τ hω).2, fun a v hv => bdyMetric_conformal hΛ τ hω hv a⟩

/-! ### The case `d = 3` -/

theorem eta2_three : (eta2 : Matrix (Fin 5) (Fin 5) ℝ) = adsEta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta2, etaDiag2, adsEta, diagonal_apply]

theorem nullVec_three (τ : ℝ) (ω : Fin 3 → ℝ) : nullVec (d := 3) τ ω = adsNullVec τ ω := by
  ext i
  fin_cases i <;> rfl

theorem factor_three (Λ : Matrix (Fin 5) (Fin 5) ℝ) (τ : ℝ) (ω : Fin 3 → ℝ) :
    factor (d := 3) Λ τ ω = adsNullFactor Λ τ ω := by
  rw [factor, adsNullFactor, nullVec_three]

end Lightlike.AdSGen
