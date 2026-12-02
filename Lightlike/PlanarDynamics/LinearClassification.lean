import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic equilibria of planar linear systems

For a real `2 × 2` matrix `A` and the planar linear system `ẋ = A x`:

* **Type**, from the eigenvalues (the complex roots of the characteristic polynomial
  `X² − tr A · X + det A`, `isEigenvalue_iff_isRoot_charpoly`). The equilibrium `0` is a *saddle* if `A` has a
  negative and a positive real eigenvalue, a *node* if all eigenvalues are real with products positive (real, of one
  sign, nonzero), and a *focus* (spiral) if `A` has a non-real eigenvalue with nonzero real part. It is *hyperbolic* if
  no eigenvalue has real part `0`.
* **Stability**, dynamically: `0` is *asymptotically stable* if every solution of `ẋ = A x` tends to `0` as `t → ∞`
  (`IsAsymptoticallyStable`).

## Main results

* `isHyperbolic_iff`: `A` is hyperbolic iff `det A ≠ 0` and (`tr A ≠ 0` or `det A < 0`).
* `isSaddle_iff`, `isNode_iff`, `isFocus_iff`: for hyperbolic `A`, a saddle iff `det A < 0`, a node iff `det A > 0` and
  `tr² ≥ 4 det`, a focus iff `det A > 0` and `tr² < 4 det`; every hyperbolic equilibrium is one of the three
  (`IsHyperbolic.saddle_or_node_or_focus`), and by these three characterisations it is only one.
* `isAsymptoticallyStable_iff`: for hyperbolic `A`, `0` is asymptotically stable iff `tr A < 0` and `det A > 0`.
* `exists_unbounded_solution`: otherwise, for hyperbolic `A`, some solution is unbounded on `[0, ∞)`.
* `IsSaddle.not_isAsymptoticallyStable`: a saddle is never asymptotically stable.

The stable direction uses the quadratic Lyapunov form `V = xᵀ M x` with
`M = det A · 1 + adj(A)ᵀ adj(A)`, for which `V' = 2 tr A · det A · |x|²` along every solution
(`hasDerivAt_lyap`). The unstable directions use an eigenvector solution `e^{bt} v` (saddle) and the matrix
exponential (`tr A > 0`, `det A > 0`), where the same `V` grows exponentially.
-/

open Matrix Filter Topology

namespace Lightlike.PlanarDynamics

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- `μ ∈ ℂ` is an **eigenvalue** of the real `2 × 2` matrix `A`: a root of `X² − tr A · X + det A`, the
characteristic polynomial (`isEigenvalue_iff_isRoot_charpoly`). -/
def IsEigenvalue (μ : ℂ) : Prop := μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0

lemma isEigenvalue_iff_isRoot_charpoly (μ : ℂ) :
    IsEigenvalue A μ ↔ ((A.map (algebraMap ℝ ℂ)).charpoly).IsRoot μ := by
  rw [Matrix.charpoly_fin_two, IsEigenvalue]
  simp [Polynomial.IsRoot, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- **Hyperbolic**: no eigenvalue has real part `0`. -/
def IsHyperbolic : Prop := ∀ μ, IsEigenvalue A μ → μ.re ≠ 0

/-- A **saddle**: a negative and a positive real eigenvalue. -/
def IsSaddle : Prop := ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ IsEigenvalue A a ∧ IsEigenvalue A b

/-- A **node**: all eigenvalues are real, and any two have a positive product (so they are nonzero, of one sign). -/
def IsNode : Prop := ∀ μ ν, IsEigenvalue A μ → IsEigenvalue A ν → μ.im = 0 ∧ 0 < μ.re * ν.re

/-- A **focus** (spiral): a non-real eigenvalue with nonzero real part. -/
def IsFocus : Prop := ∃ μ, IsEigenvalue A μ ∧ μ.im ≠ 0 ∧ μ.re ≠ 0

/-- A **solution** of `ẋ = A x` on the whole line. -/
def IsSolution (x : ℝ → Fin 2 → ℝ) : Prop := ∀ t, HasDerivAt x (A *ᵥ x t) t

/-- `0` is **asymptotically stable** for `ẋ = A x`: every solution tends to `0` as `t → ∞`. -/
def IsAsymptoticallyStable : Prop := ∀ x, IsSolution A x → Tendsto x atTop (𝓝 0)

/-! ### The eigenvalues -/

section Roots

variable {A}

/-- The two roots `(tr ± s) / 2` for any square root `s` of the discriminant `tr² − 4 det`. -/
lemma isEigenvalue_iff_of_sq {s : ℂ} (hs : s ^ 2 = (A.trace : ℂ) ^ 2 - 4 * A.det) (μ : ℂ) :
    IsEigenvalue A μ ↔ μ = ((A.trace : ℂ) + s) / 2 ∨ μ = ((A.trace : ℂ) - s) / 2 := by
  have : μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) =
      (μ - ((A.trace : ℂ) + s) / 2) * (μ - ((A.trace : ℂ) - s) / 2) := by
    linear_combination (1 / 4 : ℂ) * hs
  rw [IsEigenvalue, this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Real discriminant: the eigenvalues are the real numbers `(tr ± √Δ) / 2`. -/
lemma isEigenvalue_iff_of_nonneg (h : 0 ≤ A.trace ^ 2 - 4 * A.det) (μ : ℂ) :
    IsEigenvalue A μ ↔ μ = ((A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2 : ℝ) ∨
      μ = ((A.trace - √(A.trace ^ 2 - 4 * A.det)) / 2 : ℝ) := by
  rw [isEigenvalue_iff_of_sq (s := (√(A.trace ^ 2 - 4 * A.det) : ℝ))]
  · push_cast; rfl
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]; push_cast; ring

/-- Negative discriminant: the eigenvalues are `tr / 2 ± i √(−Δ) / 2`. -/
lemma isEigenvalue_iff_of_neg (h : A.trace ^ 2 - 4 * A.det < 0) (μ : ℂ) :
    IsEigenvalue A μ ↔ μ = ⟨A.trace / 2, √(4 * A.det - A.trace ^ 2) / 2⟩ ∨
      μ = ⟨A.trace / 2, -(√(4 * A.det - A.trace ^ 2) / 2)⟩ := by
  have hr : 0 ≤ 4 * A.det - A.trace ^ 2 := by linarith
  rw [isEigenvalue_iff_of_sq (s := (√(4 * A.det - A.trace ^ 2) : ℂ) * Complex.I)]
  · constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
      · rw [h]; apply Complex.ext <;> simp [neg_div]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]; push_cast; ring

end Roots

/-! ### The type of a hyperbolic equilibrium -/

section Classification

variable {A}

/-- **Hyperbolicity in terms of the trace and the determinant.** -/
theorem isHyperbolic_iff : IsHyperbolic A ↔ A.det ≠ 0 ∧ (A.trace ≠ 0 ∨ A.det < 0) := by
  set τ := A.trace; set δ := A.det
  rcases le_or_gt 0 (τ ^ 2 - 4 * δ) with hΔ | hΔ
  · have hs := Real.sq_sqrt hΔ
    have hsn := Real.sqrt_nonneg (τ ^ 2 - 4 * δ)
    set s := √(τ ^ 2 - 4 * δ)
    have key : IsHyperbolic A ↔ (τ + s) / 2 ≠ 0 ∧ (τ - s) / 2 ≠ 0 := by
      constructor
      · intro h
        exact ⟨by simpa using h _ ((isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inl rfl)),
          by simpa using h _ ((isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inr rfl))⟩
      · rintro ⟨h1, h2⟩ μ hμ
        rcases (isEigenvalue_iff_of_nonneg hΔ μ).1 hμ with rfl | rfl
        · simpa using h1
        · simpa using h2
    rw [key]
    have hp : (τ + s) / 2 * ((τ - s) / 2) = δ := by nlinarith
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h0 => ?_, ?_⟩
      · rw [h0] at hp; rcases mul_eq_zero.1 hp with h | h <;> contradiction
      · by_contra hc; push Not at hc
        have : s ^ 2 = τ ^ 2 - 4 * δ := hs
        apply h1; nlinarith [hc.1, hc.2]
    · rintro ⟨hδ, h⟩
      refine ⟨fun h1 => hδ ?_, fun h2 => hδ ?_⟩ <;> [rw [← hp, h1, zero_mul]; rw [← hp, h2, mul_zero]]
  · have hp : 0 < δ := by nlinarith
    constructor
    · intro h
      refine ⟨hp.ne', Or.inl fun hτ => ?_⟩
      apply h _ ((isEigenvalue_iff_of_neg hΔ _).2 (Or.inl rfl))
      simpa using hτ
    · rintro ⟨-, h⟩ μ hμ
      have hτ : τ ≠ 0 := h.resolve_right (not_lt.2 hp.le)
      rcases (isEigenvalue_iff_of_neg hΔ μ).1 hμ with rfl | rfl <;> simpa using hτ

/-- **Saddle iff `det A < 0`.** -/
theorem isSaddle_iff : IsSaddle A ↔ A.det < 0 := by
  set τ := A.trace; set δ := A.det
  constructor
  · rintro ⟨a, b, ha, hb, hea, heb⟩
    simp only [IsEigenvalue] at hea heb
    have ea : a ^ 2 - τ * a + δ = 0 := by exact_mod_cast hea
    have eb : b ^ 2 - τ * b + δ = 0 := by exact_mod_cast heb
    have hab : a + b = τ := by
      have : (a - b) * (a + b - τ) = 0 := by linear_combination ea - eb
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    nlinarith
  · intro hδ
    have hΔ : 0 ≤ τ ^ 2 - 4 * δ := by nlinarith [sq_nonneg τ]
    have hs := Real.sq_sqrt hΔ
    set s := √(τ ^ 2 - 4 * δ)
    have hsn : 0 ≤ s := Real.sqrt_nonneg _
    have hst : |τ| < s := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    refine ⟨(τ - s) / 2, (τ + s) / 2, ?_, ?_, ?_, ?_⟩
    · linarith [le_abs_self τ]
    · linarith [neg_abs_le τ]
    · exact (isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inr rfl)
    · exact (isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inl rfl)

/-- **Node iff `det A > 0` and `tr² ≥ 4 det`.** -/
theorem isNode_iff : IsNode A ↔ 0 < A.det ∧ 4 * A.det ≤ A.trace ^ 2 := by
  set τ := A.trace; set δ := A.det
  constructor
  · intro h
    rcases le_or_gt 0 (τ ^ 2 - 4 * δ) with hΔ | hΔ
    · have hs := Real.sq_sqrt hΔ
      have e1 := (isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inl rfl)
      have e2 := (isEigenvalue_iff_of_nonneg hΔ _).2 (Or.inr rfl)
      have := (h _ _ e1 e2).2
      simp only [Complex.ofReal_re] at this
      refine ⟨by nlinarith, by linarith⟩
    · have e1 := (isEigenvalue_iff_of_neg hΔ _).2 (Or.inl rfl)
      have := (h _ _ e1 e1).1
      have hp : 0 < 4 * δ - τ ^ 2 := by linarith
      simp at this
      exact absurd this (Real.sqrt_pos.2 hp).ne'
  · rintro ⟨hδ, hΔ⟩ μ ν hμ hν
    have hΔ' : 0 ≤ τ ^ 2 - 4 * δ := by linarith
    have hs := Real.sq_sqrt hΔ'
    have hsn := Real.sqrt_nonneg (τ ^ 2 - 4 * δ)
    set s := √(τ ^ 2 - 4 * δ)
    have hp : (τ + s) / 2 * ((τ - s) / 2) = δ := by nlinarith
    have hsq1 : 0 < ((τ + s) / 2) ^ 2 := by
      have : (τ + s) / 2 ≠ 0 := fun h => by rw [h, zero_mul] at hp; linarith
      positivity
    have hsq2 : 0 < ((τ - s) / 2) ^ 2 := by
      have : (τ - s) / 2 ≠ 0 := fun h => by rw [h, mul_zero] at hp; linarith
      positivity
    rcases (isEigenvalue_iff_of_nonneg hΔ' μ).1 hμ with rfl | rfl <;>
      rcases (isEigenvalue_iff_of_nonneg hΔ' ν).1 hν with rfl | rfl <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im, true_and] <;> nlinarith

/-- **Focus iff `det A > 0` and `tr² < 4 det`**, for a hyperbolic `A`. -/
theorem isFocus_iff (h : IsHyperbolic A) : IsFocus A ↔ 0 < A.det ∧ A.trace ^ 2 < 4 * A.det := by
  set τ := A.trace; set δ := A.det
  constructor
  · rintro ⟨μ, hμ, him, -⟩
    rcases le_or_gt 0 (τ ^ 2 - 4 * δ) with hΔ | hΔ
    · rcases (isEigenvalue_iff_of_nonneg hΔ μ).1 hμ with rfl | rfl <;> simp at him
    · exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨hδ, hΔ⟩
    have hΔ' : τ ^ 2 - 4 * δ < 0 := by linarith
    have e1 := (isEigenvalue_iff_of_neg hΔ' _).2 (Or.inl rfl)
    refine ⟨_, e1, ?_, h _ e1⟩
    have : 0 < 4 * δ - τ ^ 2 := by linarith
    simpa using (Real.sqrt_pos.2 this).ne'

/-- **A hyperbolic equilibrium is a saddle, a node or a focus.** -/
theorem IsHyperbolic.saddle_or_node_or_focus (h : IsHyperbolic A) : IsSaddle A ∨ IsNode A ∨ IsFocus A := by
  rw [isSaddle_iff, isNode_iff, isFocus_iff h]
  have hδ := (isHyperbolic_iff.1 h).1
  rcases lt_or_gt_of_ne hδ with h1 | h1
  · exact Or.inl h1
  · rcases le_or_gt (4 * A.det) (A.trace ^ 2) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

end Classification

/-! ### Stability -/

section Stability

variable {A}

/-- The Lyapunov form `V = M₀₀ u² + 2 M₀₁ u v + M₁₁ v²`, `M = det A · 1 + adj(A)ᵀ adj(A)`. -/
noncomputable def lyap (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) : ℝ :=
  (A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * u ^ 2 - 2 * (A 0 0 * A 1 0 + A 0 1 * A 1 1) * u * v +
    (A.det + A 0 0 ^ 2 + A 0 1 ^ 2) * v ^ 2

/-- The sum of the squares of the entries. -/
noncomputable def sqSum (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

lemma mulVec_zero_apply (y : Fin 2 → ℝ) : (A *ᵥ y) 0 = A 0 0 * y 0 + A 0 1 * y 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma mulVec_one_apply (y : Fin 2 → ℝ) : (A *ᵥ y) 1 = A 1 0 * y 0 + A 1 1 * y 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- **The derivative of the Lyapunov form along a solution**: `V' = 2 tr A · det A · (u² + v²)`. -/
lemma hasDerivAt_lyap {x : ℝ → Fin 2 → ℝ} (hx : IsSolution A x) (t : ℝ) :
    HasDerivAt (fun t => lyap A (x t 0) (x t 1))
      (2 * A.trace * A.det * (x t 0 ^ 2 + x t 1 ^ 2)) t := by
  have h0 : HasDerivAt (fun t => x t 0) (A 0 0 * x t 0 + A 0 1 * x t 1) t := by
    rw [← mulVec_zero_apply]; exact hasDerivAt_pi.1 (hx t) 0
  have h1 : HasDerivAt (fun t => x t 1) (A 1 0 * x t 0 + A 1 1 * x t 1) t := by
    rw [← mulVec_one_apply]; exact hasDerivAt_pi.1 (hx t) 1
  have := (((h0.pow 2).const_mul (A.det + A 1 0 ^ 2 + A 1 1 ^ 2)).sub
    (((h0.const_mul (2 * (A 0 0 * A 1 0 + A 0 1 * A 1 1))).mul h1))).add
    ((h1.pow 2).const_mul (A.det + A 0 0 ^ 2 + A 0 1 ^ 2))
  convert this using 1
  · ext s; simp only [lyap, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · rw [Matrix.trace_fin_two, Matrix.det_fin_two]; push_cast; ring

/-- For `det A > 0`: `m (u² + v²) ≤ V ≤ K (u² + v²)` with `m = det M / tr M`, `K = tr M`. -/
lemma lyap_bounds (hδ : 0 < A.det) (u v : ℝ) :
    A.det * (2 * A.det + sqSum A) / (2 * A.det + sqSum A) * (u ^ 2 + v ^ 2) ≤ lyap A u v ∧
      lyap A u v ≤ (2 * A.det + sqSum A) * (u ^ 2 + v ^ 2) := by
  have hS : 0 ≤ sqSum A := by unfold sqSum; positivity
  have hK : 0 < 2 * A.det + sqSum A := by linarith
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have M00 : 0 < A.det + A 1 0 ^ 2 + A 1 1 ^ 2 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    have e : (2 * A.det + sqSum A) * lyap A u v - A.det * (2 * A.det + sqSum A) * (u ^ 2 + v ^ 2) =
        ((A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * u - (A 0 0 * A 1 0 + A 0 1 * A 1 1) * v) ^ 2 +
          (-(A 0 0 * A 1 0 + A 0 1 * A 1 1) * u + (A.det + A 0 0 ^ 2 + A 0 1 ^ 2) * v) ^ 2 := by
      simp only [lyap, sqSum]; rw [hdet]; ring
    nlinarith [e, sq_nonneg ((A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * u - (A 0 0 * A 1 0 + A 0 1 * A 1 1) * v),
      sq_nonneg (-(A 0 0 * A 1 0 + A 0 1 * A 1 1) * u + (A.det + A 0 0 ^ 2 + A 0 1 ^ 2) * v)]
  · have e : (A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * ((2 * A.det + sqSum A) * (u ^ 2 + v ^ 2) - lyap A u v) =
        ((A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * v + (A 0 0 * A 1 0 + A 0 1 * A 1 1) * u) ^ 2 +
          A.det * (2 * A.det + sqSum A) * u ^ 2 := by
      simp only [lyap, sqSum]; rw [hdet]; ring
    have : 0 ≤ (A.det + A 1 0 ^ 2 + A 1 1 ^ 2) * ((2 * A.det + sqSum A) * (u ^ 2 + v ^ 2) - lyap A u v) := by
      rw [e]; positivity
    nlinarith [(mul_nonneg_iff_of_pos_left M00).1 this]

lemma tendsto_zero_of_sq {f g : ℝ → ℝ} (hf : Tendsto (fun t => f t ^ 2 + g t ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => sq_nonneg _) (fun t => by nlinarith [sq_nonneg (g t)]) hf
  have h2 := h1.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.2 h2

/-- **The stable direction**: for `tr A < 0` and `det A > 0` every solution tends to `0`. -/
theorem isAsymptoticallyStable_of (hτ : A.trace < 0) (hδ : 0 < A.det) : IsAsymptoticallyStable A := by
  intro x hx
  set K := 2 * A.det + sqSum A
  have hS : 0 ≤ sqSum A := by unfold sqSum; positivity
  have hK : 0 < K := by positivity
  set m := A.det * K / K
  have hm : 0 < m := by positivity
  set c := -(2 * A.trace * A.det) / K
  have hc : 0 < c := div_pos (by nlinarith) hK
  set V : ℝ → ℝ := fun t => lyap A (x t 0) (x t 1)
  -- `e^{ct} V t` is antitone
  have hW : ∀ t, HasDerivAt (fun t => Real.exp (c * t) * V t)
      (Real.exp (c * t) * (c * V t + 2 * A.trace * A.det * (x t 0 ^ 2 + x t 1 ^ 2))) t := by
    intro t
    have := (((hasDerivAt_id' t).const_mul c).exp).mul (hasDerivAt_lyap hx t)
    convert this using 1; ring
  have hanti : Antitone fun t => Real.exp (c * t) * V t := by
    refine antitone_of_hasDerivAt_nonpos hW fun t => ?_
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hb := (lyap_bounds hδ (x t 0) (x t 1)).2
    have : c * V t ≤ c * (K * (x t 0 ^ 2 + x t 1 ^ 2)) := mul_le_mul_of_nonneg_left hb hc.le
    have hcK : c * K = -(2 * A.trace * A.det) := div_mul_cancel₀ _ hK.ne'
    nlinarith
  -- `V t ≤ V 0 e^{-ct}` for `t ≥ 0`, so `V → 0` and `u² + v² ≤ V / m → 0`
  have hV : Tendsto V atTop (𝓝 0) := by
    have hup : ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-(c * t)) := by
      intro t ht
      have := hanti ht
      simp only [mul_zero, Real.exp_zero, one_mul] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith [mul_comm (V t) (Real.exp (c * t))]
    have hlow : ∀ t, 0 ≤ V t := fun t =>
      le_trans (by positivity) (lyap_bounds hδ (x t 0) (x t 1)).1
    have hlim : Tendsto (fun t => V 0 * Real.exp (-(c * t))) atTop (𝓝 0) := by
      have : Tendsto (fun t => -(c * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (V 0)
    exact squeeze_zero' (Eventually.of_forall hlow) (eventually_atTop.2 ⟨0, hup⟩) hlim
  have hsq : Tendsto (fun t => x t 0 ^ 2 + x t 1 ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t => V t / m) atTop (𝓝 0) := by simpa using hV.div_const m
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) hdiv
    rw [le_div_iff₀ hm]; linarith [(lyap_bounds hδ (x t 0) (x t 1)).1, mul_comm m (x t 0 ^ 2 + x t 1 ^ 2)]
  have h0 : Tendsto (fun t => x t 0) atTop (𝓝 0) := tendsto_zero_of_sq hsq
  have h1 : Tendsto (fun t => x t 1) atTop (𝓝 0) :=
    tendsto_zero_of_sq (f := fun t => x t 1) (g := fun t => x t 0) (by simpa [add_comm] using hsq)
  rw [tendsto_pi_nhds]
  intro i; fin_cases i
  · exact h0
  · exact h1

/-- A function is **unbounded on `[0, ∞)`**. -/
def UnboundedOnIci (x : ℝ → Fin 2 → ℝ) : Prop := ∀ R : ℝ, ∃ t, 0 ≤ t ∧ R < ‖x t‖

/-- **A positive real eigenvalue gives an unbounded solution** `e^{bt} w`, `w` an eigenvector. -/
theorem exists_unbounded_of_root {b : ℝ} (hb : 0 < b) (hroot : b ^ 2 - A.trace * b + A.det = 0) :
    ∃ x, IsSolution A x ∧ UnboundedOnIci x := by
  have htr : A.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two A
  have hdt : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rw [htr, hdt] at hroot
  -- an eigenvector for `b`: a nonzero column of `adj (A − b)`, or any vector if `A = b`
  obtain ⟨w, hw0, hw⟩ : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ A *ᵥ w = b • w := by
    by_cases h1 : (![A 0 1, b - A 0 0] : Fin 2 → ℝ) = 0
    · have e1 : A 0 1 = 0 := by simpa using congrFun h1 0
      have e2 : b - A 0 0 = 0 := by simpa using congrFun h1 1
      by_cases h2 : (![b - A 1 1, A 1 0] : Fin 2 → ℝ) = 0
      · have e3 : b - A 1 1 = 0 := by simpa using congrFun h2 0
        have e4 : A 1 0 = 0 := by simpa using congrFun h2 1
        refine ⟨Pi.single 0 1, by simp, ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
      · refine ⟨_, h2, ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;>
          [nlinarith; nlinarith]
    · refine ⟨_, h1, ?_⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> [ring; nlinarith]
  refine ⟨fun t => Real.exp (b * t) • w, fun t => ?_, fun R => ?_⟩
  · have := (((hasDerivAt_id' t).const_mul b).exp).smul_const w
    convert this using 1
    rw [mulVec_smul, hw, smul_smul, mul_one, mul_comm]
  · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
    obtain ⟨t, ht⟩ := ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).eventually_gt_atTop
      (R / ‖w‖)).and (eventually_ge_atTop 0) |>.exists
    refine ⟨t, ht.2, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := ht.1; simp only [Function.comp_apply, id] at this
    rwa [div_lt_iff₀ hw'] at this

/-- **Saddle**: the positive eigenvalue `(tr + √Δ) / 2` gives an unbounded solution. -/
theorem exists_unbounded_of_det_neg (hδ : A.det < 0) :
    ∃ x, IsSolution A x ∧ UnboundedOnIci x := by
  have hΔ : 0 ≤ A.trace ^ 2 - 4 * A.det := by nlinarith [sq_nonneg A.trace]
  have hs := Real.sq_sqrt hΔ
  have hst : |A.trace| < √(A.trace ^ 2 - 4 * A.det) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine exists_unbounded_of_root (b := (A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2) ?_ ?_
  · linarith [neg_abs_le A.trace]
  · nlinarith

/-- A solution whose Lyapunov form starts positive is unbounded when `tr A > 0` and `det A > 0`: `V` grows like
`e^{ct}`. -/
theorem unbounded_of_trace_pos (hτ : 0 < A.trace) (hδ : 0 < A.det) {x : ℝ → Fin 2 → ℝ} (hx : IsSolution A x)
    (hx0 : x 0 ≠ 0) : UnboundedOnIci x := by
  intro R
  set K := 2 * A.det + sqSum A
  have hS : 0 ≤ sqSum A := by unfold sqSum; positivity
  have hK : 0 < K := by positivity
  set c := 2 * A.trace * A.det / K
  have hc : 0 < c := by positivity
  set V : ℝ → ℝ := fun t => lyap A (x t 0) (x t 1)
  have hW : ∀ t, HasDerivAt (fun t => Real.exp (-(c * t)) * V t)
      (Real.exp (-(c * t)) * (-c * V t + 2 * A.trace * A.det * (x t 0 ^ 2 + x t 1 ^ 2))) t := by
    intro t
    have := ((((hasDerivAt_id' t).const_mul c).neg).exp).mul (hasDerivAt_lyap hx t)
    convert this using 1; simp only [Pi.neg_apply]; ring
  have hmono : Monotone fun t => Real.exp (-(c * t)) * V t := by
    refine monotone_of_hasDerivAt_nonneg hW fun t => ?_
    apply mul_nonneg (Real.exp_pos _).le
    have hb := (lyap_bounds hδ (x t 0) (x t 1)).2
    have : c * V t ≤ c * (K * (x t 0 ^ 2 + x t 1 ^ 2)) := mul_le_mul_of_nonneg_left hb hc.le
    have hcK : c * K = 2 * A.trace * A.det := div_mul_cancel₀ _ hK.ne'
    nlinarith
  have hV0 : 0 < V 0 := by
    have hpos : 0 < x 0 0 ^ 2 + x 0 1 ^ 2 := by
      by_contra hle
      apply hx0
      ext i; fin_cases i
      · simp; nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 0 1)]
      · simp; nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 0 1)]
    have := (lyap_bounds hδ (x 0 0) (x 0 1)).1
    have hm : 0 < A.det * K / K := by positivity
    exact lt_of_lt_of_le (mul_pos hm hpos) this
  have hgrow : ∀ t, 0 ≤ t → V 0 * Real.exp (c * t) ≤ V t := by
    intro t ht
    have h := hmono ht
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    have he := Real.exp_pos (c * t)
    rw [Real.exp_neg] at h
    calc V 0 * Real.exp (c * t) ≤ (Real.exp (c * t))⁻¹ * V t * Real.exp (c * t) :=
          mul_le_mul_of_nonneg_right h he.le
      _ = V t := by field_simp
  have hnorm : ∀ t, V t ≤ 2 * K * ‖x t‖ ^ 2 := by
    intro t
    have a0 : x t 0 ^ 2 ≤ ‖x t‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm (x t) 0) 2
    have a1 : x t 1 ^ 2 ≤ ‖x t‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm (x t) 1) 2
    nlinarith [(lyap_bounds hδ (x t 0) (x t 1)).2]
  obtain ⟨t, ht⟩ := (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop hV0
    ).eventually_gt_atTop (2 * K * (max R 0) ^ 2)).and (eventually_ge_atTop 0) |>.exists
  refine ⟨t, ht.2, ?_⟩
  by_contra hle; push Not at hle
  have h1 : ‖x t‖ ^ 2 ≤ (max R 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle.trans (le_max_left _ _)) 2
  have h2 := ht.1; simp only [Function.comp_apply, id] at h2
  nlinarith [hgrow t ht.2, hnorm t]

/-- **`tr A > 0`, `det A > 0`**: some solution is unbounded. For `tr² ≥ 4 det` the eigenvalue `(tr + √Δ)/2 > 0`
gives one; for `tr² < 4 det`, with `α = tr/2`, `β = √(4 det − tr²)/2` and `w = (A − α) e₀ / β`, the solution is
`e^{αt} (cos βt · e₀ + sin βt · w)` (Cayley–Hamilton), unbounded by `unbounded_of_trace_pos`. -/
theorem exists_unbounded_of_trace_pos (hτ : 0 < A.trace) (hδ : 0 < A.det) :
    ∃ x, IsSolution A x ∧ UnboundedOnIci x := by
  have htr : A.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two A
  have hdt : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rcases le_or_gt 0 (A.trace ^ 2 - 4 * A.det) with hΔ | hΔ
  · have hs := Real.sq_sqrt hΔ
    have hsn := Real.sqrt_nonneg (A.trace ^ 2 - 4 * A.det)
    exact exists_unbounded_of_root (b := (A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2) (by positivity)
      (by nlinarith)
  · have hq : 0 < 4 * A.det - A.trace ^ 2 := by linarith
    obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = √(4 * A.det - A.trace ^ 2) / 2 := ⟨_, rfl⟩
    have hβ : 0 < β := by rw [hβdef]; positivity
    have hβ2 : β ^ 2 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) - ((A 0 0 + A 1 1) / 2) ^ 2 := by
      rw [hβdef, div_pow, Real.sq_sqrt hq.le, htr, hdt]; ring
    have hbi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
    -- `w = (A − α) e₀ / β`, `α = tr / 2`
    obtain ⟨w0, hw0⟩ : ∃ w0 : ℝ, w0 = (A 0 0 - (A 0 0 + A 1 1) / 2) * β⁻¹ := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ, w1 = A 1 0 * β⁻¹ := ⟨_, rfl⟩
    set x : ℝ → Fin 2 → ℝ := fun t =>
      ![Real.exp ((A 0 0 + A 1 1) / 2 * t) * (Real.cos (β * t) + Real.sin (β * t) * w0),
        Real.exp ((A 0 0 + A 1 1) / 2 * t) * (Real.sin (β * t) * w1)]
    have hx : IsSolution A x := by
      intro t
      rw [hasDerivAt_pi]
      have hE := ((hasDerivAt_id' t).const_mul ((A 0 0 + A 1 1) / 2)).exp
      have hC := ((hasDerivAt_id' t).const_mul β).cos
      have hS := ((hasDerivAt_id' t).const_mul β).sin
      set E := Real.exp ((A 0 0 + A 1 1) / 2 * t)
      set C := Real.cos (β * t)
      set S := Real.sin (β * t)
      intro i; fin_cases i
      · have hf : (fun t => x t 0) = fun t => Real.exp ((A 0 0 + A 1 1) / 2 * t) *
            (Real.cos (β * t) + Real.sin (β * t) * w0) := by funext s; simp [x]
        simp only [Fin.zero_eta, Fin.isValue]
        rw [hf]
        refine (hE.mul (hC.add (hS.mul_const w0))).congr_deriv ?_
        simp only [x, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.add_apply]
        linear_combination (E * C * β + E * S * ((A 0 0 + A 1 1) / 2 - A 0 0)) * hw0 - E * S * A 0 1 * hw1 +
          (E * C * (A 0 0 - (A 0 0 + A 1 1) / 2) + E * S * β) * hbi - E * S * β⁻¹ * hβ2
      · have hf : (fun t => x t 1) = fun t => Real.exp ((A 0 0 + A 1 1) / 2 * t) *
            (Real.sin (β * t) * w1) := by funext s; simp [x]
        simp only [Fin.mk_one, Fin.isValue]
        rw [hf]
        refine (hE.mul (hS.mul_const w1)).congr_deriv ?_
        simp only [x, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination E * C * β * hw1 + E * C * A 1 0 * hbi +
          E * S * ((A 0 0 + A 1 1) / 2 - A 1 1) * hw1 - E * S * A 1 0 * hw0
    refine ⟨x, hx, unbounded_of_trace_pos hτ hδ hx ?_⟩
    intro h0
    have := congrFun h0 0
    simp [x] at this

/-- **Otherwise some solution is unbounded**: for hyperbolic `A` with not (`tr A < 0` and `det A > 0`). -/
theorem exists_unbounded_solution (h : IsHyperbolic A) (hs : ¬ (A.trace < 0 ∧ 0 < A.det)) :
    ∃ x, IsSolution A x ∧ UnboundedOnIci x := by
  obtain ⟨hδ, hτ⟩ := isHyperbolic_iff.1 h
  rcases lt_or_gt_of_ne hδ with h1 | h1
  · exact exists_unbounded_of_det_neg h1
  · have : A.trace ≠ 0 := hτ.resolve_right (not_lt.2 h1.le)
    have : 0 < A.trace := by
      rcases lt_or_gt_of_ne this with h2 | h2
      · exact absurd ⟨h2, h1⟩ hs
      · exact h2
    exact exists_unbounded_of_trace_pos this h1

lemma not_tendsto_of_unbounded {x : ℝ → Fin 2 → ℝ} (hc : Continuous x) (hu : UnboundedOnIci x) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hx
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hx.norm.eventually (gt_mem_nhds (show ‖(0 : Fin 2 → ℝ)‖ < 1 by simp)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨t, ht0, ht⟩ := hu (max B 1)
  rcases le_total t (max T 0) with h | h
  · linarith [hB t ⟨ht0, h⟩, le_max_left B 1]
  · linarith [hT t (le_trans (le_max_left _ _) h), le_max_right B 1]

/-- **Classification of stability**: for hyperbolic `A`, `0` is asymptotically stable iff `tr A < 0` and
`det A > 0`. -/
theorem isAsymptoticallyStable_iff (h : IsHyperbolic A) :
    IsAsymptoticallyStable A ↔ A.trace < 0 ∧ 0 < A.det := by
  refine ⟨fun hst => ?_, fun ⟨h1, h2⟩ => isAsymptoticallyStable_of h1 h2⟩
  by_contra hs
  obtain ⟨x, hx, hu⟩ := exists_unbounded_solution h hs
  exact not_tendsto_of_unbounded (continuous_iff_continuousAt.2 fun t => (hx t).continuousAt) hu (hst x hx)

/-- **A saddle is never asymptotically stable.** -/
theorem IsSaddle.not_isAsymptoticallyStable (h : IsSaddle A) : ¬ IsAsymptoticallyStable A := by
  have hδ := isSaddle_iff.1 h
  have hh : IsHyperbolic A := isHyperbolic_iff.2 ⟨hδ.ne, Or.inr hδ⟩
  rw [isAsymptoticallyStable_iff hh]
  exact fun ⟨_, h2⟩ => absurd h2 (not_lt.2 hδ.le)

end Stability

/-! ### Non-vacuity: one matrix of each type -/

/-- A stable node: `diag(−1, −2)`. -/
example : IsNode !![(-1 : ℝ), 0; 0, -2] ∧ IsAsymptoticallyStable !![(-1 : ℝ), 0; 0, -2] := by
  have ht : (!![(-1 : ℝ), 0; 0, -2]).trace = -3 := by simp [Matrix.trace_fin_two]; norm_num
  have hd : (!![(-1 : ℝ), 0; 0, -2]).det = 2 := by simp [Matrix.det_fin_two]
  refine ⟨isNode_iff.2 ⟨by rw [hd]; norm_num, by rw [hd, ht]; norm_num⟩,
    isAsymptoticallyStable_of (by rw [ht]; norm_num) (by rw [hd]; norm_num)⟩

/-- A saddle: `diag(1, −1)`; it is not asymptotically stable. -/
example : IsSaddle !![(1 : ℝ), 0; 0, -1] ∧ ¬ IsAsymptoticallyStable !![(1 : ℝ), 0; 0, -1] := by
  have hd : (!![(1 : ℝ), 0; 0, -1]).det = -1 := by simp [Matrix.det_fin_two]
  have hs : IsSaddle !![(1 : ℝ), 0; 0, -1] := isSaddle_iff.2 (by rw [hd]; norm_num)
  exact ⟨hs, hs.not_isAsymptoticallyStable⟩

/-- A stable focus: `!![−1, −1; 1, −1]`, eigenvalues `−1 ± i`. -/
example : IsFocus !![(-1 : ℝ), -1; 1, -1] ∧ IsAsymptoticallyStable !![(-1 : ℝ), -1; 1, -1] := by
  have ht : (!![(-1 : ℝ), -1; 1, -1]).trace = -2 := by simp [Matrix.trace_fin_two]; norm_num
  have hd : (!![(-1 : ℝ), -1; 1, -1]).det = 2 := by simp [Matrix.det_fin_two]; norm_num
  have hh : IsHyperbolic !![(-1 : ℝ), -1; 1, -1] :=
    isHyperbolic_iff.2 ⟨by rw [hd]; norm_num, Or.inl (by rw [ht]; norm_num)⟩
  exact ⟨(isFocus_iff hh).2 ⟨by rw [hd]; norm_num, by rw [hd, ht]; norm_num⟩,
    isAsymptoticallyStable_of (by rw [ht]; norm_num) (by rw [hd]; norm_num)⟩

/-- An unstable focus `!![1, −1; 1, 1]` (`tr > 0`) has an unbounded solution. -/
example : ∃ x, IsSolution !![(1 : ℝ), -1; 1, 1] x ∧ UnboundedOnIci x :=
  exists_unbounded_of_trace_pos (by simp [Matrix.trace_fin_two])
    (by simp [Matrix.det_fin_two])

end Lightlike.PlanarDynamics
