import Lightlike.Gauge.ChernSimons.Hedgehog

/-!
# Quantisation of the Chern–Simons level

Under the basic gauge transformation (`basicMap`, winding number `1`) the Chern–Simons action changes by `−8π²κ`
(`chernSimons_gaugeTr_basicMap`). Hence `exp(i S_CS)` is invariant under it for every smooth compactly supported
field exactly when `4πκ` is an integer (`exp_chernSimons_basicMap_iff`; Dunne, arXiv:hep-th/9902115, (61): `κ` is an
integer over `4π`). For a wrong level, `κ = 1/(8π)`, the change is `−π`, a half-integer multiple of `2π`, and
`exp(i S_CS)` changes sign (`exp_chernSimons_basicMap_wrong`).
-/

open Matrix Complex
open scoped Real

noncomputable section

namespace Lightlike.Gauge.ChernSimons

/-- The zero field is smooth. -/
lemma matSmooth_zero_field (μ : Fin 3) :
    MatSmooth fun _ : Fin 3 → ℝ => (0 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) μ := fun _ _ => by
  simpa using contDiff_const

/-- `exp(i θ) = 1` for real `θ` exactly when `θ ∈ 2πℤ`. -/
lemma exp_I_mul_eq_one_iff (θ : ℝ) : cexp (I * θ) = 1 ↔ ∃ n : ℤ, θ = n * (2 * π) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- **The level is quantised**: `exp(i S_CS)` is invariant under the basic gauge transformation for every smooth
compactly supported `su(2)`-sized field exactly when `4πκ ∈ ℤ` (Dunne (61)). -/
theorem exp_chernSimons_basicMap_iff (κ : ℝ) :
    (∀ A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ μ, MatSmooth fun y => A y μ) →
      (∀ μ i j, HasCompactSupport fun y => A y μ i j) →
        cexp (I * chernSimons κ (gaugeTr A basicMap basicInv)) = cexp (I * chernSimons κ A)) ↔
      ∃ n : ℤ, 4 * π * κ = n := by
  have key : ∀ A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ μ, MatSmooth fun y => A y μ) →
      (∀ μ i j, HasCompactSupport fun y => A y μ i j) →
        (cexp (I * chernSimons κ (gaugeTr A basicMap basicInv)) = cexp (I * chernSimons κ A) ↔
          cexp (I * ((-(8 * π ^ 2 * κ) : ℝ) : ℂ)) = 1) := fun A hA hAc => by
    rw [chernSimons_gaugeTr_basicMap hA hAc κ]
    have e : I * (chernSimons κ A - 8 * (π : ℂ) ^ 2 * κ) =
        I * chernSimons κ A + I * ((-(8 * π ^ 2 * κ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.exp_add]
    constructor
    · intro h; exact (mul_eq_left₀ (Complex.exp_ne_zero _)).1 h
    · intro h; rw [h, mul_one]
  have h4 : (∃ n : ℤ, -(8 * π ^ 2 * κ) = n * (2 * π)) ↔ ∃ n : ℤ, 4 * π * κ = n := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by push_cast; field_simp at hn ⊢; linarith⟩
    · rintro ⟨n, hn⟩
      exact ⟨-n, by push_cast; rw [← hn]; ring⟩
  have hc0 : ∀ (μ : Fin 3) (i j : Fin 2),
      HasCompactSupport fun y : Fin 3 → ℝ => (fun _ => (0 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)) y μ i j :=
    fun _ _ _ => HasCompactSupport.zero
  constructor
  · intro h
    have hA0 := h (fun _ => 0) matSmooth_zero_field hc0
    rw [key _ matSmooth_zero_field hc0,
      exp_I_mul_eq_one_iff] at hA0
    exact h4.1 hA0
  · intro hn A hA hAc
    rw [key A hA hAc, exp_I_mul_eq_one_iff]
    exact h4.2 hn

/-- **A wrong level**: for `κ = 1/(8π)` the basic gauge transformation changes `exp(i S_CS)` by the factor `−1`, for
every smooth compactly supported field; in particular the level is not quantised (`4πκ = 1/2`). -/
theorem exp_chernSimons_basicMap_wrong {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ μ, MatSmooth fun y => A y μ) (hAc : ∀ μ i j, HasCompactSupport fun y => A y μ i j) :
    cexp (I * chernSimons (1 / (8 * π)) (gaugeTr A basicMap basicInv)) =
      -cexp (I * chernSimons (1 / (8 * π)) A) := by
  rw [chernSimons_gaugeTr_basicMap hA hAc]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : I * (chernSimons (1 / (8 * π)) A - 8 * (π : ℂ) ^ 2 * ((1 / (8 * π) : ℝ) : ℂ)) =
      I * chernSimons (1 / (8 * π)) A + -(π * I) := by
    push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- The wrong level is not quantised. -/
lemma not_quantised_wrong : ¬ ∃ n : ℤ, 4 * π * (1 / (8 * π)) = n := by
  rintro ⟨n, hn⟩
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h : (n : ℝ) = 1 / 2 := by rw [← hn]; field_simp; ring
  have h2 : (2 * n : ℝ) = 1 := by rw [h]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

end Lightlike.Gauge.ChernSimons
