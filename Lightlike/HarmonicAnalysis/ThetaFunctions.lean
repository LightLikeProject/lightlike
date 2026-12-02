import Mathlib

/-!
# The theta functions θ₂, θ₃, θ₄ and their modular transformations

With `q`-convention `e^{πiτ}`: `θ₃(τ) = Σ_n e^{πin²τ}` (Mathlib's `jacobiTheta`), `θ₄(τ) = Σ_n (-1)^n e^{πin²τ}` and
`θ₂(τ) = Σ_n e^{πi(n+1/2)²τ}`, all from Mathlib's two-variable `jacobiTheta₂`. Under `τ ↦ τ + 1`: `θ₃ ↔ θ₄` and
`θ₂ ↦ e^{iπ/4} θ₂`; under `τ ↦ -1/τ` (for `Im τ > 0`): `θ₃ ↦ √(-iτ) θ₃` and `θ₂ ↔ θ₄` with the same factor, the
square root being the principal one (`(-iτ)^{1/2}`, `-iτ` in the right half-plane).
-/

open Complex Real

noncomputable section

namespace Lightlike.HarmonicAnalysis

/-- `θ₃(τ) = Σ_n e^{πin²τ}`. -/
def theta3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

/-- `θ₄(τ) = Σ_n (-1)^n e^{πin²τ}`. -/
def theta4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

/-- `θ₂(τ) = Σ_n e^{πi(n+1/2)²τ} = e^{πiτ/4} Σ_n e^{πinτ} e^{πin²τ}`. -/
def theta2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

lemma theta3_eq_jacobiTheta (τ : ℂ) : theta3 τ = jacobiTheta τ := (jacobiTheta_eq_jacobiTheta₂ τ).symm

lemma exp_pi_I_mul_int_sq_eq (n : ℤ) : cexp (π * I * (n : ℂ) ^ 2) = cexp (π * I * n) := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hk' : ((n : ℂ) * ((n : ℂ) - 1)) = 2 * k := by exact_mod_cast (show n * (n - 1) = 2 * k by omega)
  have : π * I * (n : ℂ) ^ 2 = π * I * n + (k : ℂ) * (2 * π * I) := by linear_combination (π * I) * hk'
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **`θ₃(τ + 1) = θ₄(τ)`.** -/
theorem theta3_add_one (τ : ℂ) : theta3 (τ + 1) = theta4 τ := by
  unfold theta3 theta4 jacobiTheta₂ jacobiTheta₂_term
  congr 1; funext n
  have := exp_pi_I_mul_int_sq_eq n
  rw [show 2 * ↑π * I * ↑n * (1 / 2) + ↑π * I * ↑n ^ 2 * τ = π * I * n + π * I * n ^ 2 * τ by ring,
    show 2 * ↑π * I * ↑n * 0 + ↑π * I * ↑n ^ 2 * (τ + 1) = π * I * n ^ 2 + π * I * n ^ 2 * τ by ring,
    Complex.exp_add, Complex.exp_add, this]

/-- **`θ₄(τ + 1) = θ₃(τ)`.** -/
theorem theta4_add_one (τ : ℂ) : theta4 (τ + 1) = theta3 τ := by
  rw [← theta3_add_one, add_assoc, one_add_one_eq_two]
  unfold theta3; rw [jacobiTheta₂_add_right]

/-- **`θ₂(τ + 1) = e^{iπ/4} θ₂(τ)`.** -/
theorem theta2_add_one (τ : ℂ) : theta2 (τ + 1) = cexp (π * I / 4) * theta2 τ := by
  unfold theta2 jacobiTheta₂ jacobiTheta₂_term
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have := exp_pi_I_mul_int_sq_eq n
  have e1 : π * I * (τ + 1) / 4 + (2 * π * I * n * ((τ + 1) / 2) + π * I * n ^ 2 * (τ + 1)) =
      (π * I / 4 + (π * I * τ / 4 + (2 * π * I * n * (τ / 2) + π * I * n ^ 2 * τ))) +
        (π * I * n ^ 2 + π * I * n) := by ring
  rw [e1, Complex.exp_add, Complex.exp_add (π * I * n ^ 2), this, ← Complex.exp_add,
    show π * I * (n : ℂ) + π * I * n = (n : ℂ) * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma neg_I_mul_re_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-I * τ).re := by
  simpa [mul_re] using hτ

lemma inv_cpow_half_of_re_pos {w : ℂ} (hw : 0 < w.re) : (w⁻¹) ^ (1 / 2 : ℂ) = (w ^ (1 / 2 : ℂ))⁻¹ := by
  rw [Complex.inv_cpow]
  intro h
  have := Complex.arg_eq_pi_iff.1 h
  linarith [this.1]

/-- **`θ₄(-1/τ) = √(-iτ) θ₂(τ)`** for `Im τ > 0`. -/
theorem theta4_S {τ : ℂ} (hτ : 0 < τ.im) : theta4 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta2 τ := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  unfold theta4 theta2
  rw [jacobiTheta₂_functional_equation]
  have e1 : -I * (-1 / τ) = (-I * τ)⁻¹ := by field_simp; ring_nf; simp [Complex.I_sq]
  have e2 : -↑π * I * (1 / 2 : ℂ) ^ 2 / (-1 / τ) = π * I * τ / 4 := by field_simp; ring
  have e3 : (1 / 2 : ℂ) / (-1 / τ) = -(τ / 2) := by field_simp
  have e4 : (-1 : ℂ) / (-1 / τ) = τ := by field_simp
  rw [e1, e2, e3, e4, jacobiTheta₂_neg_left, inv_cpow_half_of_re_pos (neg_I_mul_re_pos hτ)]
  field_simp

/-- **`θ₂(-1/τ) = √(-iτ) θ₄(τ)`** for `Im τ > 0`. -/
theorem theta2_S {τ : ℂ} (hτ : 0 < τ.im) : theta2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta4 τ := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]; exact div_pos hτ (normSq_pos.2 hτ0)
  have h := theta4_S hτ'
  rw [show -1 / (-1 / τ) = τ by field_simp] at h
  have e1 : -I * (-1 / τ) = (-I * τ)⁻¹ := by field_simp; ring_nf; simp [Complex.I_sq]
  rw [e1, inv_cpow_half_of_re_pos (neg_I_mul_re_pos hτ)] at h
  have hne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro hz; exact hτ0 (by simpa using hz.1)
  rw [h]; field_simp

/-- **`θ₃(-1/τ) = √(-iτ) θ₃(τ)`** for `Im τ > 0` (Mathlib's `jacobiTheta_S_smul`). -/
theorem theta3_S {τ : ℂ} (hτ : 0 < τ.im) : theta3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * theta3 τ := by
  have := jacobiTheta_S_smul ⟨τ, hτ⟩
  rw [UpperHalfPlane.modular_S_smul] at this
  simp only [UpperHalfPlane.coe_mk] at this
  rw [theta3_eq_jacobiTheta, theta3_eq_jacobiTheta, show (-1 / τ) = (-τ)⁻¹ by rw [neg_div, one_div, inv_neg]]
  exact this

end Lightlike.HarmonicAnalysis
