import Mathlib
import Lightlike.HarmonicAnalysis.ThetaFunctions

/-!
# Jacobi's identity `θ₃⁴ = θ₂⁴ + θ₄⁴`

From the series of `θ₂, θ₃, θ₄` (`hasSum_theta2`, `hasSum_theta3`, `hasSum_theta4`), the duplication identities
`θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²` (`theta3_sq`), `θ₄(τ)² = θ₃(2τ)² - θ₂(2τ)²` (`theta4_sq`) and `θ₂(τ)² = 2 θ₂(2τ) θ₃(2τ)`
(`theta2_sq`) follow by splitting the double series over `ℤ²` by the parity of `m + n` (`parityEquiv`,
`parityEquiv'`); then `θ₃⁴ - θ₄⁴ = 4 θ₂(2τ)² θ₃(2τ)² = θ₂⁴` (`jacobi_theta_identity`).
-/

open Complex Real

noncomputable section

namespace Lightlike.HarmonicAnalysis


/-! ### Series forms -/

lemma hasSum_theta3 {τ : ℂ} (hτ : 0 < τ.im) : HasSum (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * τ)) (theta3 τ) := by
  have h := hasSum_jacobiTheta₂_term 0 hτ
  unfold jacobiTheta₂_term at h
  simpa [theta3] using h

lemma hasSum_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => cexp (π * I * n) * cexp (π * I * (n : ℂ) ^ 2 * τ)) (theta4 τ) := by
  have h := hasSum_jacobiTheta₂_term (1 / 2) hτ
  refine h.congr_fun fun n => ?_
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add]; congr 1; ring

lemma hasSum_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) (theta2 τ) := by
  have h := (hasSum_jacobiTheta₂_term (τ / 2) hτ).mul_left (cexp (π * I * τ / 4))
  refine h.congr_fun fun n => ?_
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add]; congr 1; ring

lemma hasSum_sq {f : ℤ → ℂ} {s : ℂ} (h : HasSum f s) : HasSum (fun p : ℤ × ℤ => f p.1 * f p.2) (s ^ 2) := by
  have hn := (summable_norm_iff (E := ℂ)).2 h.summable
  rw [sq]
  exact h.mul h (summable_mul_of_summable_norm hn hn)

lemma hasSum_mul' {f g : ℤ → ℂ} {s t : ℂ} (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (s * t) := by
  have hfn := (summable_norm_iff (E := ℂ)).2 hf.summable
  have hgn := (summable_norm_iff (E := ℂ)).2 hg.summable
  exact hf.mul hg (summable_mul_of_summable_norm hfn hgn)

/-! ### Splitting `ℤ²` by parity -/

/-- `(a, b) ↦ (a + b, a - b)` on the left, `(a, b) ↦ (a + b + 1, a - b)` on the right: the pairs `(m, n)` with `m + n`
even, resp. odd. -/
def parityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective (Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))) <| by
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
        first
        | (obtain ⟨h1, h2⟩ := h; congr 1 <;> (try ext) <;> simp <;> omega)
        | (exfalso; obtain ⟨h1, h2⟩ := h; omega)
    · rintro ⟨m, n⟩
      rcases Int.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨Sum.inl (k, m - k), by simp only [Sum.elim_inl, Prod.mk.injEq]; omega⟩
      · exact ⟨Sum.inr (k, m - k - 1), by simp only [Sum.elim_inr, Prod.mk.injEq]; omega⟩

/-- `(a, b) ↦ (a + b, a - b - 1)` on the left, `(a, b) ↦ (a + b, b - a)` on the right. -/
def parityEquiv' : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective (Sum.elim (fun p => (p.1 + p.2, p.1 - p.2 - 1)) (fun p => (p.1 + p.2, p.2 - p.1))) <| by
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
        first
        | (obtain ⟨h1, h2⟩ := h; congr 1 <;> (try ext) <;> simp <;> omega)
        | (exfalso; obtain ⟨h1, h2⟩ := h; omega)
    · rintro ⟨m, n⟩
      rcases Int.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨Sum.inr (m - k, k), by simp only [Sum.elim_inr, Prod.mk.injEq]; omega⟩
      · exact ⟨Sum.inl (k + 1, m - k - 1), by simp only [Sum.elim_inl, Prod.mk.injEq]; omega⟩

@[simp] lemma parityEquiv_inl (p : ℤ × ℤ) : parityEquiv (Sum.inl p) = (p.1 + p.2, p.1 - p.2) := rfl
@[simp] lemma parityEquiv_inr (p : ℤ × ℤ) : parityEquiv (Sum.inr p) = (p.1 + p.2 + 1, p.1 - p.2) := rfl
@[simp] lemma parityEquiv'_inl (p : ℤ × ℤ) : parityEquiv' (Sum.inl p) = (p.1 + p.2, p.1 - p.2 - 1) := rfl
@[simp] lemma parityEquiv'_inr (p : ℤ × ℤ) : parityEquiv' (Sum.inr p) = (p.1 + p.2, p.2 - p.1) := rfl

lemma hasSum_split {e : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ} {f : ℤ × ℤ → ℂ} {s A B : ℂ} (hf : HasSum f s)
    (hA : HasSum (f ∘ e ∘ Sum.inl) A) (hB : HasSum (f ∘ e ∘ Sum.inr) B) : s = A + B :=
  ((e.hasSum_iff.2 hf)).unique (HasSum.sum hA hB)

lemma neg_cexp (y : ℂ) : -cexp y = cexp (y + π * I) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-! ### The duplication identities -/

/-- **`θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²`.** -/
theorem theta3_sq {τ : ℂ} (hτ : 0 < τ.im) : theta3 τ ^ 2 = theta3 (2 * τ) ^ 2 + theta2 (2 * τ) ^ 2 := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  refine hasSum_split (e := parityEquiv) (hasSum_sq (hasSum_theta3 hτ)) ?_ ?_
  · refine (hasSum_sq (hasSum_theta3 h2)).congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv_inl, ← Complex.exp_add]
    congr 1; push_cast; ring
  · refine (hasSum_sq (hasSum_theta2 h2)).congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv_inr, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- **`θ₄(τ)² = θ₃(2τ)² - θ₂(2τ)²`.** -/
theorem theta4_sq {τ : ℂ} (hτ : 0 < τ.im) : theta4 τ ^ 2 = theta3 (2 * τ) ^ 2 - theta2 (2 * τ) ^ 2 := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  rw [sub_eq_add_neg]
  refine hasSum_split (e := parityEquiv) (hasSum_sq (hasSum_theta4 hτ)) ?_ ?_
  · refine (hasSum_sq (hasSum_theta3 h2)).congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv_inl, ← Complex.exp_add]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨p.1, by push_cast; ring⟩
  · refine (hasSum_sq (hasSum_theta2 h2)).neg.congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv_inr, ← Complex.exp_add, neg_cexp]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨p.1, by push_cast; ring⟩

/-- **`θ₂(τ)² = 2 θ₂(2τ) θ₃(2τ)`.** -/
theorem theta2_sq {τ : ℂ} (hτ : 0 < τ.im) : theta2 τ ^ 2 = 2 * theta2 (2 * τ) * theta3 (2 * τ) := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  rw [show 2 * theta2 (2 * τ) * theta3 (2 * τ) = theta3 (2 * τ) * theta2 (2 * τ) + theta3 (2 * τ) * theta2 (2 * τ) by
    ring]
  refine hasSum_split (e := parityEquiv') (hasSum_sq (hasSum_theta2 hτ)) ?_ ?_
  · refine (hasSum_mul' (hasSum_theta3 h2) (hasSum_theta2 h2)).congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv'_inl, ← Complex.exp_add]
    congr 1; push_cast; ring
  · refine (hasSum_mul' (hasSum_theta3 h2) (hasSum_theta2 h2)).congr_fun fun p => ?_
    simp only [Function.comp_apply, parityEquiv'_inr, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- **Jacobi's identity `θ₃⁴ = θ₂⁴ + θ₄⁴`** on the upper half-plane. -/
theorem jacobi_theta_identity {τ : ℂ} (hτ : 0 < τ.im) : theta3 τ ^ 4 = theta2 τ ^ 4 + theta4 τ ^ 4 := by
  have h3 := theta3_sq hτ
  have h4 := theta4_sq hτ
  have h2 := theta2_sq hτ
  calc theta3 τ ^ 4 = (theta3 τ ^ 2) ^ 2 := by ring
    _ = (theta2 τ ^ 2) ^ 2 + (theta4 τ ^ 2) ^ 2 := by rw [h3, h4, h2]; ring
    _ = _ := by ring

end Lightlike.HarmonicAnalysis
