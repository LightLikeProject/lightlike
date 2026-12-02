import Mathlib
import Lightlike.HarmonicAnalysis.ThetaFunctions

/-!
# The Dedekind η under `τ ↦ τ + 1` and `τ ↦ -1/τ`

`η(τ + 1) = e^{iπ/12} η(τ)` (`eta_add_one`), and `η(-1/τ) = √(-iτ) η(τ)` for `Im τ > 0` (`eta_S`), with Mathlib's
`ModularForm.eta`. The second follows from the transformation of `E₂` (`E2_slash_action`): both sides have the
logarithmic derivative `(πi/12) E₂(τ) + 1/(2τ)` (`logDeriv_eta_eq_E2`), so their ratio is constant on the connected
upper half-plane, and it is `1` at `τ = i`.
-/

open Complex Real EisensteinSeries
open UpperHalfPlane hiding I

noncomputable section

namespace Lightlike.HarmonicAnalysis

/-- **`η(τ + 1) = e^{iπ/12} η(τ)`.** -/
theorem eta_add_one (z : ℂ) : ModularForm.eta (z + 1) = cexp (π * I / 12) * ModularForm.eta z := by
  unfold ModularForm.eta
  have hq : ∀ n : ℕ, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp,
      show 2 * π * I * ((n : ℂ) + 1) * (z + 1) = 2 * π * I * (n + 1) * z + ((n + 1 : ℕ) : ℂ) * (2 * π * I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [hq]
  rw [← mul_assoc]
  congr 1
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `E₂(-1/τ) = τ² E₂(τ) - 6iτ/π`, from `E2_slash_action` at `S`. -/
lemma E2_S_explicit (z : ℍ) : E2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2 z - 6 * I * z / π := by
  have h := congrFun (E2_slash_action ModularGroup.S) z
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, D2_S, smul_eq_mul, riemannZeta_two] at h
  simp only [ModularGroup.denom_S] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h
  field_simp
  linear_combination h

lemma im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]; exact div_pos hz (normSq_pos.2 hz0)

lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) : -I * z ∈ slitPlane :=
  Or.inl (by simpa [mul_re] using hz)

/-- `logDeriv` of `z ↦ η(-1/z)` on the upper half-plane. -/
lemma logDeriv_eta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (fun z => ModularForm.eta (-1 / z)) τ = (π * I / 12) * E2 ⟨τ, hτ⟩ + 1 / (2 * τ) := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS : (-1 / τ) = ((ModularGroup.S • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ) := by
    rw [modular_S_smul]; simp [neg_div, inv_neg]
  have hg : HasDerivAt (fun z : ℂ => -1 / z) (1 / τ ^ 2) τ := by
    have := (hasDerivAt_inv hτ0).neg
    convert this using 1
    · funext z; simp [neg_div]
    · field_simp
  have hcomp : logDeriv (fun z => ModularForm.eta (-1 / z)) τ =
      logDeriv ModularForm.eta (-1 / τ) * (1 / τ ^ 2) := by
    have := logDeriv_comp (f := ModularForm.eta) (g := fun z : ℂ => -1 / z) (x := τ)
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im_neg_inv_pos hτ)) hg.differentiableAt
    rw [hg.deriv] at this
    exact this
  rw [hcomp, hS, ModularForm.logDeriv_eta_eq_E2, E2_S_explicit]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `logDeriv` of `z ↦ √(-iz) η(z)` on the upper half-plane. -/
lemma logDeriv_sqrt_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (fun z => (-I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z) τ =
      (π * I / 12) * E2 ⟨τ, hτ⟩ + 1 / (2 * τ) := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hw : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0
  have hc : HasDerivAt (fun z : ℂ => (-I * z) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (-I * τ) ^ ((1 / 2 : ℂ) - 1) * (-I)) τ := by
    have h := ((hasDerivAt_id τ).const_mul (-I)).cpow_const (c := (1 / 2 : ℂ))
      (by simpa using neg_I_mul_mem_slitPlane hτ)
    simpa using h
  have hc0 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact hw h.1
  rw [logDeriv_fun_mul (f := fun z : ℂ => (-I * z) ^ (1 / 2 : ℂ)) (g := ModularForm.eta) τ hc0
    (ModularForm.eta_ne_zero hτ) hc.differentiableAt
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ)]
  have hE := ModularForm.logDeriv_eta_eq_E2 ⟨τ, hτ⟩
  rw [hE, logDeriv_apply, hc.deriv, Complex.cpow_sub _ _ hw, Complex.cpow_one]
  field_simp
  ring_nf

/-- **`η(-1/τ) = √(-iτ) η(τ)`** for `Im τ > 0`, the principal square root (`-iτ` in the right half-plane). -/
theorem eta_S {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  set f : ℂ → ℂ := fun z => ModularForm.eta (-1 / z) with hf
  set g : ℂ → ℂ := fun z => (-I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z with hg
  have hne0 : ∀ z ∈ U, z ≠ 0 := fun z hz h => by rw [h] at hz; simp [hUdef] at hz
  have hfd : ∀ z ∈ U, DifferentiableAt ℂ f z := fun z hz =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im_neg_inv_pos hz)).comp z
      ((differentiableAt_const _).div differentiableAt_id (hne0 z hz))
  have hgd : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz =>
    ((((hasDerivAt_id z).const_mul (-I)).cpow_const (c := (1 / 2 : ℂ))
      (by simpa using neg_I_mul_mem_slitPlane hz)).differentiableAt).mul
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz)
  have hf0 : ∀ z ∈ U, f z ≠ 0 := fun z hz => ModularForm.eta_ne_zero (im_neg_inv_pos hz)
  have hg0 : ∀ z ∈ U, g z ≠ 0 := fun z hz => by
    refine mul_ne_zero ?_ (ModularForm.eta_ne_zero hz)
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (hne0 z hz) h.1
  have hL : ∀ z (hz : z ∈ U), logDeriv f z = logDeriv g z := fun z hz => by
    rw [hf, hg, logDeriv_eta_neg_inv hz, logDeriv_sqrt_mul_eta hz]
  have hhd : DifferentiableOn ℂ (fun z => f z / g z) U := fun z hz =>
    ((hfd z hz).div (hgd z hz) (hg0 z hz)).differentiableWithinAt
  have hderiv : U.EqOn (deriv fun z => f z / g z) 0 := by
    intro z hz
    rw [deriv_fun_div (hfd z hz) (hgd z hz) (hg0 z hz)]
    have h1 : deriv f z = logDeriv f z * f z := by rw [logDeriv_apply]; field_simp [hf0 z hz]
    have h2 : deriv g z = logDeriv g z * g z := by rw [logDeriv_apply]; field_simp [hg0 z hz]
    rw [h1, h2, hL z hz, Pi.zero_apply, div_eq_zero_iff]
    left; ring
  have hI : (I : ℂ) ∈ U := by simp [hUdef]
  have hconst := hU.is_const_of_deriv_eq_zero hUc hhd hderiv hτ hI
  have hfI : f I = ModularForm.eta I := by simp [hf, div_I]
  have hgI : g I = ModularForm.eta I := by
    simp only [hg]
    rw [show -I * I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg], Complex.one_cpow, one_mul]
  rw [hfI, hgI, div_self (ModularForm.eta_ne_zero (by simp : (0 : ℝ) < (I : ℂ).im))] at hconst
  have := hg0 τ hτ
  rw [div_eq_one_iff_eq this] at hconst
  exact hconst

end Lightlike.HarmonicAnalysis
