import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockDefs
import Lightlike.Lorentz.SL2RPlancherel.LadderOppositeSurjective

/-!
# Surjectivity of the odd opposite-sign blocks

The profile of the odd block `(1/2 + s, -(1/2 + l))` is `(-1)^l · 2 cosh(ξ/2)` times the profile `hLRN l G s` of the even
opposite-sign block (`oppProf_eq`): conjugating the ladders of the half-integral types by the factor `2 cosh(ξ/2)` shifts the
type by `(1/2, -1/2)`.  Hence the even surjectivity theorem gives the odd one (`exists_oppProf_eq`): every test function of
`(0, ∞)` orthogonal to the finitely many moment functions is the profile of an opposite-sign block of some generator.
-/

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The factor `2 cosh(ξ/2)`. -/
def cH (ξ : ℝ) : ℂ := ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ)

lemma hasDerivAt_cH (ξ : ℝ) : HasDerivAt cH ((Real.sinh (ξ / 2) : ℝ) : ℂ) ξ := by
  have h : HasDerivAt (fun x : ℝ => 2 * Real.cosh (x / 2)) (Real.sinh (ξ / 2)) ξ := by
    have := ((Real.hasDerivAt_cosh (ξ / 2)).comp ξ ((hasDerivAt_id' ξ).div_const 2)).const_mul 2
    refine this.congr_deriv ?_
    ring
  exact h.ofReal_comp

lemma cH_ne_zero (ξ : ℝ) : cH ξ ≠ 0 := by
  unfold cH
  exact_mod_cast (by positivity : (2 * Real.cosh (ξ / 2)) ≠ 0)

lemma sinh_cosh_half (ξ : ℝ) :
    ((Real.sinh ξ : ℝ) : ℂ) = 2 * ((Real.sinh (ξ / 2) : ℝ) : ℂ) * ((Real.cosh (ξ / 2) : ℝ) : ℂ) ∧
    ((Real.cosh ξ : ℝ) : ℂ) = ((Real.cosh (ξ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sinh (ξ / 2) : ℝ) : ℂ) ^ 2 ∧
    ((Real.cosh (ξ / 2) : ℝ) : ℂ) ^ 2 - ((Real.sinh (ξ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := Real.sinh_two_mul (ξ / 2)
    rw [show 2 * (ξ / 2) = ξ by ring] at this
    rw [this]; push_cast; ring
  · have := Real.cosh_two_mul (ξ / 2)
    rw [show 2 * (ξ / 2) = ξ by ring] at this
    rw [this]; push_cast; ring
  · have := Real.cosh_sq_sub_sinh_sq (ξ / 2)
    exact_mod_cast this

/-- **Conjugating a raising ladder by `2 cosh(ξ/2)`** shifts its type by `(1/2, -1/2)`. -/
lemma ladUp_cH_mul (a r : ℝ) {F : ℝ → ℂ} {ξ : ℝ} (hξ : 0 < ξ) (hF : DifferentiableAt ℝ F ξ) :
    ladUp (a + 1 / 2) (r - 1 / 2) (fun x => cH x * F x) ξ = cH ξ * ladUp a r F ξ := by
  have hs : (Real.sinh ξ : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 hξ).ne'
  obtain ⟨e1, e2, e3⟩ := sinh_cosh_half ξ
  unfold ladUp ladCoeff
  have hd : deriv (fun x => cH x * F x) ξ = ((Real.sinh (ξ / 2) : ℝ) : ℂ) * F ξ + cH ξ * deriv F ξ :=
    ((hasDerivAt_cH ξ).mul hF.hasDerivAt).deriv
  rw [hd]
  simp only [cH, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have hc : ((Real.cosh (ξ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have hS : ((Real.sinh (ξ / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_pos_iff.2 (by linarith : 0 < ξ / 2)).ne'
  rw [e1, e2]
  field_simp
  linear_combination (-(F ξ)) * e3
  
lemma ladDown_eq_neg (a b : ℝ) (F : ℝ → ℂ) (ξ : ℝ) :
    ladDown a b F ξ = -ladUp (-a) (-b) F ξ := by
  unfold ladDown ladUp ladCoeff
  push_cast
  ring

/-- **Conjugating a lowering ladder by `2 cosh(ξ/2)`** shifts its type by `(-1/2, 1/2)`. -/
lemma ladDown_cH_mul (a r : ℝ) {F : ℝ → ℂ} {ξ : ℝ} (hξ : 0 < ξ) (hF : DifferentiableAt ℝ F ξ) :
    ladDown (a - 1 / 2) (r + 1 / 2) (fun x => cH x * F x) ξ = cH ξ * ladDown a r F ξ := by
  rw [ladDown_eq_neg, ladDown_eq_neg]
  have := ladUp_cH_mul (-a) (-r) hξ hF
  rw [show -(a - 1 / 2) = -a + 1 / 2 by ring, show -(r + 1 / 2) = -r - 1 / 2 by ring, this]
  ring

lemma ladDown_congr_nhds (a r : ℝ) {F F' : ℝ → ℂ} {ξ : ℝ} (h : F =ᶠ[nhds ξ] F') :
    ladDown a r F ξ = ladDown a r F' ξ := by
  unfold ladDown
  rw [h.deriv_eq, h.self_of_nhds]

lemma ladUp_const_mul (a r : ℝ) (k : ℂ) {F : ℝ → ℂ} {ξ : ℝ} (hF : DifferentiableAt ℝ F ξ) :
    ladUp a r (fun x => k * F x) ξ = k * ladUp a r F ξ := by
  unfold ladUp
  rw [deriv_const_mul k hF]
  ring

lemma ladDown_const_mul (a r : ℝ) (k : ℂ) {F : ℝ → ℂ} {ξ : ℝ} (hF : DifferentiableAt ℝ F ξ) :
    ladDown a r (fun x => k * F x) ξ = k * ladDown a r F ξ := by
  unfold ladDown
  rw [deriv_const_mul k hF]
  ring

lemma contDiff_profile (k : ℕ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (profile k G) := by
  unfold profile
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.pow k)).mul
    ((contDiff_iteratedDeriv_infty hG k).comp Real.contDiff_cosh)

lemma differentiableAt_profile (k : ℕ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (ξ : ℝ) :
    DifferentiableAt ℝ (profile k G) ξ :=
  ((contDiff_profile k hG).differentiable (by simp)) ξ

lemma differentiableAt_cH_mul {F : ℝ → ℂ} {ξ : ℝ} (hF : DifferentiableAt ℝ F ξ) :
    DifferentiableAt ℝ (fun x => cH x * F x) ξ :=
  (hasDerivAt_cH ξ).differentiableAt.mul hF

/-- `ladDown (-l) 0` lowers the profile `sinh^l G^{(l)}` to `-(sinh^{l+1} G^{(l+1)})`. -/
lemma ladDown_profile {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (l : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ladDown (-(l : ℝ)) 0 (profile l G) ξ = -profile (l + 1) G ξ := by
  rw [ladDown_eq_neg, neg_neg, neg_zero, ladUp_profile l hG hξ]

/-- **The base chain of the odd opposite-sign block**: `oppLow G l = (-1)^l · 2 cosh(ξ/2) · sinh^l G^{(l)}(cosh ξ)`. -/
theorem oppLow_eq {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (l : ℕ) :
    ∀ ξ : ℝ, 0 < ξ → oppLow G l ξ = (-1 : ℂ) ^ l * (cH ξ * profile l G ξ) := by
  induction l with
  | zero =>
    intro ξ _
    simp [oppLow, prof0, cH, profile]
  | succ l ih =>
    intro ξ hξ
    have hev : oppLow G l =ᶠ[nhds ξ] fun x => cH x * ((-1 : ℂ) ^ l * profile l G x) := by
      filter_upwards [Ioi_mem_nhds hξ] with x hx
      rw [ih x hx]; ring
    simp only [oppLow]
    rw [ladDown_congr_nhds _ _ hev]
    have hd : DifferentiableAt ℝ (fun x => (-1 : ℂ) ^ l * profile l G x) ξ :=
      (differentiableAt_profile l hG ξ).const_mul _
    have := ladDown_cH_mul (-(l : ℝ)) 0 hξ hd
    rw [zero_add] at this
    rw [show -(1 / 2 : ℝ) - (l : ℝ) = -(l : ℝ) - 1 / 2 by ring, this,
      ladDown_const_mul _ _ _ (differentiableAt_profile l hG ξ), ladDown_profile hG l hξ]
    ring

/-- **The odd opposite-sign profile is `(-1)^l 2 cosh(ξ/2)` times the even one**: for `ξ > 0`,
`oppProf G s l ξ = (-1)^l · 2 cosh(ξ/2) · hLRN l G s ξ`. -/
theorem oppProf_eq {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (s l : ℕ) :
    ∀ ξ : ℝ, 0 < ξ → oppProf G s l ξ = (-1 : ℂ) ^ l * (cH ξ * hLRN l G s ξ) := by
  induction s with
  | zero =>
    intro ξ hξ
    simp only [oppProf, hLRN]
    exact oppLow_eq hG l ξ hξ
  | succ s ih =>
    intro ξ hξ
    have hev : oppProf G s l =ᶠ[nhds ξ] fun x => cH x * ((-1 : ℂ) ^ l * hLRN l G s x) := by
      filter_upwards [Ioi_mem_nhds hξ] with x hx
      rw [ih x hx]; ring
    simp only [oppProf]
    rw [ladUp_congr _ _ hev]
    have hdh : DifferentiableAt ℝ (hLRN l G s) ξ :=
      ((contDiffOn_hLRN l hG s).contDiffAt (Ioi_mem_nhds hξ)).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun x => (-1 : ℂ) ^ l * hLRN l G s x) ξ := hdh.const_mul _
    have := ladUp_cH_mul (s : ℝ) (-(l : ℝ)) hξ hd
    rw [show (1 / 2 : ℝ) + (s : ℝ) = (s : ℝ) + 1 / 2 by ring,
      show -(1 / 2 : ℝ) - (l : ℝ) = -(l : ℝ) - 1 / 2 by ring, this, ladUp_const_mul _ _ _ hdh]
    simp only [hLRN]
    ring

/-- The moment function `φ_i / (2 cosh(ξ/2))` of the odd opposite-sign block `(1/2 + s, -(1/2 + l))`. -/
def oppMom (s l i : ℕ) (ξ : ℝ) : ℝ := phiN l s i ξ / (2 * Real.cosh (ξ / 2))

lemma contDiff_cH_inv : ContDiff ℝ ∞ (fun ξ : ℝ => (((2 * Real.cosh (ξ / 2))⁻¹ : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  refine ContDiff.inv (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2))) fun x => ?_
  positivity

/-- **Every test function orthogonal to the moment functions is the profile of an odd opposite-sign block**: for
`H` smooth with compact support in `(0, ∞)` and `∫ H · φ_i/(2 cosh(ξ/2)) · sinh = 0` for `s - l ≤ i < s`, there is a
generator `G` with `oppProf G s l = H` on `(0, ∞)`. -/
theorem exists_oppProf_eq (s l : ℕ) {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hsub : tsupport H ⊆ Ioi 0)
    (hmom : ∀ i : ℕ, s ≤ i + l → i < s →
      ∫ ξ in Ioi (0 : ℝ), H ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) = 0) :
    ∃ G : ℝ → ℂ, IsGen G ∧ ∀ ξ : ℝ, 0 < ξ → oppProf G s l ξ = H ξ := by
  set H' : ℝ → ℂ := fun ξ => ((-1 : ℂ) ^ l)⁻¹ * ((((2 * Real.cosh (ξ / 2))⁻¹ : ℝ) : ℂ) * H ξ) with hH'
  have hH's : ContDiff ℝ ∞ H' := contDiff_const.mul (contDiff_cH_inv.mul hH)
  have hsupp : tsupport H' ⊆ tsupport H := by
    refine closure_mono fun x hx => ?_
    simp only [Function.mem_support, hH'] at hx ⊢
    intro h0
    exact hx (by rw [h0]; simp)
  have hH'c : HasCompactSupport H' := hc.mono' (subset_tsupport _ |>.trans hsupp)
  have hmom' : ∀ i : ℕ, s ≤ i + l → i < s →
      ∫ ξ in Ioi (0 : ℝ), H' ξ * ((phiN l s i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) = 0 := by
    intro i h1 h2
    have := hmom i h1 h2
    have e : ∫ ξ in Ioi (0 : ℝ), H' ξ * ((phiN l s i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) =
        ((-1 : ℂ) ^ l)⁻¹ * ∫ ξ in Ioi (0 : ℝ), H ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [hH', oppMom]
      push_cast
      ring
    rw [e, this, mul_zero]
  obtain ⟨G, hGs, hGc, hG⟩ := exists_hLRN_eq l s hH's hH'c (hsupp.trans hsub) hmom'
  refine ⟨G, ⟨hGs, hGc⟩, fun ξ hξ => ?_⟩
  rw [oppProf_eq hGs s l ξ hξ, hG ξ hξ]
  have hne : cH ξ ≠ 0 := cH_ne_zero ξ
  simp only [hH', cH]
  have hne' : ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) ≠ 0 := hne
  rw [Complex.ofReal_inv]
  field_simp

end Lightlike.Lorentz.SL2ROddPlancherel
