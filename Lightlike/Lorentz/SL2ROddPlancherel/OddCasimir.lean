import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockDefs
import Lightlike.Lorentz.SL2ROddPlancherel.OddFForm
import Lightlike.Lorentz.SL2ROddPlancherel.AbelMulV
import Lightlike.Lorentz.SL2RPlancherel.AbelCasimirTransform
import Lightlike.Lorentz.SL2RPlancherel.Linearity
import Lightlike.Lorentz.SL2RPlancherel.CasimirPlancherel
import Lightlike.Lorentz.SL2ROddPlancherel.AbelMulVFourier

/-!
# The Casimir operator on the odd base block

For a generator `G` (smooth with compact support) the odd base profile `prof0 G ξ = 2 cosh(ξ/2) G(cosh ξ)` has ladder
type `(1/2, -1/2)` and

  `radialCasimir (1/2) (-1/2) (prof0 G) = - prof0 (Qodd G)`,   `Qodd G v = (v² - 1) G'' + (3v - 1) G' + (3/4) G`
  (`radialCasimir_prof0`),

where `Qodd G` is again a generator (`isGen_Qodd`).  On the spectral side the Abel transform of `Qodd G` is
`g'' + tanh(t/2) g'` with `g = 𝒜G` (`abelTransform_Qodd`), which is `(h'' - h/4) / (2 cosh(t/2))` for `h = 2 cosh(t/2) g`
(`deriv_deriv_twoCosh`); hence `ĥ[Qodd G](ρ) = -(1/4 + ρ²) ĥ[G](ρ)` (`oddHat_abel_Qodd`): the Casimir acts on the
spectral side of the odd base block by multiplication with `-(1/4 + ρ²)`.
-/

open MeasureTheory Set Complex
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The odd Casimir operator on generators: `(v² - 1) G'' + (3v - 1) G' + (3/4) G`. -/
def Qodd (G : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((v ^ 2 - 1 : ℝ) : ℂ) * deriv (deriv G) v + ((3 * v - 1 : ℝ) : ℂ) * deriv G v + (3 / 4 : ℂ) * G v

lemma isGen_Qodd {G : ℝ → ℂ} (h : IsGen G) : IsGen (Qodd G) := by
  obtain ⟨hG, hc⟩ := h
  have h1 : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv G)) := (contDiff_infty_iff_deriv.mp h1).2
  refine ⟨?_, ?_⟩
  · unfold Qodd
    have e1 : ContDiff ℝ ∞ fun v : ℝ => ((v ^ 2 - 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)
    have e2 : ContDiff ℝ ∞ fun v : ℝ => ((3 * v - 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ((e1.mul h2).add (e2.mul h1)).add (contDiff_const.mul hG)
  · unfold Qodd
    exact ((hc.deriv.deriv.mul_left).add (hc.deriv.mul_left)).add (hc.mul_left)

/-- The derivative of the base profile. -/
lemma hasDerivAt_prof0 {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (ξ : ℝ) :
    HasDerivAt (prof0 G)
      (((Real.sinh (ξ / 2) : ℝ) : ℂ) * G (Real.cosh ξ) +
        ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ))) ξ := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have h1 : HasDerivAt (fun ξ : ℝ => 2 * Real.cosh (ξ / 2)) (Real.sinh (ξ / 2)) ξ := by
    have := ((Real.hasDerivAt_cosh (ξ / 2)).comp ξ ((hasDerivAt_id ξ).div_const 2)).const_mul 2
    exact this.congr_deriv (by ring)
  have ha := h1.ofReal_comp
  have hH : HasDerivAt (fun ξ : ℝ => G (Real.cosh ξ)) (Real.sinh ξ • deriv G (Real.cosh ξ)) ξ :=
    (hGd (Real.cosh ξ)).hasDerivAt.scomp ξ (Real.hasDerivAt_cosh ξ)
  rw [Complex.real_smul] at hH
  exact (ha.mul hH).congr_deriv (by ring)

/-- The second derivative of the base profile. -/
lemma hasDerivAt_prof0_deriv {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => ((Real.sinh (ξ / 2) : ℝ) : ℂ) * G (Real.cosh ξ) +
        ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ)))
      (((Real.cosh (ξ / 2) / 2 : ℝ) : ℂ) * G (Real.cosh ξ) +
          ((Real.sinh (ξ / 2) : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ)) +
        (((Real.sinh (ξ / 2) : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ)) +
          ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * (((Real.cosh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ) +
            ((Real.sinh ξ : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv (deriv G) (Real.cosh ξ))))) ξ := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hG1 : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hG1d : Differentiable ℝ (deriv G) := hG1.differentiable (by simp)
  have hs2 : HasDerivAt (fun ξ : ℝ => Real.sinh (ξ / 2)) (Real.cosh (ξ / 2) / 2) ξ := by
    have := (Real.hasDerivAt_sinh (ξ / 2)).comp ξ ((hasDerivAt_id ξ).div_const 2)
    exact this.congr_deriv (by ring)
  have hc2 : HasDerivAt (fun ξ : ℝ => 2 * Real.cosh (ξ / 2)) (Real.sinh (ξ / 2)) ξ := by
    have := ((Real.hasDerivAt_cosh (ξ / 2)).comp ξ ((hasDerivAt_id ξ).div_const 2)).const_mul 2
    exact this.congr_deriv (by ring)
  have hH : HasDerivAt (fun ξ : ℝ => G (Real.cosh ξ)) (Real.sinh ξ • deriv G (Real.cosh ξ)) ξ :=
    (hGd (Real.cosh ξ)).hasDerivAt.scomp ξ (Real.hasDerivAt_cosh ξ)
  have hH1 : HasDerivAt (fun ξ : ℝ => deriv G (Real.cosh ξ))
      (Real.sinh ξ • deriv (deriv G) (Real.cosh ξ)) ξ :=
    (hG1d (Real.cosh ξ)).hasDerivAt.scomp ξ (Real.hasDerivAt_cosh ξ)
  rw [Complex.real_smul] at hH hH1
  have hsh : HasDerivAt (fun ξ : ℝ => ((Real.sinh ξ : ℝ) : ℂ)) ((Real.cosh ξ : ℝ) : ℂ) ξ :=
    (Real.hasDerivAt_sinh ξ).ofReal_comp
  exact ((hs2.ofReal_comp.mul hH).add (hc2.ofReal_comp.mul (hsh.mul hH1))).congr_deriv (by simp only [Pi.mul_apply])

/-- The algebra of the half-angle variables behind `radialCasimir_prof0`. -/
lemma casimir_alg (P Q S C G0 G1 G2 : ℂ) (hS : S = 2 * P * Q) (hC : C = Q ^ 2 + P ^ 2)
    (hqp : Q ^ 2 - P ^ 2 = 1) (hS0 : S ≠ 0) :
    -((Q / 2) * G0 + P * (S * G1) + (P * (S * G1) + 2 * Q * (C * G1 + S * (S * G2)))) -
        (C / S) * (P * G0 + 2 * Q * (S * G1)) +
      (((1 / 2) ^ 2 + (-(1 / 2)) ^ 2 + 2 * (1 / 2) * (-(1 / 2)) * C) / S ^ 2) * (2 * Q * G0) =
    -(2 * Q * ((C ^ 2 - 1) * G2 + (3 * C - 1) * G1 + (3 / 4) * G0)) := by
  have key : S ^ 2 * ((-((Q / 2) * G0 + P * (S * G1) + (P * (S * G1) + 2 * Q * (C * G1 + S * (S * G2)))) -
        (C / S) * (P * G0 + 2 * Q * (S * G1)) +
      (((1 / 2) ^ 2 + (-(1 / 2)) ^ 2 + 2 * (1 / 2) * (-(1 / 2)) * C) / S ^ 2) * (2 * Q * G0)) -
      (-(2 * Q * ((C ^ 2 - 1) * G2 + (3 * C - 1) * G1 + (3 / 4) * G0)))) = 0 := by
    have e : S ^ 2 * ((-((Q / 2) * G0 + P * (S * G1) + (P * (S * G1) + 2 * Q * (C * G1 + S * (S * G2)))) -
        (C / S) * (P * G0 + 2 * Q * (S * G1)) +
      (((1 / 2) ^ 2 + (-(1 / 2)) ^ 2 + 2 * (1 / 2) * (-(1 / 2)) * C) / S ^ 2) * (2 * Q * G0)) -
      (-(2 * Q * ((C ^ 2 - 1) * G2 + (3 * C - 1) * G1 + (3 / 4) * G0)))) =
        -S ^ 2 * ((Q / 2) * G0 + P * (S * G1) + (P * (S * G1) + 2 * Q * (C * G1 + S * (S * G2)))) -
          C * S * (P * G0 + 2 * Q * (S * G1)) +
          ((1 / 2) ^ 2 + (-(1 / 2)) ^ 2 + 2 * (1 / 2) * (-(1 / 2)) * C) * (2 * Q * G0) +
          S ^ 2 * (2 * Q * ((C ^ 2 - 1) * G2 + (3 * C - 1) * G1 + (3 / 4) * G0)) := by
      field_simp
      ring
    rw [e, hS, hC]
    linear_combination (-Q * (-2 * G0 * P ^ 2 + G0 - 8 * G1 * P ^ 2 * Q ^ 2 + 8 * G2 * P ^ 4 * Q ^ 2 -
      8 * G2 * P ^ 2 * Q ^ 4 - 8 * G2 * P ^ 2 * Q ^ 2)) * hqp
  have h2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS0
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h2)

/-- **The Casimir of the odd base profile**: for `ξ > 0`,
`radialCasimir (1/2) (-(1/2)) (prof0 G) ξ = -(prof0 (Qodd G) ξ)`. -/
theorem radialCasimir_prof0 {G : ℝ → ℂ} (h : IsGen G) {ξ : ℝ} (hξ : 0 < ξ) :
    radialCasimir (1 / 2) (-(1 / 2)) (prof0 G) ξ = -(prof0 (Qodd G) ξ) := by
  have hG := h.1
  have h1 : deriv (prof0 G) = fun ξ : ℝ => ((Real.sinh (ξ / 2) : ℝ) : ℂ) * G (Real.cosh ξ) +
        ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv G (Real.cosh ξ)) :=
    funext fun ξ => (hasDerivAt_prof0 hG ξ).deriv
  have h2 := (hasDerivAt_prof0_deriv hG ξ).deriv
  unfold radialCasimir
  rw [h1, h2]
  have hpq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hs : Real.sinh ξ = 2 * Real.sinh (ξ / 2) * Real.cosh (ξ / 2) := by
    conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
    exact Real.sinh_two_mul _
  have hc : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2 := by
    conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
    exact Real.cosh_two_mul _
  have hS0 : ((Real.sinh ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 hξ).ne'
  have key := casimir_alg ((Real.sinh (ξ / 2) : ℝ) : ℂ) ((Real.cosh (ξ / 2) : ℝ) : ℂ)
    ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) (G (Real.cosh ξ)) (deriv G (Real.cosh ξ))
    (deriv (deriv G) (Real.cosh ξ)) (by exact_mod_cast hs) (by exact_mod_cast hc)
    (by exact_mod_cast hpq) hS0
  simp only [prof0, Qodd]
  push_cast at key ⊢
  exact key

/-- `tanh(t/2) · sinh t = cosh t - 1`. -/
lemma tanh_half_mul_sinh (t : ℝ) : Real.tanh (t / 2) * Real.sinh t = Real.cosh t - 1 := by
  have hs : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring]
    exact Real.sinh_two_mul _
  have hc : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring]
    exact Real.cosh_two_mul _
  have hpq : Real.cosh (t / 2) ^ 2 - Real.sinh (t / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hq : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, hs, hc]
  field_simp
  linear_combination (-1 : ℝ) * hpq

/-- **The Abel transform of `Qodd G`**: `𝒜(Qodd G) = g'' + tanh(t/2) g'`, `g = 𝒜G`. -/
theorem abelTransform_Qodd {G : ℝ → ℂ} (h : IsGen G) (t : ℝ) :
    abelTransform (Qodd G) t =
      deriv (deriv (abelTransform G)) t + ((Real.tanh (t / 2) : ℝ) : ℂ) * deriv (abelTransform G) t := by
  obtain ⟨hG, hc⟩ := h
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_cast)
  have hGc : Continuous G := hG.continuous
  have hdc : Continuous (deriv G) := hG1.continuous_deriv (by norm_num)
  have hdcs : HasCompactSupport (deriv G) := hc.deriv
  have hQc : ContDiff ℝ ∞ (radialQ G) := contDiff_radialQ hG
  have hQcs : HasCompactSupport (radialQ G) := hasCompactSupport_radialQ hc
  have hvc : Continuous fun v : ℝ => (v : ℂ) * deriv G v := Complex.continuous_ofReal.mul hdc
  have hvcs : HasCompactSupport fun v : ℝ => (v : ℂ) * deriv G v := hdcs.mul_left
  have hsmQ : HasCompactSupport ((-1 : ℂ) • radialQ G) := hQcs.smul_left
  have e : Qodd G = ((-1 : ℂ) • radialQ G + ((fun v : ℝ => (v : ℂ) * deriv G v) - deriv G)) +
      (3 / 4 : ℂ) • G := by
    funext v
    simp only [Qodd, radialQ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hB : HasCompactSupport ((fun v : ℝ => (v : ℂ) * deriv G v) - deriv G) := hvcs.sub hdcs
  have hA : HasCompactSupport ((-1 : ℂ) • radialQ G + ((fun v : ℝ => (v : ℂ) * deriv G v) - deriv G)) :=
    hsmQ.add hB
  have hQcont : Continuous ((-1 : ℂ) • radialQ G) := continuous_const.smul hQc.continuous
  have hAc : Continuous ((-1 : ℂ) • radialQ G + ((fun v : ℝ => (v : ℂ) * deriv G v) - deriv G)) :=
    hQcont.add (hvc.sub hdc)
  have hCcont : Continuous ((3 / 4 : ℂ) • G) := continuous_const.smul hGc
  have hCc : HasCompactSupport ((3 / 4 : ℂ) • G) := hc.smul_left
  rw [e, abelTransform_add hAc hA hCcont hCc,
    abelTransform_add hQcont hsmQ (hvc.sub hdc) hB,
    abelTransform_sub hvc hvcs hdc hdcs, abelTransform_smul, abelTransform_smul,
    abelTransform_radialQ hG hc t]
  have hv := abelTransform_vderiv hG1 hc t
  have hd : deriv (abelTransform G) t = (Real.sinh t : ℂ) * abelTransform (deriv G) t :=
    (hasDerivAt_abel G hG1 hc t).deriv
  have ht : ((Real.tanh (t / 2) : ℝ) : ℂ) * (Real.sinh t : ℂ) = (Real.cosh t : ℂ) - 1 := by
    exact_mod_cast tanh_half_mul_sinh t
  rw [hd]
  linear_combination hv - abelTransform (deriv G) t * ht

/-- The `2 cosh(t/2)`-twisted function `h = 2 cosh(t/2) g`: `h'' - h/4 = 2 cosh(t/2) g'' + 2 sinh(t/2) g'`. -/
lemma deriv_deriv_twoCosh {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (deriv (fun t : ℝ => ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * g t)) t -
        (1 / 4 : ℂ) * (((2 * Real.cosh (t / 2) : ℝ) : ℂ) * g t) =
      ((2 * Real.cosh (t / 2) : ℝ) : ℂ) *
        (deriv (deriv g) t + ((Real.tanh (t / 2) : ℝ) : ℂ) * deriv g t) := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hg1d : Differentiable ℝ (deriv g) := hg1.differentiable (by simp)
  have hc2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * Real.cosh (t / 2)) (Real.sinh (t / 2)) t := fun t => by
    have := ((Real.hasDerivAt_cosh (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul 2
    exact this.congr_deriv (by ring)
  have hs2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sinh (t / 2)) (Real.cosh (t / 2) / 2) t := fun t => by
    have := (Real.hasDerivAt_sinh (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact this.congr_deriv (by ring)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * g t)
      (((Real.sinh (t / 2) : ℝ) : ℂ) * g t + ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * deriv g t) t := fun t =>
    ((hc2 t).ofReal_comp.mul (hgd t).hasDerivAt)
  have e1 : deriv (fun t : ℝ => ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * g t) =
      fun t => ((Real.sinh (t / 2) : ℝ) : ℂ) * g t + ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * deriv g t :=
    funext fun t => (hd1 t).deriv
  rw [e1]
  have hd2 : HasDerivAt (fun t : ℝ => ((Real.sinh (t / 2) : ℝ) : ℂ) * g t +
        ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * deriv g t)
      (((Real.cosh (t / 2) / 2 : ℝ) : ℂ) * g t + ((Real.sinh (t / 2) : ℝ) : ℂ) * deriv g t +
        (((Real.sinh (t / 2) : ℝ) : ℂ) * deriv g t +
          ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * deriv (deriv g) t)) t :=
    ((hs2 t).ofReal_comp.mul (hgd t).hasDerivAt).add ((hc2 t).ofReal_comp.mul (hg1d t).hasDerivAt)
  rw [hd2.deriv]
  have hr : 2 * Real.cosh (t / 2) * Real.tanh (t / 2) = 2 * Real.sinh (t / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (t / 2)).ne']
  have hcos := congrArg (fun x : ℝ => (x : ℂ)) hr
  push_cast at hcos ⊢
  linear_combination (-(deriv g t)) * hcos

/-- **The odd spectral relation of the Casimir**:
`ĥ[Qodd G](ρ) = -(1/4 + ρ²) ĥ[G](ρ)`, where `ĥ[G] = oddHat (𝒜 G)`. -/
theorem oddHat_abel_Qodd {G : ℝ → ℂ} (h : IsGen G) (ρ : ℝ) :
    oddHat (abelTransform (Qodd G)) ρ = -(((1 / 4 + ρ ^ 2 : ℝ)) : ℂ) * oddHat (abelTransform G) ρ := by
  have hQ := isGen_Qodd h
  have hg : ContDiff ℝ ∞ (abelTransform G) := contDiff_abelTransform G h.1 h.2
  have hgc : HasCompactSupport (abelTransform G) := hasCompactSupport_abelTransform G h.2
  have hk : ContDiff ℝ ∞ (abelTransform (Qodd G)) := contDiff_abelTransform _ hQ.1 hQ.2
  have hkc : HasCompactSupport (abelTransform (Qodd G)) := hasCompactSupport_abelTransform _ hQ.2
  set hh : ℝ → ℂ := fun t : ℝ => ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * abelTransform G t with hhh
  have hhs : ContDiff ℝ ∞ hh :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2)))).mul hg
  have hhc : HasCompactSupport hh := hgc.mul_left
  have hh2 : ContDiff ℝ 2 hh := hhs.of_le (by norm_cast)
  have hh1 : ContDiff ℝ ∞ (deriv hh) := (contDiff_infty_iff_deriv.mp hhs).2
  have hh1c : Continuous (deriv hh) := hh1.continuous
  have hh2c : Continuous (deriv (deriv hh)) := ((contDiff_infty_iff_deriv.mp hh1).2).continuous
  have hh2s : HasCompactSupport (deriv (deriv hh)) := hhc.deriv.deriv
  -- both sides as integrals
  have L : oddHat (abelTransform (Qodd G)) ρ =
      ∫ t : ℝ, Complex.exp (ρ * t * I) * (deriv (deriv hh) t - (1 / 4 : ℂ) * hh t) := by
    have hI := integral_two_cosh_half hk.continuous hkc ρ
    unfold oddHat
    rw [← hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [abelTransform_Qodd h t, ← deriv_deriv_twoCosh hg t]
  have R : oddHat (abelTransform G) ρ = ∫ t : ℝ, Complex.exp (ρ * t * I) * hh t :=
    (integral_two_cosh_half hg.continuous hgc ρ).symm
  have i1 := integrable_exp_mul hh2c hh2s (ρ : ℂ)
  have i0 := integrable_exp_mul hhs.continuous hhc (ρ : ℂ)
  have d2 := ftC_deriv_deriv hh2 hhc (ρ : ℂ)
  rw [L, R]
  have i2 : Integrable fun t : ℝ => Complex.exp (ρ * t * I) * ((1 / 4 : ℂ) * hh t) :=
    (i0.const_mul (1 / 4 : ℂ)).congr (Filter.Eventually.of_forall fun t => by beta_reduce; ring)
  simp_rw [mul_sub]
  rw [integral_sub i1 i2]
  have e2 : ∫ t : ℝ, Complex.exp (ρ * t * I) * ((1 / 4 : ℂ) * hh t) =
      (1 / 4 : ℂ) * ∫ t : ℝ, Complex.exp (ρ * t * I) * hh t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  rw [e2]
  have d2' : ∫ t : ℝ, Complex.exp (ρ * t * I) * deriv (deriv hh) t =
      -((ρ : ℂ) ^ 2) * ∫ t : ℝ, Complex.exp (ρ * t * I) * hh t := d2
  rw [d2']
  push_cast
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
