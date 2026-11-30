import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCasimir
import Lightlike.Lorentz.SL2RPlancherel.CoshChange

/-!
# The norm claim of the odd base block

`oppClaim_zero_zero`: the block `(1/2, -1/2)` (the base block `prof0 G`) satisfies the norm claim
`OppClaim 0 0`, which is `odd_plancherel_G` after the substitution `v = cosh ξ`
(`∫_{ξ>0} ‖prof0 G ξ‖² sinh ξ dξ = ∫_{v>1} 2 (1 + v) ‖G(v)‖² dv`).
-/

open MeasureTheory Set Complex
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

lemma norm_sq_prof0 (G : ℝ → ℂ) (ξ : ℝ) :
    ‖prof0 G ξ‖ ^ 2 = 2 * (1 + Real.cosh ξ) * ‖G (Real.cosh ξ)‖ ^ 2 := by
  unfold prof0
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2 := by
    conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
    exact Real.cosh_two_mul _
  have hpq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have : (2 * Real.cosh (ξ / 2)) ^ 2 = 2 * (1 + Real.cosh ξ) := by
    rw [hc]; linear_combination (2 : ℝ) * hpq
  rw [this]

/-- `∫_{ξ>0} ‖prof0 G ξ‖² sinh ξ dξ = ∫_{v>1} 2 (1 + v) ‖G v‖² dv`. -/
lemma integral_norm_sq_prof0 (G : ℝ → ℂ) :
    ∫ ξ in Ioi (0 : ℝ), ‖prof0 G ξ‖ ^ 2 * Real.sinh ξ =
      ∫ v in Ioi (1 : ℝ), 2 * (1 + v) * ‖G v‖ ^ 2 := by
  have h := integral_Ioi_one_cosh (fun a : ℝ => ((2 * (1 + a) * ‖G a‖ ^ 2 : ℝ) : ℂ))
  rw [integral_complex_ofReal] at h
  have h2 : ∫ t in Ioi (0 : ℝ), (Real.sinh t : ℂ) * ((2 * (1 + Real.cosh t) * ‖G (Real.cosh t)‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ξ in Ioi (0 : ℝ), ‖prof0 G ξ‖ ^ 2 * Real.sinh ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [norm_sq_prof0, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [h2] at h
  exact (Complex.ofReal_injective h).symm

/-- The weight `ρ coth(πρ) ‖ĥ(ρ)‖²` of the odd base block is integrable on `ℝ`. -/
lemma integrable_oddHat_weight {G : ℝ → ℂ} (h : IsGen G) :
    Integrable fun ρ : ℝ => rhoCothR ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2 := by
  obtain ⟨hG, hc⟩ := h
  have hg1 : ContDiff ℝ ∞ (abelTransform G) := contDiff_abelTransform G hG hc
  have hg2 : ContDiff ℝ 2 (abelTransform G) := hg1.of_le (by norm_cast)
  have hgc := hasCompactSupport_abelTransform G hc
  obtain ⟨C, hC, hb⟩ := norm_ftC_le hg2 hgc 1
  have hb1 : ∀ ρ : ℝ, ‖ftC (abelTransform G) ((ρ : ℂ) - I / 2)‖ ≤ C / (1 + ρ ^ 2) := fun ρ => by
    have := hb ρ (-1 / 2) (by norm_num [abs_div])
    rwa [show (ρ : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I = (ρ : ℂ) - I / 2 by push_cast; ring] at this
  have hb2 : ∀ ρ : ℝ, ‖ftC (abelTransform G) ((ρ : ℂ) + I / 2)‖ ≤ C / (1 + ρ ^ 2) := fun ρ => by
    have := hb ρ (1 / 2) (by norm_num [abs_div])
    rwa [show (ρ : ℂ) + ((1 / 2 : ℝ) : ℂ) * I = (ρ : ℂ) + I / 2 by push_cast; ring] at this
  have hhat : ∀ ρ : ℝ, ‖oddHat (abelTransform G) ρ‖ ≤ (2 * C) / (1 + ρ ^ 2) := fun ρ => by
    unfold oddHat
    calc _ ≤ ‖ftC (abelTransform G) ((ρ : ℂ) - I / 2)‖ + ‖ftC (abelTransform G) ((ρ : ℂ) + I / 2)‖ :=
          norm_add_le _ _
      _ ≤ C / (1 + ρ ^ 2) + C / (1 + ρ ^ 2) := add_le_add (hb1 ρ) (hb2 ρ)
      _ = (2 * C) / (1 + ρ ^ 2) := by ring
  have hhcont : Continuous fun ρ : ℝ => oddHat (abelTransform G) ρ := by
    have hf := (differentiable_ftC hg1.continuous hgc).continuous
    exact (hf.comp (Complex.continuous_ofReal.sub continuous_const)).add
      (hf.comp (Complex.continuous_ofReal.add continuous_const))
  have hI : Integrable fun ρ : ℝ => rhoCoth (ρ : ℂ) * ((‖oddHat (abelTransform G) ρ‖ ^ 2 : ℝ) : ℂ) := by
    refine integrable_rhoCoth_mul (C := (2 * C) ^ 2)
      (Complex.continuous_ofReal.comp ((hhcont.norm).pow 2)) fun ρ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖oddHat (abelTransform G) ρ‖ ^ 2 ≤ ((2 * C) / (1 + ρ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hhat ρ) 2
      _ = (2 * C) ^ 2 / (1 + ρ ^ 2) ^ 2 := div_pow _ _ _
  refine (hI.re).congr ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with ρ hρ
  rw [rhoCoth_real (by simpa using hρ), ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, rhoCothR]

/-- **The norm claim of the base block**: `OppClaim 0 0`. -/
theorem oppClaim_zero_zero : OppClaim 0 0 := by
  intro G hGen
  refine ⟨?_, ?_⟩
  · simpa [Wn_zero] using (integrable_oddHat_weight hGen).integrableOn
  · have h := odd_plancherel_G hGen.1 hGen.2
    have e : ∫ ξ in Ioi (0 : ℝ), ‖oppProf G 0 0 ξ‖ ^ 2 * Real.sinh ξ =
        ∫ v in Ioi (1 : ℝ), 2 * (1 + v) * ‖G v‖ ^ 2 := integral_norm_sq_prof0 G
    rw [e]
    have e2 : ∫ v in Ioi (1 : ℝ), 2 * (1 + v) * ‖G v‖ ^ 2 =
        2 * ∫ v in Ioi (1 : ℝ), (1 + v) * ‖G v‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      ring
    rw [e2]
    simp only [Wn_zero, rhoCothR, mul_one]
    linear_combination h

end Lightlike.Lorentz.SL2ROddPlancherel
