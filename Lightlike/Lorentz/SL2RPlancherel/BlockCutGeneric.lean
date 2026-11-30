import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.PrincipalBlockFull

/-!
# Block identities without a vanishing condition near `K`, for any kernel

A generic form of the cut-off argument of `PrincipalBlockFull.lean`, for any block: if a continuous
linear map `B` on `L²(0, ∞)` sends the source `π √(sinh ξ) χ` of every test function `χ` of
`(0, ∞)` almost everywhere to `ρ ↦ c(ρ) ∫_{(0,∞)} χ Ψ_ρ sinh` with continuous kernels `Ψ_ρ`, then the
same holds for every smooth compactly supported `g` on `ℝ` (`ae_eq_pairing_of_tests`), the
components of a smooth compactly supported function on `SL(2,ℝ)` included. The pairings of the
cut-offs converge for any continuous kernel (`tendsto_integral_cutNearZero`).
Layer 2c-v of the Plancherel formula on `SL(2,ℝ)`, milestone HA3.
-/

open MeasureTheory Set Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- The pairings `∫_{(0,∞)} (g η_n) Ψ sinh` of the cut-offs converge, for any continuous `Ψ`. -/
theorem tendsto_integral_cutNearZero {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    {Ψ : ℝ → ℂ} (hΨ : Continuous Ψ) :
    Tendsto (fun n => ∫ x in Ioi (0 : ℝ), cutNearZero g n x * Ψ x * (Real.sinh x : ℂ)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), g x * Ψ x * (Real.sinh x : ℂ))) := by
  have hint : IntegrableOn (fun x => g x * Ψ x * (Real.sinh x : ℂ)) (Ioi 0) :=
    (((hg.mul hΨ).mul (Complex.continuous_ofReal.comp Real.continuous_sinh)).integrable_of_hasCompactSupport
      (hc.mul_right.mul_right)).integrableOn
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x * Ψ x * (Real.sinh x : ℂ)‖)
    (Eventually.of_forall fun n => (((hg.mul (Complex.continuous_ofReal.comp
      ((cutoffBump n).contDiff (n := 0)).continuous)).mul hΨ).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hint.norm ?_
  · have h0 : 0 ≤ (cutoffBump n : ℝ → ℝ) x := (cutoffBump n).nonneg
    have h1 : (cutoffBump n : ℝ → ℝ) x ≤ 1 := (cutoffBump n).le_one
    simp only [cutNearZero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    have := norm_nonneg (g x)
    have := norm_nonneg (Ψ x)
    have := abs_nonneg (Real.sinh x)
    calc ‖g x‖ * (cutoffBump n : ℝ → ℝ) x * ‖Ψ x‖ * |Real.sinh x|
        ≤ ‖g x‖ * 1 * ‖Ψ x‖ * |Real.sinh x| := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoffBump_eq_one hx] with n hn
    simp [cutNearZero, hn]

/-- **The generic extension to every smooth compactly supported `g`.** -/
theorem ae_eq_pairing_of_tests (B : L2Ioi →L[ℂ] L2Ioi) (c : ℝ → ℂ) (Ψ : ℝ → ℝ → ℂ)
    (hΨ : ∀ ρ, Continuous (Ψ ρ))
    (hB : ∀ K : testPos, (B (srcL K) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => c ρ * ∫ x in Ioi (0 : ℝ), (K.1 : ℝ → ℂ) x * Ψ ρ x * (Real.sinh x : ℂ))
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (B ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g)) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => c ρ * ∫ x in Ioi (0 : ℝ), g x * Ψ ρ x * (Real.sinh x : ℂ) :=
  ae_eq_of_cut B hg hc
    (fun n ρ => c ρ * ∫ x in Ioi (0 : ℝ), cutNearZero g n x * Ψ ρ x * (Real.sinh x : ℂ)) _
    (fun n => hB (cutNearZeroT hg n))
    (fun ρ _ => (tendsto_integral_cutNearZero hg.continuous hc (hΨ ρ)).const_mul (c ρ))

end Lightlike.Lorentz.SL2RPlancherel
