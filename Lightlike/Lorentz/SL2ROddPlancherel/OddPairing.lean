import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffRot
import Lightlike.Lorentz.SL2ROddPlancherel.OddProfile
import Lightlike.Lorentz.SL2RPlancherel.PrincipalPairing

/-!
# Pairing the ladder chains with the matrix coefficients

The ladders are adjoint on `(0, ∞)` for `sinh ξ dξ` when the function of the *second* slot vanishes beyond some `R`
(`integral_Ioi_ladUp_mul_conj_right`), complementing opalg's `integral_Ioi_ladUp_mul_conj` (first slot vanishing).
With `ladUp_{a,b} Φ_{m,n} = (s - n) Φ_{m,n+1}`, `ladDown_{a,b} Φ_{m,n} = -(s + n + ε) Φ_{m,n-1}` this lowers the pairing
of a block profile with `Φ_{m,n}` step by step to the base block.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The ladders are adjoint on `(0, ∞)`** when `G` vanishes beyond `R` and the boundary term `F conj(G) sinh`
tends to `0` at `0`. -/
theorem integral_Ioi_ladUp_mul_conj_right (l r : ℝ) {F G : ℝ → ℂ} {R : ℝ}
    (hF : ContDiffOn ℝ 1 F (Ioi 0)) (hG : ContDiffOn ℝ 1 G (Ioi 0))
    (hR : ∀ ξ, R < ξ → G ξ = 0)
    (h0 : Tendsto (fun a => F a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) (𝓝[>] 0) (𝓝 0))
    (h1 : IntegrableOn (fun ξ => ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ))
      (Ioi 0))
    (h2 : IntegrableOn
      (fun ξ => F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ)) (Ioi 0)) :
    ∫ ξ in Ioi 0, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in Ioi 0, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) := by
  set b := max R 0 + 1 with hbdef
  have hb : 0 < b := by positivity
  have hRb : R < b := by have := le_max_left R 0; linarith
  have hGb : G b = 0 := hR b hRb
  have hvanG : ∀ ξ, b < ξ → G ξ = 0 := fun ξ h => hR ξ (hRb.trans h)
  have hvanD : ∀ ξ, b < ξ → deriv G ξ = 0 := fun ξ h => by
    have : G =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds (hRb.trans h)] with y hy using hR y hy
    rw [this.deriv_eq, deriv_const]
  have hI1 : ∫ ξ in Ioi 0, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in Ioc 0 b, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun ξ hξ => ?_
    have hξb : b < ξ := by
      by_contra h; push Not at h; exact hξ.2 ⟨hξ.1, h⟩
    simp [hvanG ξ hξb]
  have hI2 : ∫ ξ in Ioi 0, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in Ioc 0 b, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun ξ hξ => ?_
    have hξb : b < ξ := by
      by_contra h; push Not at h; exact hξ.2 ⟨hξ.1, h⟩
    simp [ladDown, hvanG ξ hξb, hvanD ξ hξb]
  have hl1 := tendsto_intervalIntegral_zero_right hb (h1.mono_set Ioc_subset_Ioi_self)
  have hl2 := tendsto_intervalIntegral_zero_right hb (h2.mono_set Ioc_subset_Ioi_self)
  have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (0 - F a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) +
        ∫ ξ in a..b, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in a..b, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    rw [ladder_adjoint_boundary l r ha.1 ha.2.le hF hG]
    simp [hGb]
  have hl3 := ((tendsto_const_nhds (x := (0 : ℂ))).sub h0).add hl2
  have := tendsto_nhds_unique hl1 (hl3.congr' heq)
  rw [hI1, hI2, this]
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
