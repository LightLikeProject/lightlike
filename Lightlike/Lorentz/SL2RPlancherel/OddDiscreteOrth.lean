import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteProfile
import Lightlike.Lorentz.SL2RPlancherel.DiscreteProfileChain

/-!
# The odd discrete profiles are orthogonal to the ladder chain images

For `s, l ∈ ℕ` and `1 ≤ ν ≤ min(l, s)`: a chain `H_{i+1} = ladUp (1/2 + i) (-(1/2) - s) H_i` of functions continuous on `[0, ∞)`,
`C¹` on `(0, ∞)` and vanishing for large `ξ` is orthogonal in `L²(sinh ξ dξ)` to the radial profile of `D_{2ν+1}⁻` of the
block `(l + 1/2, -(s + 1/2))` at the index `l` (`integral_chain_mul_psiFunO`), hence the vector `√(sinh ξ) H_l` of `L²(0, ∞)`
(times a constant) is orthogonal to `psiVecO s l ν` (`inner_psiVecO_of_ae`).
-/

open MeasureTheory Set Filter Topology Real Lightlike.Lorentz.SL2R Lightlike.Lorentz
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- **The chain `H_l` is orthogonal to the profile `ψ_ν` of `D_{2ν+1}⁻`**: `∫_0^∞ H_l conj(ψ_ν) sinh = 0`, for a chain
`H_{i+1} = ladUp (1/2 + i) (-(1/2) - s) H_i` of functions continuous on `[0, ∞)`, `C¹` on `(0, ∞)`, vanishing for large `ξ`. -/
theorem integral_chain_mul_psiFunO (s l : ℕ) (ν : OppIdx s l) {H : ℕ → ℝ → ℂ}
    (hH1 : ∀ i, ContDiffOn ℝ 1 (H i) (Ioi 0)) (hHc : ∀ i, ContinuousOn (H i) (Ici 0))
    (hHR : ∀ i, ∃ R : ℝ, 0 < R ∧ ∀ ξ, R ≤ ξ → H i ξ = 0)
    (hstep : ∀ (i : ℕ) (ξ : ℝ), 0 < ξ →
      H (i + 1) ξ = ladUp ((1 / 2 : ℝ) + (i : ℝ)) (-(1 / 2 : ℝ) - (s : ℝ)) (H i) ξ) :
    ∫ ξ in Ioi (0 : ℝ), H l ξ * (starRingEnd ℂ) (psiFunO s l ν ξ) * (Real.sinh ξ : ℂ) = 0 := by
  have hν1 : 1 ≤ nu ν := nu_pos ν
  have hνl : nu ν ≤ l := nu_le_l ν
  have hνs : nu ν ≤ s := nu_le_s ν
  have hkey := integral_chain_mul_profile_eq_zero (2 * nu ν + 1) (s - nu ν) (nu ν) (1 / 2 : ℝ) (-(1 / 2 : ℝ) - (s : ℝ))
    hν1 (by omega) (by push_cast; ring)
    (by
      have : ((2 * nu ν + 1 + 2 * (s - nu ν) : ℕ) : ℝ) = 2 * (s : ℝ) + 1 := by
        have h : 2 * nu ν + 1 + 2 * (s - nu ν) = 2 * s + 1 := by omega
        rw [h]; push_cast; ring
      rw [this]; ring)
    ((‖kClass (two_le_oddIdx ν) (s - nu ν)‖ ^ 2 : ℝ) : ℂ) hH1 hHc hHR hstep (l - nu ν)
  have hl : nu ν + (l - nu ν) = l := by omega
  rw [hl] at hkey
  exact hkey

/-- **The vector `c √(sinh ξ) H_l` of `L²(0, ∞)` is orthogonal to the profile `ψ_ν`.** -/
theorem inner_psiVecO_of_ae (s l : ℕ) (ν : OppIdx s l) {H : ℕ → ℝ → ℂ}
    (hH1 : ∀ i, ContDiffOn ℝ 1 (H i) (Ioi 0)) (hHc : ∀ i, ContinuousOn (H i) (Ici 0))
    (hHR : ∀ i, ∃ R : ℝ, 0 < R ∧ ∀ ξ, R ≤ ξ → H i ξ = 0)
    (hstep : ∀ (i : ℕ) (ξ : ℝ), 0 < ξ →
      H (i + 1) ξ = ladUp ((1 / 2 : ℝ) + (i : ℝ)) (-(1 / 2 : ℝ) - (s : ℝ)) (H i) ξ)
    (c : ℂ) (f : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ξ => c * (((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * H l ξ)) :
    inner ℂ (psiVecO s l ν) f = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : (psiVecO s l ν : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO s l ν :=
    MemLp.coeFn_toLp (memLp_psiSrcO s l ν)
  have hint := integral_chain_mul_psiFunO s l ν hH1 hHc hHR hstep
  calc ∫ a in Ioi (0 : ℝ), inner ℂ ((psiVecO s l ν : ℝ → ℂ) a) ((f : ℝ → ℂ) a)
      = ∫ ξ in Ioi (0 : ℝ), c * (H l ξ * (starRingEnd ℂ) (psiFunO s l ν ξ) * (Real.sinh ξ : ℂ)) := by
        refine integral_congr_ae ?_
        filter_upwards [h1, hf, ae_restrict_mem measurableSet_Ioi] with ξ e1 e2 hξ
        rw [e1, e2, psiSrcO, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
        have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
        have hss : ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) =
            ((Real.sinh ξ : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hs
        linear_combination (c * (starRingEnd ℂ) (psiFunO s l ν ξ) * H l ξ) * hss
    _ = 0 := by rw [integral_const_mul, hint, mul_zero]

end Lightlike.Lorentz.SL2RPlancherel
