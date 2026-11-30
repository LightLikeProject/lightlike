import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelL2Weights

/-!
# The principal-series part of the Plancherel formula as a `ρ`-wise Hilbert–Schmidt norm

For `F ∈ L²(SL(2,ℝ))` the block outputs `evenOut F p`, `oddOut F p` are vectors of `L²(0, ∞)`; the sum over the `K`-types of
their squared norms is the integral over `ρ > 0` of the sum over the `K`-types of the squared moduli of their values
(`tsum_norm_sq_evenOut_eq_integral`, `tsum_norm_sq_oddOut_eq_integral`).  For `F` in the smooth class this `ρ`-wise sum is
`ρ tanh(πρ) / (π² (2π)⁴) ∑_{a,b} |piCoeff (2ρ) f a b|²`, the Hilbert–Schmidt norm of `π^{even}_{2ρ}(f)` with the density
`ρ tanh(πρ)`, and `ρ coth(πρ) / (π² (2π)⁴) ∑ |piCoeffO (2ρ) f a b|²` for the odd part (`tsum_norm_sq_evenOut_ae`,
`tsum_norm_sq_oddOut_ae`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

lemma summable_norm_sq_evenOut (F : Lp ℂ 2 haarR) : Summable fun p : ℤ × ℤ => ‖evenOut F p‖ ^ 2 :=
  ((summable_norm_sq_kkL2 F).comp_injective evenIdx_injective).of_nonneg_of_le (fun p => by positivity)
    (fun p => by
      show ‖evenOut F p‖ ^ 2 ≤ ‖kkL2 F (evenIdx p)‖ ^ 2
      rw [show evenIdx p = ![2 * p.1, 2 * p.2] from rfl, norm_sq_kkL2_even_L2 F p.1 p.2]
      linarith [discEven_nonneg F p.1 p.2])

lemma summable_norm_sq_oddOut (F : Lp ℂ 2 haarR) : Summable fun p : ℤ × ℤ => ‖oddOut F p‖ ^ 2 :=
  ((summable_norm_sq_kkL2 F).comp_injective oddIdx_injective).of_nonneg_of_le (fun p => by positivity)
    (fun p => by
      show ‖oddOut F p‖ ^ 2 ≤ ‖kkL2 F (oddIdx p)‖ ^ 2
      rw [show oddIdx p = ![2 * p.1 + 1, 2 * p.2 + 1] from rfl, norm_sq_kkL2_odd_L2 F p.1 p.2]
      linarith [discOdd_nonneg F p.1 p.2])

/-- **A family of vectors of `L²(0, ∞)` with summable squared norms: the sum of the squared norms is the integral of the sum of
the squared moduli.** -/
theorem tsum_norm_sq_eq_integral (H : ℤ × ℤ → L2Ioi) (hs : Summable fun p => ‖H p‖ ^ 2) :
    ∑' p : ℤ × ℤ, ‖H p‖ ^ 2 = ∫ ρ in Ioi (0 : ℝ), ∑' p : ℤ × ℤ, ‖(H p : ℝ → ℂ) ρ‖ ^ 2 := by
  have hint : ∀ p : ℤ × ℤ, Integrable (fun ρ => ‖(H p : ℝ → ℂ) ρ‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    fun p => (Lp.memLp (H p)).integrable_norm_pow two_ne_zero
  have e : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), ‖(H p : ℝ → ℂ) ρ‖ ^ 2 = ‖H p‖ ^ 2 :=
    fun p => (norm_sq_Lp_two_eq' (H p)).symm
  have hnorm : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), ‖‖(H p : ℝ → ℂ) ρ‖ ^ 2‖ = ‖H p‖ ^ 2 := by
    intro p
    rw [← e p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    simp
  have h := integral_tsum_of_summable_integral_norm hint (hs.congr fun p => (hnorm p).symm)
  rw [← h]
  exact tsum_congr fun p => (e p).symm

/-- **The even block outputs, summed over the `K`-types, as one integral over `ρ`.** -/
theorem tsum_norm_sq_evenOut_eq_integral (F : Lp ℂ 2 haarR) :
    ∑' p : ℤ × ℤ, ‖evenOut F p‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), ∑' p : ℤ × ℤ, ‖(evenOut F p : ℝ → ℂ) ρ‖ ^ 2 :=
  tsum_norm_sq_eq_integral (fun p => evenOut F p) (summable_norm_sq_evenOut F)

/-- **The odd block outputs, summed over the `K`-types, as one integral over `ρ`.** -/
theorem tsum_norm_sq_oddOut_eq_integral (F : Lp ℂ 2 haarR) :
    ∑' p : ℤ × ℤ, ‖oddOut F p‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), ∑' p : ℤ × ℤ, ‖(oddOut F p : ℝ → ℂ) ρ‖ ^ 2 :=
  tsum_norm_sq_eq_integral (fun p => oddOut F p) (summable_norm_sq_oddOut F)

/-- **On the smooth class the `ρ`-wise sum of the even block outputs is the Hilbert–Schmidt norm of `π^{even}_{2ρ}(f)`**
with the density `ρ tanh(πρ)`. -/
theorem tsum_norm_sq_evenOut_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ∑' p : ℤ × ℤ, ‖(evenOut (hf.toLp f) p : ℝ → ℂ) ρ‖ ^ 2 =
      ρ * Real.tanh (π * ρ) / (π ^ 2 * (2 * π) ^ 4) * ∑' p : ℤ × ℤ, ‖piCoeff (2 * ρ) f p.1 p.2‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun p : ℤ × ℤ => norm_sq_evenOut_ae hF hfF hc hf p.1 p.2] with ρ hρ
  rw [← tsum_mul_left]
  exact tsum_congr fun p => hρ p

/-- **The same for the odd block outputs**, with the density `ρ coth(πρ)`. -/
theorem tsum_norm_sq_oddOut_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ∑' p : ℤ × ℤ, ‖(oddOut (hf.toLp f) p : ℝ → ℂ) ρ‖ ^ 2 =
      rhoCothR ρ / (π ^ 2 * (2 * π) ^ 4) * ∑' p : ℤ × ℤ, ‖piCoeffO (2 * ρ) f p.1 p.2‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun p : ℤ × ℤ => norm_sq_oddOut_ae hF hfF hc hf p.1 p.2] with ρ hρ
  rw [← tsum_mul_left]
  exact tsum_congr fun p => hρ p

end Lightlike.Lorentz.SL2ROddPlancherel
