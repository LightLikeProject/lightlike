import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddTieOpp

/-!
# The even same-sign block outputs are matrix coefficients of the even principal series

For a smooth compactly supported `f` on `SL(2,ℝ)` and a `K`-type `(2a, 2b)` with `a ≥ 0 ≥ b` or `a ≤ 0 ≤ b`, the block
output `evenOut f (a, b) ∈ L²(0, ∞)` is, almost everywhere in `ρ`, the explicit factor
`tieFactorE c V ρ = √(V ρ) / (π (2π)² c(2ρ))` times the matrix coefficient `⟪e_a, π^{even}_{-2ρ}(f) e_b⟫`
(`piCoeff (-2ρ) f a b`) of the library's even principal series in its `K`-type basis `kVecL2 ν k`.  The earlier statement
(`norm_sq_evenOut_ae`) gives the modulus of the output; here the value is identified, with the phase `√(V ρ) / c(2ρ)`
of the ladder construction of the block isometry.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) only the smooth compactly supported
functions are treated here, since `π_ν(F) = ∫ F(g) π_ν(g) dg` is not defined by an integral for a general `F ∈ L²`; (2) the
block output equals the matrix coefficient only up to the unimodular phase `√(V ρ)/c(2ρ)`, which has no effect on the norms;
(3) the discrete weight `formalDegree n = (n - 1)/(8π²)` is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The tie factor of an even block**: `√(V ρ) / (π (2π)² c(2ρ))`, where `V ρ = ρ tanh(πρ) W(ρ)` is the radicand and `c`
the pairing constant of the block transform. -/
def tieFactorE (c : ℝ → ℂ) (V : ℝ → ℝ) (ρ : ℝ) : ℂ :=
  ((Real.sqrt (V ρ) : ℝ) : ℂ) / (((Real.pi : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ 2 * c (2 * ρ))

/-- **An even block output is the tie factor times a matrix coefficient**: if the block operator `B` maps the source `S` of
a smooth compactly supported `g` to `√(V ρ) / c(2ρ) · P(2ρ)`, the `K × K` component is `S/π`, and the coefficient of the
principal series at `-2ρ` is `(2π)²` times the pairing at `2ρ`, then `B K` is the tie factor times the coefficient. -/
theorem ae_eq_tie_block_even (B : L2Ioi →L[ℂ] L2Ioi) (K S : L2Ioi) (hkk : K = ((Real.pi : ℂ))⁻¹ • S)
    (c : ℝ → ℂ) (V : ℝ → ℝ) (P : ℝ → ℂ)
    (hT : (B S : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((Real.sqrt (V ρ) : ℝ) : ℂ) / c (2 * ρ) * P (2 * ρ))
    (f : SL2R → ℂ) (a b : ℤ)
    (hpair : ∀ ρ : ℝ, 0 < ρ → piCoeff (-(2 * ρ)) f a b = ((2 * π : ℝ) : ℂ) ^ 2 * P (2 * ρ))
    (hc : ∀ ρ : ℝ, 0 < ρ → c (2 * ρ) ≠ 0) :
    (B K : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ => tieFactorE c V ρ * piCoeff (-(2 * ρ)) f a b := by
  rw [hkk, map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.pi : ℂ))⁻¹ (B S), hT, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hcc := hc ρ hρ0
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, hpair ρ hρ0, tieFactorE]
  field_simp

/-- The coefficient of the principal series is a same-sign pairing: for `r, l : ℕ`,
`piCoeff ν f r (-l) = (2π)² ⟪g, Φ^{-ν}_{-r, l}⟫` for `g = kkCoeff f (2r, -2l)`. -/
lemma piCoeff_eq_samePairing (ν : ℝ) {f : SL2R → ℂ} (hfc : Continuous f) (hc : HasCompactSupport f) (r l : ℕ) :
    piCoeff ν f (r : ℤ) (-(l : ℤ)) =
      ((2 * π : ℝ) : ℂ) ^ 2 * samePairing r l (kkCoeff f ![2 * (r : ℤ), 2 * -(l : ℤ)]) (-ν) := by
  rw [piCoeff_eq_kkCoeff ν hfc hc]
  unfold samePairing
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hΦ : (starRingEnd ℂ) (mcoefP (-ν) (-(r : ℤ)) (l : ℤ) ξ) = mcoefP ν (r : ℤ) (-(l : ℤ)) ξ := by
    rw [conj_mcoefP, neg_neg, neg_neg]
  rw [hΦ]
  ring

/-- The reflected form: `piCoeff ν f (-r) l = (2π)² ⟪g, Φ^{-ν}_{-r, l}⟫` for `g = kkCoeff f (-2r, 2l)`. -/
lemma piCoeff_eq_samePairing_refl (ν : ℝ) {f : SL2R → ℂ} (hfc : Continuous f) (hc : HasCompactSupport f)
    (r l : ℕ) :
    piCoeff ν f (-(r : ℤ)) (l : ℤ) =
      ((2 * π : ℝ) : ℂ) ^ 2 * samePairing r l (kkCoeff f ![2 * -(r : ℤ), 2 * (l : ℤ)]) (-ν) := by
  rw [piCoeff_eq_kkCoeff ν hfc hc]
  unfold samePairing
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hΦ : (starRingEnd ℂ) (mcoefP (-ν) (-(r : ℤ)) (l : ℤ) ξ) = mcoefP ν (-(r : ℤ)) (l : ℤ) ξ := by
    rw [conj_mcoefP, neg_neg, ← mcoefP_neg_neg ν ξ (-(r : ℤ)) (l : ℤ), neg_neg]
  rw [hΦ]
  ring

/-- **The even same-sign block output of `K`-type `(r, -l)` is a matrix coefficient of the even principal series**:
`evenOut f (r, -l) (ρ) = tieFactorE (oppConst r l) (ρ tanh(πρ) W_l W_r) ρ · piCoeff (-2ρ) f r (-l)` for almost every `ρ > 0`. -/
theorem evenOut_same_right {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (r l : ℕ) :
    (evenOut (hf.toLp f) ((r : ℤ), -(l : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorE (oppConst r l) (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ) ρ *
        piCoeff (-(2 * ρ)) f (r : ℤ) (-(l : ℤ)) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (r : ℤ), 2 * -(l : ℤ)] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : 0 ≤ (r : ℤ) ∧ -(l : ℤ) ≤ 0 := by omega
  simp only [evenOut, h1, and_self, ↓reduceIte, neg_neg, Int.toNat_natCast]
  have key := ae_eq_tie_block_even (Lightlike.Lorentz.SL2RPlancherel.blockL2 r l).toContinuousLinearMap _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConst r l)
    (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ) (fun ν => samePairing r l g ν)
    (Lightlike.Lorentz.SL2RPlancherel.blockL2_srcFun r l hgs hgc) f (r : ℤ) (-(l : ℤ))
    (fun ρ _ => by rw [piCoeff_eq_samePairing _ hfc hc, neg_neg])
    (fun ρ hρ => oppConst_ne_zero r l ρ)
  exact key

/-- **The even same-sign block output of `K`-type `(-r, l)` is a matrix coefficient of the even principal series**
(`r` and `l` not both zero): `evenOut f (-r, l) (ρ) = tieFactorE (oppConst r l) (ρ tanh(πρ) W_l W_r) ρ · piCoeff (-2ρ) f (-r) l`. -/
theorem evenOut_same_left {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (r l : ℕ) (hrl : ¬ (r = 0 ∧ l = 0)) :
    (evenOut (hf.toLp f) (-(r : ℤ), (l : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorE (oppConst r l) (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ) ρ *
        piCoeff (-(2 * ρ)) f (-(r : ℤ)) (l : ℤ) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * -(r : ℤ), 2 * (l : ℤ)] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ -(r : ℤ) ∧ (l : ℤ) ≤ 0) := by omega
  have h2 : -(r : ℤ) ≤ 0 ∧ 0 ≤ (l : ℤ) := by omega
  simp only [evenOut, h1, h2, and_self, ↓reduceIte, neg_neg, Int.toNat_natCast]
  have key := ae_eq_tie_block_even (Lightlike.Lorentz.SL2RPlancherel.blockL2 r l).toContinuousLinearMap _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConst r l)
    (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ) (fun ν => samePairing r l g ν)
    (Lightlike.Lorentz.SL2RPlancherel.blockL2_srcFun r l hgs hgc) f (-(r : ℤ)) (l : ℤ)
    (fun ρ _ => by rw [piCoeff_eq_samePairing_refl _ hfc hc, neg_neg])
    (fun ρ hρ => oppConst_ne_zero r l ρ)
  exact key

end Lightlike.Lorentz.SL2ROddPlancherel
