import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.EvenTieSame

/-!
# The even opposite-sign block outputs are matrix coefficients of the even principal series

For a smooth compactly supported `f` on `SL(2,ℝ)` and a `K`-type `(2a, 2b)` with `a, b ≥ 1` or `a, b ≤ -1`, the block output
`evenOut f (a, b) ∈ L²(0, ∞)` (the continuous part of the opposite-sign block, followed by its isometry) is, almost everywhere
in `ρ`, the explicit factor `tieFactorE (oppConst s l) V ρ` times the matrix coefficient `piCoeff (-2ρ) f a b =
⟪e_a, π^{even}_{-2ρ}(f) e_b⟫` of the library's even principal series in its `K`-type basis.  With the same-sign cases of
`EvenTieSame.lean` this covers every even `K`-type.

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

/-- The coefficient of the principal series is an opposite-sign pairing at the negative indices: for `s, l : ℕ`,
`piCoeff ν f (-s) (-l) = (2π)² ⟪g, Φ^{-ν}_{s, l}⟫` for `g = kkCoeff f (-2s, -2l)`. -/
lemma piCoeff_eq_oppPairing_neg (ν : ℝ) {f : SL2R → ℂ} (hfc : Continuous f) (hc : HasCompactSupport f) (s l : ℕ) :
    piCoeff ν f (-(s : ℤ)) (-(l : ℤ)) =
      ((2 * π : ℝ) : ℂ) ^ 2 * oppPairing s l (kkCoeff f ![2 * -(s : ℤ), 2 * -(l : ℤ)]) (-ν) := by
  rw [piCoeff_eq_kkCoeff ν hfc hc]
  unfold oppPairing
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hΦ : (starRingEnd ℂ) (mcoefP (-ν) (s : ℤ) (l : ℤ) ξ) = mcoefP ν (-(s : ℤ)) (-(l : ℤ)) ξ := by
    rw [conj_mcoefP, neg_neg]
  rw [hΦ]
  ring

/-- **The even opposite-sign block output of `K`-type `(s, l)`, `s, l ≥ 1`, is a matrix coefficient of the even principal
series**: `evenOut f (s, l) (ρ) = tieFactorE (oppConst s l) (ρ tanh(πρ) W_l W_s) ρ · piCoeff (-2ρ) f s l` for almost every
`ρ > 0`. -/
theorem evenOut_opp_pos {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (s l : ℕ) (hs : 0 < s) (hl : 0 < l) :
    (evenOut (hf.toLp f) ((s : ℤ), (l : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorE (oppConst s l) (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl s ρ) ρ *
        piCoeff (-(2 * ρ)) f (s : ℤ) (l : ℤ) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (s : ℤ), 2 * (l : ℤ)] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ (s : ℤ) ∧ (l : ℤ) ≤ 0) := by omega
  have h2 : ¬ ((s : ℤ) ≤ 0 ∧ 0 ≤ (l : ℤ)) := by omega
  have h3 : 0 < (s : ℤ) ∧ 0 < (l : ℤ) := by omega
  simp only [evenOut, h1, h2, h3, and_self, ↓reduceIte, Int.toNat_natCast]
  have key := ae_eq_tie_block_even (blockCLM s l) _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConst s l)
    (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl s ρ) (fun ν => oppPairing s l g ν)
    (blockL2N_srcFun s l hgs hgc) f (s : ℤ) (l : ℤ)
    (fun ρ _ => by rw [piCoeff_eq_oppPairing _ hfc hc s l (fun ξ _ => rfl), neg_neg])
    (fun ρ hρ => oppConst_ne_zero s l ρ)
  exact key

/-- **The even opposite-sign block output of `K`-type `(-s, -l)`, `s, l ≥ 1`, is a matrix coefficient of the even principal
series**: `evenOut f (-s, -l) (ρ) = tieFactorE (oppConst s l) (ρ tanh(πρ) W_l W_s) ρ · piCoeff (-2ρ) f (-s) (-l)` for almost
every `ρ > 0`. -/
theorem evenOut_opp_neg {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (s l : ℕ) (hs : 0 < s) (hl : 0 < l) :
    (evenOut (hf.toLp f) (-(s : ℤ), -(l : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorE (oppConst s l) (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl s ρ) ρ *
        piCoeff (-(2 * ρ)) f (-(s : ℤ)) (-(l : ℤ)) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * -(s : ℤ), 2 * -(l : ℤ)] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ -(s : ℤ) ∧ -(l : ℤ) ≤ 0) := by omega
  have h2 : ¬ (-(s : ℤ) ≤ 0 ∧ 0 ≤ -(l : ℤ)) := by omega
  have h3 : ¬ (0 < -(s : ℤ) ∧ 0 < -(l : ℤ)) := by omega
  simp only [evenOut, h1, h2, h3, ↓reduceIte]
  have key := ae_eq_tie_block_even (blockCLM s l) _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConst s l)
    (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl s ρ) (fun ν => oppPairing s l g ν)
    (blockL2N_srcFun s l hgs hgc) f (-(s : ℤ)) (-(l : ℤ))
    (fun ρ _ => by rw [piCoeff_eq_oppPairing_neg _ hfc hc, neg_neg])
    (fun ρ hρ => oppConst_ne_zero s l ρ)
  have aux : ∀ n1 n2 : ℕ, n1 = s → n2 = l →
      ((blockL2N n1 n2 ((contPartN n1 n2).orthogonalProjectionOnto (kkL2 (hf.toLp f) m)) : L2Ioi) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => tieFactorE (oppConst s l) (fun ρ => ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl s ρ) ρ *
          piCoeff (-(2 * ρ)) f (-(s : ℤ)) (-(l : ℤ)) := by
    intro n1 n2 e1 e2
    subst e1 e2
    exact key
  exact aux _ _ (by omega) (by omega)

end Lightlike.Lorentz.SL2ROddPlancherel
