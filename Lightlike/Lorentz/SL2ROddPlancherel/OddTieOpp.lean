import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddTieSame

/-!
# The odd opposite-sign block outputs are matrix coefficients of the odd principal series

For a smooth compactly supported `f` on `SL(2,ℝ)` and a `K`-type `(2a+1, 2b+1)` with `a, b ≥ 0` or `a, b ≤ -1`, the block
output `oddOut f (a, b) ∈ L²(0, ∞)` (the continuous part of the opposite-sign block, followed by its isometry) is, almost
everywhere in `ρ`, the explicit factor `tieFactorO (oppConstO s l) (W_s W_l) ρ` times the matrix coefficient
`piCoeffO (-2ρ) f a b = ⟪e_a, π^{odd}_{-2ρ}(f) e_b⟫` of the library's odd principal series in its `K`-type basis.  With the
same-sign cases of `OddTieSame.lean` this covers every odd `K`-type.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) only the smooth compactly supported
functions are treated here, since `π_ν(F) = ∫ F(g) π_ν(g) dg` is not defined by an integral for a general `F ∈ L²`; (2) the
block output equals the matrix coefficient only up to the unimodular phase `√W(ρ)/c(2ρ)`, which has no effect on the norms;
(3) the discrete weight `formalDegree n = (n - 1)/(8π²)` is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The odd opposite-sign block output of `K`-type `(l, s)`, `l, s ≥ 0`, is a matrix coefficient of the odd principal
series**: `oddOut f (l, s) (ρ) = tieFactorO (oppConstO s l) (W_s W_l) ρ · piCoeffO (-2ρ) f l s` for almost every `ρ > 0`. -/
theorem oddOut_opp_nonneg {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (l s : ℕ) :
    (oddOut (hf.toLp f) ((l : ℤ), (s : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO (oppConstO s l) (fun ρ => Wn s ρ * Wn l ρ) ρ * piCoeffO (-(2 * ρ)) f (l : ℤ) (s : ℤ) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (l : ℤ) + 1, 2 * (s : ℤ) + 1] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : 0 ≤ (l : ℤ) ∧ 0 ≤ (s : ℤ) := by omega
  simp only [oddOut, h1, and_self, ↓reduceIte, Int.toNat_natCast]
  have key := ae_eq_tie_block (oppCLM s l) _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConstO s l)
    (fun ρ => Wn s ρ * Wn l ρ) (l : ℤ) (s : ℤ) g (oppBlock_srcFun s l hgs hgc) f
    (l : ℤ) (s : ℤ) (fun ρ => -(2 * ρ)) 1 one_ne_zero
    (fun ρ _ => by rw [piCoeffO_eq_pairO_neg _ hfc hc, neg_neg, mul_one])
    (fun ρ hρ => oppConstO_ne_zero s l)
  filter_upwards [key] with ρ hρ
  rw [hρ]
  simp

/-- **The odd opposite-sign block output of `K`-type `(-1-l, -1-s)`, `l, s ≥ 0`, is a matrix coefficient of the odd
principal series**: `oddOut f (-1-l, -1-s) (ρ) = tieFactorO (oppConstO s l) (W_s W_l) ρ · piCoeffO (-2ρ) f (-1-l) (-1-s)`
for almost every `ρ > 0`. -/
theorem oddOut_opp_neg {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (l s : ℕ) :
    (oddOut (hf.toLp f) (-1 - (l : ℤ), -1 - (s : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO (oppConstO s l) (fun ρ => Wn s ρ * Wn l ρ) ρ *
        piCoeffO (-(2 * ρ)) f (-1 - (l : ℤ)) (-1 - (s : ℤ)) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (-1 - (l : ℤ)) + 1, 2 * (-1 - (s : ℤ)) + 1] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ -1 - (l : ℤ) ∧ 0 ≤ -1 - (s : ℤ)) := by omega
  have h2 : -1 - (l : ℤ) ≤ -1 ∧ -1 - (s : ℤ) ≤ -1 := by omega
  have e1 : (-1 - (-1 - (l : ℤ))).toNat = l := by omega
  have e2 : (-1 - (-1 - (s : ℤ))).toNat = s := by omega
  simp only [oddOut, h1, h2, and_self, ↓reduceIte, e1, e2]
  have key := ae_eq_tie_block (oppCLM s l) _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (oppConstO s l)
    (fun ρ => Wn s ρ * Wn l ρ) (l : ℤ) (s : ℤ) g (oppBlock_srcFun s l hgs hgc) f
    (-1 - (l : ℤ)) (-1 - (s : ℤ)) (fun ρ => -(2 * ρ)) 1 one_ne_zero
    (fun ρ _ => by
      rw [piCoeffO_eq_pairO_neg _ hfc hc, neg_neg, mul_one,
        show kkCoeff f ![2 * (-1 - (l : ℤ)) + 1, 2 * (-1 - (s : ℤ)) + 1] = g from rfl,
        pairO_reflect (2 * ρ) (l : ℤ) (s : ℤ) g])
    (fun ρ hρ => oppConstO_ne_zero s l)
  filter_upwards [key] with ρ hρ
  rw [hρ]
  simp

end Lightlike.Lorentz.SL2ROddPlancherel
