import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelL2

/-!
# The odd same-sign block outputs are matrix coefficients of the odd principal series

For a smooth compactly supported `f` on `SL(2,ℝ)` and a `K`-type `(2a+1, 2b+1)` of the same sign (`a ≤ -1 ≤ 0 ≤ b`, or the
reverse), the block output `oddOut (f) (a, b) ∈ L²(0, ∞)` is, almost everywhere in `ρ`, the explicit factor
`tieFactorO c W ρ = √(ρ coth(πρ) W(ρ)) / (π (2π)² c(2ρ))` times the matrix coefficient `⟪e_a, π^{odd}_{∓2ρ}(f) e_b⟫`
(`piCoeffO (∓2ρ) f a b`) of the library's odd principal series in its `K`-type basis `weightL2 1 ν k`.  The factor has the
modulus `√(ρ coth(πρ)) / (π (2π)²)` and the phase `√W(ρ) / c(2ρ)` of the ladder construction of the block isometry.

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

/-- **The tie factor of an odd block**: `√(ρ coth(πρ) W(ρ)) / (π (2π)² c(2ρ))`, where `c` is the pairing constant and `W`
the weight of the block transform `transO c W`. -/
def tieFactorO (c : ℝ → ℂ) (W : ℝ → ℝ) (ρ : ℝ) : ℂ :=
  ((Real.sqrt (rhoCothR ρ * W ρ) : ℝ) : ℂ) / (((Real.pi : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ 2 * c (2 * ρ))

/-- **A block output is the tie factor times a matrix coefficient**: if the block operator `B` maps the source `S` of a
smooth compactly supported `g` to `transO c W m n g`, the `K × K` component is `S/π`, and the coefficient of the principal series is
`(2π)² e` times the pairing, then `B K` is the tie factor (divided by `e`) times the coefficient. -/
theorem ae_eq_tie_block (B : L2Ioi →L[ℂ] L2Ioi) (K S : L2Ioi) (hkk : K = ((Real.pi : ℂ))⁻¹ • S)
    (c : ℝ → ℂ) (W : ℝ → ℝ) (m n : ℤ) (g : ℝ → ℂ)
    (hT : (B S : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] transO c W m n g)
    (f : SL2R → ℂ) (a b : ℤ) (t : ℝ → ℝ) (e : ℂ) (he : e ≠ 0)
    (hpair : ∀ ρ : ℝ, 0 < ρ →
      piCoeffO (t ρ) f a b = ((2 * π : ℝ) : ℂ) ^ 2 * e * pairO 1 (2 * ρ) m n g)
    (hc : ∀ ρ : ℝ, 0 < ρ → c (2 * ρ) ≠ 0) :
    (B K : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO c W ρ * e⁻¹ * piCoeffO (t ρ) f a b := by
  rw [hkk, map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.pi : ℂ))⁻¹ (B S), hT, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hcc := hc ρ hρ0
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, hpair ρ hρ0, transO, tieFactorO]
  field_simp

/-- The pairing of the odd principal series changes by a sign and the parameter when the indices are swapped:
`⟪g, Φ^ν_{m,n}⟫ = (-1)^{n-m} ⟪g, Φ^{-ν}_{n,m}⟫`. -/
lemma pairO_swap_neg (ν : ℝ) (m n : ℤ) (g : ℝ → ℂ) :
    pairO 1 ν m n g = (-1 : ℂ) ^ (n - m) * pairO 1 (-ν) n m g := by
  have hpt : ∀ ξ : ℝ, (starRingEnd ℂ) (mcoefO 1 ν m n ξ) =
      (-1 : ℂ) ^ (n - m) * (starRingEnd ℂ) (mcoefO 1 (-ν) n m ξ) := by
    intro ξ
    have h1 := mcoefO_eq_conj 1 ν ξ m n
    have h2 : (starRingEnd ℂ) (mcoefO 1 (-ν) n m ξ) = mcoefO 1 ν n m ξ := by
      rw [conj_mcoefO, neg_neg]
    have h3 := congrArg (starRingEnd ℂ) h1
    rw [map_mul, conj_neg_one_zpow, Complex.conj_conj] at h3
    rw [h3, h2]
  unfold pairO
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [hpt ξ]
  ring

/-- **The odd same-sign block output of `K`-type `(a, b)`, `a ≤ -1`, `b ≥ 0`, is a matrix coefficient of the odd principal
series**: `oddOut f (a, b) (ρ) = tieFactorO (sameConstO b (-1-a)) (ρ² W_b W_{-1-a}) ρ · piCoeffO (-2ρ) f a b` for almost every
`ρ > 0`, for every smooth compactly supported `f`. -/
theorem oddOut_same_neg_pos {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (j k : ℕ) :
    (oddOut (hf.toLp f) (-1 - (k : ℤ), (j : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO (sameConstO j k) (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) ρ *
        piCoeffO (-(2 * ρ)) f (-1 - (k : ℤ)) (j : ℤ) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (-1 - (k : ℤ)) + 1, 2 * (j : ℤ) + 1] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ -1 - (k : ℤ) ∧ 0 ≤ (j : ℤ)) := by omega
  have h2 : ¬ (j : ℤ) ≤ -1 := by omega
  have h3 : -1 - (k : ℤ) ≤ -1 := by omega
  have e1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
  simp only [oddOut, h1, h2, h3, and_false, ↓reduceIte, e1, Int.toNat_natCast]
  have key := ae_eq_tie_block (sameBlockIso j k).toContinuousLinearMap _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (sameConstO j k)
    (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) (-1 - (k : ℤ)) (j : ℤ) g (sameBlockIso_srcFun j k hgs hgc) f
    (-1 - (k : ℤ)) (j : ℤ) (fun ρ => -(2 * ρ)) 1 one_ne_zero
    (fun ρ _ => by rw [piCoeffO_eq_pairO_neg _ hfc hc, neg_neg, mul_one])
    (fun ρ hρ => sameConstO_ne_zero j k hρ.ne')
  filter_upwards [key] with ρ hρ
  rw [show ((sameBlockIso j k (kkL2 (hf.toLp f) m) : L2Ioi) : ℝ → ℂ) ρ =
    (((sameBlockIso j k).toContinuousLinearMap (kkL2 (hf.toLp f) m) : L2Ioi) : ℝ → ℂ) ρ from rfl, hρ]
  simp

/-- **The odd same-sign block output of `K`-type `(a, b)`, `a ≥ 0`, `b ≤ -1`, is a matrix coefficient of the odd principal
series**: `oddOut f (a, b) (ρ) = (-1)^{a-b} tieFactorO (sameConstO a (-1-b)) (ρ² W_a W_{-1-b}) ρ · piCoeffO (2ρ) f a b` for almost
every `ρ > 0`; the parameter is `+2ρ` here since the indices of the pairing are swapped. -/
theorem oddOut_same_pos_neg {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (j k : ℕ) :
    (oddOut (hf.toLp f) ((j : ℤ), -1 - (k : ℤ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO (sameConstO j k) (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) ρ *
        (-1 : ℂ) ^ ((j : ℤ) - (-1 - (k : ℤ))) * piCoeffO (2 * ρ) f (j : ℤ) (-1 - (k : ℤ)) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set m : Fin 2 → ℤ := ![2 * (j : ℤ) + 1, 2 * (-1 - (k : ℤ)) + 1] with hm
  set g := kkCoeff f m with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_kkCoeff hF hfF m
  have hgc : HasCompactSupport g := hasCompactSupport_kkCoeff hc m
  have hkk := kkL2_eq_srcFun hF hfF hc hf m
  have h1 : ¬ (0 ≤ (j : ℤ) ∧ 0 ≤ -1 - (k : ℤ)) := by omega
  have h2 : ¬ (j : ℤ) ≤ -1 := by omega
  have e1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
  simp only [oddOut, h1, h2, false_and, ↓reduceIte, e1, Int.toNat_natCast]
  have hs : ((-1 : ℂ) ^ ((j : ℤ) - (-1 - (k : ℤ)))) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have key := ae_eq_tie_block (sameBlockIso j k).toContinuousLinearMap _
    ((memLp_srcFun_of_continuous hgs.continuous hgc).toLp (srcFun g)) hkk (sameConstO j k)
    (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) (-1 - (k : ℤ)) (j : ℤ) g (sameBlockIso_srcFun j k hgs hgc) f
    (j : ℤ) (-1 - (k : ℤ)) (fun ρ => 2 * ρ) ((-1 : ℂ) ^ ((j : ℤ) - (-1 - (k : ℤ))))⁻¹ (inv_ne_zero hs)
    (fun ρ _ => by
      rw [piCoeffO_eq_pairO_neg _ hfc hc, pairO_swap_neg (2 * ρ) (-1 - (k : ℤ)) (j : ℤ) g]
      rw [show kkCoeff f ![2 * (j : ℤ) + 1, 2 * (-1 - (k : ℤ)) + 1] = g from rfl]
      field_simp)
    (fun ρ hρ => sameConstO_ne_zero j k hρ.ne')
  filter_upwards [key] with ρ hρ
  rw [show ((sameBlockIso j k (kkL2 (hf.toLp f) m) : L2Ioi) : ℝ → ℂ) ρ =
    (((sameBlockIso j k).toContinuousLinearMap (kkL2 (hf.toLp f) m) : L2Ioi) : ℝ → ℂ) ρ from rfl, hρ, inv_inv]

end Lightlike.Lorentz.SL2ROddPlancherel
