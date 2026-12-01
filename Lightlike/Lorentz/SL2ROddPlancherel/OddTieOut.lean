import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.EvenTieOut

/-!
# The odd block outputs with the phase removed

The block output `oddOut F p` of the odd `K`-type `p = (a, b)` differs from the matrix coefficient of the odd principal
series by the unimodular phase `√W(ρ) / c(2ρ)` of the ladder construction of the block isometry, and by the sign
`(-1)^(a-b)` and the parameter `+2ρ` in place of `-2ρ` when `a ≥ 0 > b` (`OddTieSame.lean`, `OddTieOpp.lean`).
`tieOutOdd F p = conj(phase) · oddOut F p` has the same norm as `oddOut F p`, depends continuously on `F`, and on a smooth
compactly supported `f` is, for almost every `ρ`, the positive density `tieDensityO ρ = √(ρ coth(πρ)) / (π (2π)²)` times the
matrix coefficient `piCoeffO (±2ρ) f a b` of the library's odd principal series in its `K`-type basis:
`|tieOutOdd|² = ρ coth(πρ) / (π² (2π)⁴) |piCoeffO (±2ρ) f a b|²`.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) only the smooth compactly supported
functions are treated here, since `π_ν(F) = ∫ F(g) π_ν(g) dg` is not defined by an integral for a general `F ∈ L²`; (2) the
block output equals the matrix coefficient only up to the unimodular phase, removed here by `tieOutOdd`, which has no effect on
the norms; (3) the discrete weight `formalDegree n = (n - 1)/(8π²)` is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The positive density of the odd principal series: `√(ρ coth(πρ)) / (π (2π)²)`. -/
def tieDensityO (ρ : ℝ) : ℝ := Real.sqrt (rhoCothR ρ) / (Real.pi * (2 * Real.pi) ^ 2)

/-- The pairing constant of the block of the odd `K`-type `p`, as in the definition of `oddOut`. -/
def oddConst (p : ℤ × ℤ) : ℝ → ℂ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then oppConstO p.2.toNat p.1.toNat
  else if p.1 ≤ -1 ∧ p.2 ≤ -1 then oppConstO (-1 - p.2).toNat (-1 - p.1).toNat
  else if p.1 ≤ -1 then sameConstO p.2.toNat (-1 - p.1).toNat
  else sameConstO p.1.toNat (-1 - p.2).toNat

/-- The weight `W` of the block of the odd `K`-type `p`: `|c(2ρ)|² = W(ρ)`. -/
def oddBlockW (p : ℤ × ℤ) : ℝ → ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then fun ρ => Wn p.2.toNat ρ * Wn p.1.toNat ρ
  else if p.1 ≤ -1 ∧ p.2 ≤ -1 then fun ρ => Wn (-1 - p.2).toNat ρ * Wn (-1 - p.1).toNat ρ
  else if p.1 ≤ -1 then fun ρ => ρ ^ 2 * Wn p.2.toNat ρ * Wn (-1 - p.1).toNat ρ
  else fun ρ => ρ ^ 2 * Wn p.1.toNat ρ * Wn (-1 - p.2).toNat ρ

/-- The sign of the odd `K`-type `p`: `(-1)^{a-b}` when `a ≥ 0 > b` (the indices of the pairing are swapped there), else `1`. -/
def oddSign (p : ℤ × ℤ) : ℂ := if 0 ≤ p.1 ∧ p.2 ≤ -1 then (-1 : ℂ) ^ (p.1 - p.2) else 1

/-- The parameter of the matrix coefficient of the odd `K`-type `p`: `+2ρ` when `a ≥ 0 > b`, else `-2ρ`. -/
def oddParam (p : ℤ × ℤ) (ρ : ℝ) : ℝ := if 0 ≤ p.1 ∧ p.2 ≤ -1 then 2 * ρ else -(2 * ρ)

lemma norm_sq_oddConst (p : ℤ × ℤ) (ρ : ℝ) : ‖oddConst p (2 * ρ)‖ ^ 2 = oddBlockW p ρ := by
  unfold oddConst oddBlockW
  split_ifs
  · exact norm_sq_oppConstO _ _ ρ
  · exact norm_sq_oppConstO _ _ ρ
  · exact norm_sq_sameConstO _ _ ρ
  · exact norm_sq_sameConstO _ _ ρ

lemma oddBlockW_pos (p : ℤ × ℤ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < oddBlockW p ρ := by
  unfold oddBlockW
  split_ifs
  · exact mul_pos (Wn_pos _ _) (Wn_pos _ _)
  · exact mul_pos (Wn_pos _ _) (Wn_pos _ _)
  · exact mul_pos (mul_pos (pow_pos hρ 2) (Wn_pos _ _)) (Wn_pos _ _)
  · exact mul_pos (mul_pos (pow_pos hρ 2) (Wn_pos _ _)) (Wn_pos _ _)

lemma oddConst_ne_zero (p : ℤ × ℤ) {ρ : ℝ} (hρ : 0 < ρ) : oddConst p (2 * ρ) ≠ 0 := by
  intro h
  have := norm_sq_oddConst p ρ
  rw [h, norm_zero, zero_pow two_ne_zero] at this
  exact (oddBlockW_pos p hρ).ne this

lemma norm_oddConst (p : ℤ × ℤ) (ρ : ℝ) : ‖oddConst p (2 * ρ)‖ = Real.sqrt (oddBlockW p ρ) := by
  rw [← norm_sq_oddConst p ρ, Real.sqrt_sq (norm_nonneg _)]

lemma norm_oddSign (p : ℤ × ℤ) : ‖oddSign p‖ = 1 := by
  unfold oddSign
  split_ifs
  · rw [norm_zpow]; simp
  · exact norm_one

/-- The unimodular phase of the odd `K`-type `p`: `√W(ρ) / c(2ρ) · sign`. -/
def oddUnit (p : ℤ × ℤ) (ρ : ℝ) : ℂ := ((Real.sqrt (oddBlockW p ρ) : ℝ) : ℂ) / oddConst p (2 * ρ) * oddSign p

lemma norm_oddUnit (p : ℤ × ℤ) {ρ : ℝ} (hρ : 0 < ρ) : ‖oddUnit p ρ‖ = 1 := by
  have hpos : 0 < Real.sqrt (oddBlockW p ρ) := Real.sqrt_pos.2 (oddBlockW_pos p hρ)
  rw [oddUnit, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_oddConst p ρ,
    norm_oddSign, div_self hpos.ne', one_mul]

lemma measurable_oddConst (p : ℤ × ℤ) : Measurable fun ρ : ℝ => oddConst p (2 * ρ) := by
  unfold oddConst
  split_ifs
  · unfold oppConstO weightExp; exact Continuous.measurable (by fun_prop)
  · unfold oppConstO weightExp; exact Continuous.measurable (by fun_prop)
  · unfold sameConstO weightExp; exact Continuous.measurable (by fun_prop)
  · unfold sameConstO weightExp; exact Continuous.measurable (by fun_prop)

lemma measurable_oddBlockW (p : ℤ × ℤ) : Measurable (oddBlockW p) := by
  unfold oddBlockW
  split_ifs
  · unfold Wn; exact Continuous.measurable (by fun_prop)
  · unfold Wn; exact Continuous.measurable (by fun_prop)
  · unfold Wn; exact Continuous.measurable (by fun_prop)
  · unfold Wn; exact Continuous.measurable (by fun_prop)

lemma measurable_oddUnit (p : ℤ × ℤ) : Measurable (oddUnit p) :=
  (((Complex.measurable_ofReal.comp (measurable_oddBlockW p).sqrt)).div (measurable_oddConst p)).mul measurable_const

/-- **The tie factor of an odd block is the positive density times the phase**, for `ρ > 0`. -/
lemma tieFactorO_eq (c : ℝ → ℂ) (W : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hc : c (2 * ρ) ≠ 0) :
    tieFactorO c W ρ = ((tieDensityO ρ : ℝ) : ℂ) * (((Real.sqrt (W ρ) : ℝ) : ℂ) / c (2 * ρ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  unfold tieFactorO tieDensityO
  rw [Real.sqrt_mul (rhoCothR_nonneg hρ)]
  push_cast
  field_simp

/-- The conjugate phase of the odd `K`-type `p`. -/
def oddPhase (p : ℤ × ℤ) (ρ : ℝ) : ℂ := (starRingEnd ℂ) (oddUnit p ρ)

lemma measurable_oddPhase (p : ℤ × ℤ) : Measurable (oddPhase p) :=
  Complex.continuous_conj.measurable.comp (measurable_oddUnit p)

lemma norm_oddPhase (p : ℤ × ℤ) {ρ : ℝ} (hρ : 0 < ρ) : ‖oddPhase p ρ‖ = 1 := by
  rw [oddPhase, Complex.norm_conj, norm_oddUnit p hρ]

/-- **The odd block output with the phase removed**: `conj(phase) · oddOut F p`, an isometric image of `oddOut F p`. -/
def tieOutOdd (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : L2Ioi :=
  mulU (oddPhase p) (measurable_oddPhase p) (fun _ hρ => norm_oddPhase p hρ) (oddOut F p)

/-- The phase removal does not change the norm. -/
theorem norm_tieOutOdd (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : ‖tieOutOdd F p‖ = ‖oddOut F p‖ :=
  LinearIsometry.norm_map _ _

/-- The phase removal is continuous in `F`. -/
theorem continuous_tieOutOdd (p : ℤ × ℤ) : Continuous fun F : Lp ℂ 2 haarR => tieOutOdd F p :=
  (LinearIsometry.continuous _).comp (continuous_oddOut p)

/-- **Every odd block output is its tie factor times a sign and the matrix coefficient**, for a smooth compactly supported
`f`, almost everywhere in `ρ`. -/
theorem oddOut_ae_tie {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (p : ℤ × ℤ) :
    (oddOut (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorO (oddConst p) (oddBlockW p) ρ * oddSign p * piCoeffO (oddParam p ρ) f p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  by_cases h1 : 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, a = l := ⟨a.toNat, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = s := ⟨b.toNat, by omega⟩
    have e1 : oddConst ((l : ℤ), (s : ℤ)) = oppConstO s l := by
      simp only [oddConst, h1, and_self, ↓reduceIte, Int.toNat_natCast]
    have e2 : oddBlockW ((l : ℤ), (s : ℤ)) = fun ρ => Wn s ρ * Wn l ρ := by
      simp only [oddBlockW, h1, and_self, ↓reduceIte, Int.toNat_natCast]
    have h4 : ¬ (0 ≤ (l : ℤ) ∧ (s : ℤ) ≤ -1) := by omega
    have e3 : oddSign ((l : ℤ), (s : ℤ)) = 1 := by simp only [oddSign, h4, ↓reduceIte]
    have e4 : ∀ ρ, oddParam ((l : ℤ), (s : ℤ)) ρ = -(2 * ρ) := fun ρ => by simp only [oddParam, h4, ↓reduceIte]
    rw [e1, e2, e3]
    simp only [e4, mul_one]
    exact oddOut_opp_nonneg hF hfF hc hf l s
  by_cases h2 : a ≤ -1 ∧ b ≤ -1
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, a = -1 - (l : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = -1 - (s : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have n1 : (-1 - (-1 - (l : ℤ))).toNat = l := by omega
    have n2 : (-1 - (-1 - (s : ℤ))).toNat = s := by omega
    have e1 : oddConst (-1 - (l : ℤ), -1 - (s : ℤ)) = oppConstO s l := by
      simp only [oddConst, h1, h2, ↓reduceIte, n1, n2, and_self]
    have e2 : oddBlockW (-1 - (l : ℤ), -1 - (s : ℤ)) = fun ρ => Wn s ρ * Wn l ρ := by
      simp only [oddBlockW, h1, h2, ↓reduceIte, n1, n2, and_self]
    have h4 : ¬ (0 ≤ -1 - (l : ℤ) ∧ -1 - (s : ℤ) ≤ -1) := by omega
    have e3 : oddSign (-1 - (l : ℤ), -1 - (s : ℤ)) = 1 := by simp only [oddSign, h4, ↓reduceIte]
    have e4 : ∀ ρ, oddParam (-1 - (l : ℤ), -1 - (s : ℤ)) ρ = -(2 * ρ) := fun ρ => by
      simp only [oddParam, h4, ↓reduceIte]
    rw [e1, e2, e3]
    simp only [e4, mul_one]
    exact oddOut_opp_neg hF hfF hc hf l s
  by_cases h3 : a ≤ -1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -1 - (k : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, b = j := ⟨b.toNat, by omega⟩
    have n1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
    have hj : ¬ (j : ℤ) ≤ -1 := by omega
    have e1 : oddConst (-1 - (k : ℤ), (j : ℤ)) = sameConstO j k := by
      simp only [oddConst, h1, h3, hj, and_false, ↓reduceIte, n1, Int.toNat_natCast]
    have e2 : oddBlockW (-1 - (k : ℤ), (j : ℤ)) = fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ := by
      simp only [oddBlockW, h1, h3, hj, and_false, ↓reduceIte, n1, Int.toNat_natCast]
    have h4 : ¬ (0 ≤ -1 - (k : ℤ) ∧ (j : ℤ) ≤ -1) := by omega
    have e3 : oddSign (-1 - (k : ℤ), (j : ℤ)) = 1 := by simp only [oddSign, h4, ↓reduceIte]
    have e4 : ∀ ρ, oddParam (-1 - (k : ℤ), (j : ℤ)) ρ = -(2 * ρ) := fun ρ => by
      simp only [oddParam, h4, ↓reduceIte]
    rw [e1, e2, e3]
    simp only [e4, mul_one]
    exact oddOut_same_neg_pos hF hfF hc hf j k
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = j := ⟨a.toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = -1 - (k : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have n1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
    have e1 : oddConst ((j : ℤ), -1 - (k : ℤ)) = sameConstO j k := by
      simp only [oddConst, h1, h3, false_and, ↓reduceIte, n1, Int.toNat_natCast]
    have e2 : oddBlockW ((j : ℤ), -1 - (k : ℤ)) = fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ := by
      simp only [oddBlockW, h1, h3, false_and, ↓reduceIte, n1, Int.toNat_natCast]
    have h4 : 0 ≤ (j : ℤ) ∧ -1 - (k : ℤ) ≤ -1 := by omega
    have e3 : oddSign ((j : ℤ), -1 - (k : ℤ)) = (-1 : ℂ) ^ ((j : ℤ) - (-1 - (k : ℤ))) := by
      simp only [oddSign, h4, and_self, ↓reduceIte]
    have e4 : ∀ ρ, oddParam ((j : ℤ), -1 - (k : ℤ)) ρ = 2 * ρ := fun ρ => by
      simp only [oddParam, h4, and_self, ↓reduceIte]
    rw [e1, e2, e3]
    simp only [e4]
    exact oddOut_same_pos_neg hF hfF hc hf j k

/-- **The odd block outputs with the phase removed are the matrix coefficients of the odd principal series**: for a smooth
compactly supported `f` and every odd `K`-type `p = (a, b)`, `tieOutOdd f p (ρ) = tieDensityO ρ · piCoeffO (±2ρ) f a b`
for almost every `ρ > 0` (`-2ρ`, except `+2ρ` for `a ≥ 0 > b`), with `tieDensityO ρ = √(ρ coth(πρ)) / (π (2π)²)`. -/
theorem tieOutOdd_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (p : ℤ × ℤ) :
    (tieOutOdd (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2 := by
  filter_upwards [coeFn_mulU (oddPhase p) (measurable_oddPhase p) (fun _ hρ => norm_oddPhase p hρ)
    (oddOut (hf.toLp f) p), oddOut_ae_tie hF hfF hc hf p, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hu : (starRingEnd ℂ) (oddUnit p ρ) * oddUnit p ρ = 1 := by
    rw [Complex.conj_mul', norm_oddUnit p hρ0]; simp
  rw [tieOutOdd, h1, h2, oddPhase, tieFactorO_eq _ _ hρ0 (oddConst_ne_zero p hρ0)]
  calc (starRingEnd ℂ) (oddUnit p ρ) * (((tieDensityO ρ : ℝ) : ℂ) *
        (((Real.sqrt (oddBlockW p ρ) : ℝ) : ℂ) / oddConst p (2 * ρ)) * oddSign p * piCoeffO (oddParam p ρ) f p.1 p.2)
      = ((tieDensityO ρ : ℝ) : ℂ) * ((starRingEnd ℂ) (oddUnit p ρ) * oddUnit p ρ) *
          piCoeffO (oddParam p ρ) f p.1 p.2 := by
        unfold oddUnit; ring
    _ = ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2 := by rw [hu]; ring

end Lightlike.Lorentz.SL2ROddPlancherel
