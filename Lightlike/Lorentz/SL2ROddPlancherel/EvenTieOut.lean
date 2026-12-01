import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.EvenTieOpp
import Lightlike.Lorentz.SL2ROddPlancherel.UnimodularMul

/-!
# The even block outputs with the phase removed

The block output `evenOut F p` of the even `K`-type `p = (a, b)` differs from the matrix coefficient of the even principal
series by the unimodular phase `tiePhaseE r l (ρ) = √(W_l W_r)(ρ) / c_{r,l}(2ρ)` of the ladder construction of the block
isometry (`EvenTieSame.lean`, `EvenTieOpp.lean`).  `tieOutEven F p = conj(phase) · evenOut F p` has the same norm as
`evenOut F p`, depends continuously on `F`, and on a smooth compactly supported `f` is, for almost every `ρ`, the positive
density `tieDensityE ρ = √(ρ tanh(πρ)) / (π (2π)²)` times the matrix coefficient `piCoeff (-2ρ) f a b` of the library's even
principal series in its `K`-type basis: `|tieOutEven|² = ρ tanh(πρ) / (π² (2π)⁴) |piCoeff (-2ρ) f a b|²`.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) only the smooth compactly supported
functions are treated here, since `π_ν(F) = ∫ F(g) π_ν(g) dg` is not defined by an integral for a general `F ∈ L²`; (2) the
block output equals the matrix coefficient only up to the unimodular phase, removed here by `tieOutEven`, which has no effect on
the norms; (3) the discrete weight `formalDegree n = (n - 1)/(8π²)` is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The block indices `(r, l)` of the even `K`-type `p`, as in the definition of `evenOut`. -/
def evenBlockIdx (p : ℤ × ℤ) : ℕ × ℕ :=
  if 0 ≤ p.1 ∧ p.2 ≤ 0 then (p.1.toNat, (-p.2).toNat)
  else if p.1 ≤ 0 ∧ 0 ≤ p.2 then ((-p.1).toNat, p.2.toNat)
  else if 0 < p.1 ∧ 0 < p.2 then (p.1.toNat, p.2.toNat)
  else ((-p.1).toNat, (-p.2).toNat)

/-- The radicand `ρ tanh(πρ) W_l(ρ) W_r(ρ)` of the even block transform. -/
def VE (r l : ℕ) (ρ : ℝ) : ℝ := ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ

/-- The positive density of the even principal series: `√(ρ tanh(πρ)) / (π (2π)²)`. -/
def tieDensityE (ρ : ℝ) : ℝ := Real.sqrt (ρ * Real.tanh (Real.pi * ρ)) / (Real.pi * (2 * Real.pi) ^ 2)

/-- The unimodular phase of the even block `(r, l)`: `√(W_l W_r)(ρ) / c_{r,l}(2ρ)`. -/
def tiePhaseE (r l : ℕ) (ρ : ℝ) : ℂ := ((Real.sqrt (wl l ρ * wl r ρ) : ℝ) : ℂ) / oppConst r l (2 * ρ)

lemma norm_oppConst_eq (r l : ℕ) (ρ : ℝ) : ‖oppConst r l (2 * ρ)‖ = Real.sqrt (wl l ρ * wl r ρ) := by
  rw [← norm_sq_oppConst r l ρ, Real.sqrt_sq (norm_nonneg _)]

/-- The phase has modulus one. -/
lemma norm_tiePhaseE (r l : ℕ) (ρ : ℝ) : ‖tiePhaseE r l ρ‖ = 1 := by
  have hpos : 0 < Real.sqrt (wl l ρ * wl r ρ) := Real.sqrt_pos.2 (mul_pos (wl_pos l ρ) (wl_pos r ρ))
  rw [tiePhaseE, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_oppConst_eq]
  exact div_self hpos.ne'

lemma measurable_tiePhaseE (r l : ℕ) : Measurable (tiePhaseE r l) := by
  have h : Continuous fun ρ : ℝ => oppConst r l (2 * ρ) := by
    unfold oppConst wP
    fun_prop
  have hw : Continuous fun ρ : ℝ => ((Real.sqrt (wl l ρ * wl r ρ) : ℝ) : ℂ) := by
    unfold wl
    fun_prop
  exact (hw.measurable.div h.measurable)

/-- **The tie factor of an even block is the positive density times the phase**, for `ρ ≥ 0`. -/
lemma tieFactorE_eq (r l : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tieFactorE (oppConst r l) (VE r l) ρ = ((tieDensityE ρ : ℝ) : ℂ) * tiePhaseE r l ρ := by
  have ht : 0 ≤ ρ * Real.tanh (Real.pi * ρ) := mul_nonneg hρ (tanh_nonneg_of_nonneg (by positivity))
  have hV : VE r l ρ = (ρ * Real.tanh (Real.pi * ρ)) * (wl l ρ * wl r ρ) := by unfold VE; ring
  have hc := oppConst_ne_zero r l (ρ)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  unfold tieFactorE tiePhaseE tieDensityE
  rw [hV, Real.sqrt_mul ht]
  push_cast
  field_simp

/-- The conjugate phase of the even `K`-type `p`. -/
def evenPhase (p : ℤ × ℤ) (ρ : ℝ) : ℂ := (starRingEnd ℂ) (tiePhaseE (evenBlockIdx p).1 (evenBlockIdx p).2 ρ)

lemma measurable_evenPhase (p : ℤ × ℤ) : Measurable (evenPhase p) :=
  Complex.continuous_conj.measurable.comp (measurable_tiePhaseE _ _)

lemma norm_evenPhase (p : ℤ × ℤ) (ρ : ℝ) : ‖evenPhase p ρ‖ = 1 := by
  rw [evenPhase, Complex.norm_conj, norm_tiePhaseE]

/-- **The even block output with the phase removed**: `conj(phase) · evenOut F p`, an isometric image of `evenOut F p`. -/
def tieOutEven (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : L2Ioi :=
  mulU (evenPhase p) (measurable_evenPhase p) (fun ρ _ => norm_evenPhase p ρ) (evenOut F p)

/-- The phase removal does not change the norm. -/
theorem norm_tieOutEven (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : ‖tieOutEven F p‖ = ‖evenOut F p‖ :=
  LinearIsometry.norm_map _ _

/-- The phase removal is continuous in `F`. -/
theorem continuous_tieOutEven (p : ℤ × ℤ) : Continuous fun F : Lp ℂ 2 haarR => tieOutEven F p :=
  (LinearIsometry.continuous _).comp (continuous_evenOut p)

lemma conj_tiePhaseE_mul_self (r l : ℕ) (ρ : ℝ) : (starRingEnd ℂ) (tiePhaseE r l ρ) * tiePhaseE r l ρ = 1 := by
  rw [Complex.conj_mul', norm_tiePhaseE]
  simp

/-- The conjugate phase cancels the phase of a tie factor: `conj(phase) · (density · phase · z) = density · z`. -/
lemma conj_phase_mul (r l : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) :
    (starRingEnd ℂ) (tiePhaseE r l ρ) * (tieFactorE (oppConst r l) (VE r l) ρ * z) =
      ((tieDensityE ρ : ℝ) : ℂ) * z := by
  rw [tieFactorE_eq r l hρ]
  calc (starRingEnd ℂ) (tiePhaseE r l ρ) * (((tieDensityE ρ : ℝ) : ℂ) * tiePhaseE r l ρ * z)
      = ((tieDensityE ρ : ℝ) : ℂ) * ((starRingEnd ℂ) (tiePhaseE r l ρ) * tiePhaseE r l ρ) * z := by ring
    _ = ((tieDensityE ρ : ℝ) : ℂ) * z := by rw [conj_tiePhaseE_mul_self]; ring

/-- **Every even block output is its tie factor times the matrix coefficient**, in the form of the block `(r, l)` of the
`K`-type `p`: for a smooth compactly supported `f`, almost everywhere in `ρ`. -/
theorem evenOut_ae_tie {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (p : ℤ × ℤ) :
    (evenOut (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => tieFactorE (oppConst (evenBlockIdx p).1 (evenBlockIdx p).2) (VE (evenBlockIdx p).1 (evenBlockIdx p).2) ρ *
        piCoeff (-(2 * ρ)) f p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  by_cases h1 : 0 ≤ a ∧ b ≤ 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, a = r := ⟨a.toNat, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = -(l : ℤ) := ⟨(-b).toNat, by omega⟩
    have e : evenBlockIdx ((r : ℤ), -(l : ℤ)) = (r, l) := by
      simp only [evenBlockIdx, h1, and_self, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [e]
    exact evenOut_same_right hF hfF hc hf r l
  by_cases h2 : a ≤ 0 ∧ 0 ≤ b
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, a = -(r : ℤ) := ⟨(-a).toNat, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = l := ⟨b.toNat, by omega⟩
    have hrl : ¬ (r = 0 ∧ l = 0) := by omega
    have e : evenBlockIdx (-(r : ℤ), (l : ℤ)) = (r, l) := by
      simp only [evenBlockIdx, h1, h2, and_self, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [e]
    exact evenOut_same_left hF hfF hc hf r l hrl
  by_cases h3 : 0 < a ∧ 0 < b
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, a = s := ⟨a.toNat, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = l := ⟨b.toNat, by omega⟩
    have e : evenBlockIdx ((s : ℤ), (l : ℤ)) = (s, l) := by
      simp only [evenBlockIdx, h1, h2, h3, and_self, ↓reduceIte, Int.toNat_natCast]
    rw [e]
    exact evenOut_opp_pos hF hfF hc hf s l (by omega) (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, a = -(s : ℤ) := ⟨(-a).toNat, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = -(l : ℤ) := ⟨(-b).toNat, by omega⟩
    have e : evenBlockIdx (-(s : ℤ), -(l : ℤ)) = (s, l) := by
      simp only [evenBlockIdx, h1, h2, h3, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [e]
    exact evenOut_opp_neg hF hfF hc hf s l (by omega) (by omega)

/-- **The even block outputs with the phase removed are the matrix coefficients of the even principal series**: for a smooth
compactly supported `f` and every even `K`-type `p = (a, b)`, `tieOutEven f p (ρ) = tieDensityE ρ · piCoeff (-2ρ) f a b`
for almost every `ρ > 0`, with `tieDensityE ρ = √(ρ tanh(πρ)) / (π (2π)²)`. -/
theorem tieOutEven_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (p : ℤ × ℤ) :
    (tieOutEven (hf.toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2 := by
  filter_upwards [coeFn_mulU (evenPhase p) (measurable_evenPhase p) (fun ρ _ => norm_evenPhase p ρ)
    (evenOut (hf.toLp f) p), evenOut_ae_tie hF hfF hc hf p, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  rw [tieOutEven, h1, h2, evenPhase]
  exact conj_phase_mul _ _ hρ0.le _

end Lightlike.Lorentz.SL2ROddPlancherel
