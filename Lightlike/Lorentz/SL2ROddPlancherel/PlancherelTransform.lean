import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelNormalized
import Lightlike.Lorentz.SL2ROddPlancherel.OddPhase
import Lightlike.Lorentz.SL2ROddPlancherel.UnimodularMul

/-!
# The Plancherel transform of `SL(2,ℝ)` at one parameter

The odd transforms `tieOutOdd F (a, b)` use the parameter `ν = 2ρ` on the blocks `a ≥ 0 > b` and `ν = -2ρ` elsewhere
(`oddParam`).  The `K`-diagonal unimodular intertwiner `π_{2ρ} ≅ π_{-2ρ}` (`inner_principalSeries_odd_neg`) moves the
first to the second: multiplied by the unimodular phase `oddPhaseU` (`tieOutOddU`), every odd transform is, for
`f ∈ L¹ ∩ L²` and almost every `ρ > 0`, `√(ρ coth(πρ)) ∫ f(g) ⟨ê_a, π^{odd}_{-2ρ}(g) ê_b⟩ dμ(g)`
(`tieOutOddU_ae_normalized`), with the same norm (`norm_tieOutOddU`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The intertwiner relation for the orthonormal odd basis `oHat`. -/
lemma inner_oHat_neg (ν : ℝ) (a b : ℤ) (g : SL2R) :
    ⟪oHat ν a, principalSeries 1 ν g (oHat ν b)⟫_ℂ =
      (starRingEnd ℂ) (oddNegPhase ν a) * oddNegPhase ν b * ⟪oHat (-ν) a, principalSeries 1 (-ν) g (oHat (-ν) b)⟫_ℂ := by
  simp only [oHat, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [inner_principalSeries_odd_neg]
  ring

/-- **The phase that moves the odd blocks `a ≥ 0 > b` from `π_{2ρ}` to `π_{-2ρ}`.** -/
def oddPhaseU (p : ℤ × ℤ) (ρ : ℝ) : ℂ :=
  if 0 ≤ p.1 ∧ p.2 ≤ -1 then oddNegPhase (2 * ρ) p.1 * (starRingEnd ℂ) (oddNegPhase (2 * ρ) p.2) else 1

lemma measurable_oddPhaseU (p : ℤ × ℤ) : Measurable (oddPhaseU p) := by
  unfold oddPhaseU
  split_ifs
  · exact ((measurable_oddNegPhase p.1).comp (measurable_const.mul measurable_id)).mul
      (Complex.continuous_conj.measurable.comp ((measurable_oddNegPhase p.2).comp (measurable_const.mul measurable_id)))
  · exact measurable_const

lemma norm_oddPhaseU (p : ℤ × ℤ) (ρ : ℝ) (_ : 0 < ρ) : ‖oddPhaseU p ρ‖ = 1 := by
  unfold oddPhaseU
  split_ifs
  · rw [norm_mul, Complex.norm_conj, norm_oddNegPhase, norm_oddNegPhase, one_mul]
  · exact norm_one

/-- **The odd transform at the single parameter `-2ρ`**: `tieOutOdd F p` multiplied by `oddPhaseU p`. -/
def tieOutOddU (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : L2Ioi :=
  mulU (oddPhaseU p) (measurable_oddPhaseU p) (norm_oddPhaseU p) (tieOutOdd F p)

theorem norm_tieOutOddU (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : ‖tieOutOddU F p‖ = ‖tieOutOdd F p‖ :=
  LinearIsometry.norm_map _ _

/-- **The odd transform at one parameter, for `f ∈ L¹ ∩ L²`**:
`tieOutOddU F (a, b)(ρ) = √(ρ coth(πρ)) ∫ f(g) ⟨ê_a, π^{odd}_{-2ρ}(g) ê_b⟩ dμ(g)` for almost every `ρ > 0`. -/
theorem tieOutOddU_ae_normalized (p : ℤ × ℤ) {f : SL2R → ℂ} (hf1 : Integrable f haarN) (hf : MemLp f 2 haarN) :
    (tieOutOddU ((memLp_haarR_of_haarN hf).toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
        ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN := by
  filter_upwards [coeFn_mulU (oddPhaseU p) (measurable_oddPhaseU p) (norm_oddPhaseU p) (tieOutOdd _ p),
    tieOutOdd_ae_normalized p hf1 hf] with ρ h1 h2
  rw [show (tieOutOddU ((memLp_haarR_of_haarN hf).toLp f) p : ℝ → ℂ) ρ = _ from h1, h2]
  by_cases hp : 0 ≤ p.1 ∧ p.2 ≤ -1
  · have hpar : oddParam p ρ = 2 * ρ := by simp [oddParam, hp]
    rw [hpar]
    simp_rw [inner_oHat_neg (2 * ρ) p.1 p.2]
    have hint : ∀ g, f g * ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2 *
        ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ) =
        ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2) *
          (f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ) := fun g => by ring
    simp_rw [hint]
    rw [integral_const_mul]
    have hu : oddPhaseU p ρ * ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2) = 1 := by
      simp only [oddPhaseU, hp, and_self, ↓reduceIte]
      have e1 := Complex.mul_conj (oddNegPhase (2 * ρ) p.1)
      have e2 := Complex.mul_conj (oddNegPhase (2 * ρ) p.2)
      rw [Complex.normSq_eq_norm_sq, norm_oddNegPhase] at e1 e2
      calc oddNegPhase (2 * ρ) p.1 * (starRingEnd ℂ) (oddNegPhase (2 * ρ) p.2) *
            ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2)
          = (oddNegPhase (2 * ρ) p.1 * (starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1)) *
            (oddNegPhase (2 * ρ) p.2 * (starRingEnd ℂ) (oddNegPhase (2 * ρ) p.2)) := by ring
        _ = 1 := by rw [e1, e2]; norm_num
    calc oddPhaseU p ρ * (((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
          (((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2) *
            ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN))
        = (oddPhaseU p ρ * ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2)) *
          (((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
            ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) := by ring
      _ = _ := by rw [hu, one_mul]
  · have hpar : oddParam p ρ = -(2 * ρ) := by simp [oddParam, hp]
    rw [hpar]
    simp [oddPhaseU, hp]

/-! ### The target of the Plancherel transform -/

/-- **One principal-series parity of the target**: families `(C_{(a,b)})_{(a,b) ∈ ℤ²}` in `L²(0, ∞)`, square summable;
`C_{(a,b)}(ρ)` is the `(a, b)` matrix entry, in the orthonormal `K`-type basis, at the parameter `-2ρ`. -/
abbrev PSpace : Type := lp (fun _ : ℤ × ℤ => L2Ioi) 2

/-- **One discrete series family of the target**: square-summable families `(C_{(ν,j,l)})`, the `(j, l)` matrix entry
of `D_n`, `n = ν + 2`, in the orthonormal `K`-type basis `kUnit`. -/
abbrev DSpace : Type := lp (fun _ : ℕ × ℕ × ℕ => ℂ) 2

/-- **The target of the Plancherel transform of `SL(2,ℝ)`**: the Hilbert sum of the even and odd principal series parts
and of the holomorphic (`D_n⁺`) and antiholomorphic (`D_n⁻`) discrete series parts. -/
abbrev planH : Type := WithLp 2 (WithLp 2 (PSpace × PSpace) × WithLp 2 (DSpace × DSpace))


end Lightlike.Lorentz.SL2ROddPlancherel
