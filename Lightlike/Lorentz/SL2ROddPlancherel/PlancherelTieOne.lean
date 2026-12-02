import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelSurjective
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelRep

/-!
# The tie of the Plancherel transform of `SL(2,ℝ)` to the library's series, in one statement

Every component of the Plancherel transform `planT : L²(SL(2,ℝ)) → planH` is a matrix coefficient of the library's series
in its orthonormal `K`-type basis, for every `K`-type (`planT_tie`):

* the even principal components `√(ρ tanh πρ) ∫ f(g) ⟨ê_a, π⁰_{-2ρ}(g) ê_b⟩ dμ(g)` (`tieOutEven_ae_normalized`) and the
  odd ones `√(ρ coth πρ) ∫ f(g) ⟨ê_a, π¹_{-2ρ}(g) ê_b⟩ dμ(g)` at the single parameter `-2ρ` (`tieOutOddU_ae_normalized`),
  almost everywhere in `ρ`, for `f ∈ L¹ ∩ L²`; for `F ∈ L²` outside `L¹` the principal components are the continuous
  extension of these coefficients, the unique continuous map agreeing with them on the smooth compactly supported
  functions (`tieOutEven_unique_normalized`, and `tieOutOddU_unique_normalized` here for the single parameter);
* the discrete components `√(n/2 - 1/2) ∫ ⟨u_j, D_n^±(g) u_l⟩ F(g) dμ(g)` of `D_n^+` and `D_n^-`, `n = ν + 2`, for every
  `F ∈ L²` (`discCoefP`, `discCoefM`);

with the Plancherel identity `‖planT F‖² = ∫ |F|² dμ` (`norm_sq_planT`) and the bijectivity of `planT`
(`planT_bijective`).
-/

open MeasureTheory Set Filter Complex Lightlike.Lorentz.SL2R
open scoped InnerProductSpace Real

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The conjugate phase, which undoes `oddPhaseU`. -/
def oddPhaseUInv (p : ℤ × ℤ) (ρ : ℝ) : ℂ := (starRingEnd ℂ) (oddPhaseU p ρ)

lemma measurable_oddPhaseUInv (p : ℤ × ℤ) : Measurable (oddPhaseUInv p) :=
  Complex.continuous_conj.measurable.comp (measurable_oddPhaseU p)

lemma norm_oddPhaseUInv (p : ℤ × ℤ) (ρ : ℝ) (hρ : 0 < ρ) : ‖oddPhaseUInv p ρ‖ = 1 := by
  rw [oddPhaseUInv, Complex.norm_conj, norm_oddPhaseU p ρ hρ]

/-- **The odd transform at one parameter is the unique continuous extension of the normalised coefficients**: a
continuous `T : L²(SL(2,ℝ)) → L²(0, ∞)` that is `√(ρ coth(πρ)) ∫ f(g) ⟨ê_a, π^{odd}_{-2ρ}(g) ê_b⟩ dμ(g)` almost everywhere
on every smooth compactly supported `f` is `F ↦ tieOutOddU F (a, b)`. -/
theorem tieOutOddU_unique_normalized (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi) (hT : Continuous T)
    (h : ∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
          ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) :
    T = fun F => tieOutOddU F p := by
  set V := mulU (oddPhaseUInv p) (measurable_oddPhaseUInv p) (norm_oddPhaseUInv p)
  set W := mulU (oddPhaseU p) (measurable_oddPhaseU p) (norm_oddPhaseU p)
  have key : (fun F => V (T F)) = fun F => tieOutOdd F p := by
    refine tieOutOdd_unique_normalized p _ (V.continuous.comp hT) fun f hf hs => ?_
    filter_upwards [coeFn_mulU (oddPhaseUInv p) (measurable_oddPhaseUInv p) (norm_oddPhaseUInv p) (T (hf.toLp f)),
      h f hf hs] with ρ h1 h2
    rw [show (V (T (hf.toLp f)) : ℝ → ℂ) ρ = _ from h1, h2]
    by_cases hp : 0 ≤ p.1 ∧ p.2 ≤ -1
    · have hpar : oddParam p ρ = 2 * ρ := by simp [oddParam, hp]
      rw [hpar]
      simp_rw [inner_oHat_neg (2 * ρ) p.1 p.2]
      have hint : ∀ g, f g * ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2 *
          ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ) =
          ((starRingEnd ℂ) (oddNegPhase (2 * ρ) p.1) * oddNegPhase (2 * ρ) p.2) *
            (f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ) := fun g => by
        ring
      simp_rw [hint]
      rw [integral_const_mul]
      simp only [oddPhaseUInv, oddPhaseU, hp, and_self, ↓reduceIte, map_mul, Complex.conj_conj]
      ring
    · have hpar : oddParam p ρ = -(2 * ρ) := by simp [oddParam, hp]
      rw [hpar]
      simp only [oddPhaseUInv, oddPhaseU, hp, ↓reduceIte, map_one, one_mul]
  funext F
  have hF := congrFun key F
  refine Lp.ext ?_
  have hW : tieOutOddU F p = W (tieOutOdd F p) := rfl
  rw [hW, ← hF]
  filter_upwards [coeFn_mulU (oddPhaseU p) (measurable_oddPhaseU p) (norm_oddPhaseU p) (V (T F)),
    coeFn_mulU (oddPhaseUInv p) (measurable_oddPhaseUInv p) (norm_oddPhaseUInv p) (T F),
    ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  rw [h1, h2, ← mul_assoc, oddPhaseUInv, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_oddPhaseU p ρ hρ]
  simp

/-- **The tie of the Plancherel transform to the library's series**: for every `K`-type, the even and the odd principal
components of `planT` are, for `f ∈ L¹ ∩ L²` and almost every `ρ > 0`, the square root of the density times the matrix
coefficient `∫ f(g) ⟨ê_a, π_{-2ρ}(g) ê_b⟩ dμ(g)` of the library's principal series at the single parameter `-2ρ`; for
`F ∈ L²` outside `L¹` they are the continuous extension of these coefficients (the unique continuous map agreeing with
them on the smooth compactly supported functions); the discrete components are `√(n/2 - 1/2)` times the coefficients
`∫ ⟨u_j, D_n^±(g) u_l⟩ F(g) dμ(g)` of `discreteSeries` and `discreteSeriesMinus` for every `F ∈ L²`; `planT` satisfies
the Plancherel identity and is a bijection onto `planH`. -/
theorem planT_tie :
    (∀ (p : ℤ × ℤ) {f : SL2R → ℂ} (_hf1 : Integrable f haarN) (hf : MemLp f 2 haarN),
      (((planT ((memLp_haarR_of_haarN hf).toLp f)).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ => ((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ) *
          ∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) ∧
    (∀ (p : ℤ × ℤ) {f : SL2R → ℂ} (_hf1 : Integrable f haarN) (hf : MemLp f 2 haarN),
      (((planT ((memLp_haarR_of_haarN hf).toLp f)).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
          ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
          ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) ∧
    (∀ (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi), Continuous T →
      (∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
        (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun ρ => ((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ) *
            ∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) →
      T = fun F => ((planT F).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p) ∧
    (∀ (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi), Continuous T →
      (∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
        (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun ρ => ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
            ∫ g, f g * ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) →
      T = fun F => ((planT F).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p) ∧
    (∀ (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ), ((planT F).snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q =
      ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) : ℝ) : ℂ) *
        ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeries (q.1 + 2) g
          (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarN) ∧
    (∀ (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ), ((planT F).snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q =
      ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) : ℝ) : ℂ) *
        ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeriesMinus (q.1 + 2) g
          (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarN) ∧
    (∀ F : Lp ℂ 2 haarR, ‖planT F‖ ^ 2 = ∫ g, ‖F g‖ ^ 2 ∂haarN) ∧
    Function.Bijective planT :=
  ⟨fun p _ hf1 hf => tieOutEven_ae_normalized p hf1 hf,
    fun p _ hf1 hf => tieOutOddU_ae_normalized p hf1 hf,
    fun p T hT h => tieOutEven_unique_normalized p T hT h,
    fun p T hT h => tieOutOddU_unique_normalized p T hT h,
    fun _ _ => rfl, fun _ _ => rfl, norm_sq_planT, planT_bijective⟩

end Lightlike.Lorentz.SL2ROddPlancherel
