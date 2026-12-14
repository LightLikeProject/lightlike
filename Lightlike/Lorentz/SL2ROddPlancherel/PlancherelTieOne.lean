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

Source and normalisation: Kitaev, *Notes on SL(2,ℝ) representations*, arXiv:1711.08169v2, section 4.4. The measure `μ` is
`haarN = haarR/(4π²)`, where `haarR` is `sinh ξ dξ dα dθ` in the coordinates `k_α a_ξ k_θ` (`integral_haarR_torus`),
the measure `(sinh ξ) dξ dϕ dϑ` in Euler angles of Kitaev's Eq. (67); dividing by `4π²` absorbs the factor `(2π)⁻²` of his
Plancherel measure. The library's `D_n^±`, `n ≥ 2` (lowest `K`-weight `n`), are Kitaev's `D_λ^±` with `n = 2λ`: his
Eq. (79) gives the weight `(2π)⁻² (λ - 1/2) = (2π)⁻² (n/2 - 1/2)` for `D_λ^±` (half-integer `λ` for odd `n`), and his
Eq. (80) is the case of `PSL(2,ℝ)`, integer `λ` (even `n`), with weight `(2π)⁻² (λ - 1/2)`; the discrete components carry
`√(n/2 - 1/2)`, whose square is this weight. The principal densities are Kitaev's Eq. (80), `(2π)⁻² s tanh(πs) ds` for the
even series, and his Eq. (79) at `μ = 1/2`, `(2π)⁻² s coth(πs) ds` for the odd one, with `s = ρ` (Casimir `1/4 + ρ²`,
the parameter `-2ρ` of `principalSeries`). The formula in his labelling is `planT_tie_kitaev`.

Angle ranges: Kitaev's group is `PSL(2,ℝ)` and his Euler angles `g = e^{ϕΛ₀} e^{ξΛ₁} e^{-ϑΛ₀}` (his Eq. (40)) have
`e^{2πΛ₀} = -1` in `SL(2,ℝ)`, so `e^{ϕΛ₀} = k_{ϕ/2}` and `e^{ξΛ₁} = a_ξ`; a cell of `PSL(2,ℝ)` is `ϕ, ϑ ∈ (0, 2π]`, a cell of
`SL(2,ℝ)` is `ϕ ∈ (0, 2π]`, `ϑ ∈ (0, 4π)`. `haarR`, the image of `sinh ξ dξ dα dθ` on `α, θ ∈ [0, 2π)`, is his measure on one
`PSL(2,ℝ)` cell for the integrands of the formula (`|F|²` and `F(g) ⟨u, π(g) v⟩`, which are even under `g ↦ -g`), that is half
of his measure on an `SL(2,ℝ)` cell; with it his Eq. (80) is the even part of the formula and his Eq. (79) at `μ = 1/2` the
odd part, with the same `(2π)⁻²`.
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

/-! ### The formula in the labelling of the source -/

/-- The parameter `λ = n/2` of Kitaev's discrete series `D_λ^±` for the library's `D_n^±`, `n = ν + 2`. -/
def kitaevLambda (ν : ℕ) : ℝ := ((ν : ℝ) + 2) / 2

lemma two_mul_kitaevLambda (ν : ℕ) : 2 * kitaevLambda ν = ((ν + 2 : ℕ) : ℝ) := by
  unfold kitaevLambda; push_cast; ring

lemma one_le_kitaevLambda (ν : ℕ) : 1 ≤ kitaevLambda ν := by
  unfold kitaevLambda; have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν; linarith

lemma normK_eq_two_pi (x : ℂ) : (normK : ℂ) * x = ((2 * (π : ℂ)) ^ 2)⁻¹ * x := by
  unfold normK; push_cast; ring

lemma integral_haarN_complex (f : SL2R → ℂ) :
    ∫ g, f g ∂haarN = ((2 * π) ^ 2 : ℂ)⁻¹ * ∫ g, f g ∂haarR := by
  rw [integral_haarN, Complex.real_smul, normK_eq_two_pi]

/-- **The tie of the Plancherel transform in the labelling of the source** (Kitaev, arXiv:1711.08169v2, section 4.4,
Eqs. (79), (80)): with the Haar measure `haarR` and the factor `(2π)⁻²` written out, for every `K`-type,
* the even principal components are `√(s tanh(πs))` times `(2π)⁻² ∫ f(g) ⟨ê_a, π⁰_{-2s}(g) ê_b⟩ dg` and the odd ones
  `√(s coth(πs))` times `(2π)⁻² ∫ f(g) ⟨ê_a, π¹_{-2s}(g) ê_b⟩ dg`, at `s = ρ`, almost everywhere, for `f ∈ L¹ ∩ L²`;
  on `L²` they are the unique continuous map agreeing with these coefficients on the smooth compactly supported
  functions;
* the discrete components of `D_n^±`, `n = 2λ`, `λ = kitaevLambda ν ≥ 1`, are `√(λ - 1/2)` times
  `(2π)⁻² ∫ ⟨u_j, D_n^±(g) u_l⟩ F(g) dg`, for every `F ∈ L²`;
* `(2π)⁻² ∫ |F|² dg = ‖planT F‖²`, so that `∫ |F|² dg = (2π)⁻² (Σ_λ (λ - 1/2) Σ |·|² + ∫ s tanh(πs) Σ |·|² ds +
  ∫ s coth(πs) Σ |·|² ds)` in the coefficients `∫ F(g) ⟨·, π(g) ·⟩ dg` of the Haar measure `dg`;
* `planT` is a bijection onto `planH`. -/
theorem planT_tie_kitaev :
    (∀ (p : ℤ × ℤ) {f : SL2R → ℂ} (_hf1 : Integrable f haarR) (hf : MemLp f 2 haarR),
      (((planT (hf.toLp f)).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s => ((Real.sqrt (s * Real.tanh (π * s)) : ℝ) : ℂ) *
          (((2 * π) ^ 2 : ℂ)⁻¹ *
            ∫ g, f g * ⟪eHat (-(2 * s)) p.1, principalSeries 0 (-(2 * s)) g (eHat (-(2 * s)) p.2)⟫_ℂ ∂haarR)) ∧
    (∀ (p : ℤ × ℤ) {f : SL2R → ℂ} (_hf1 : Integrable f haarR) (hf : MemLp f 2 haarR),
      (((planT (hf.toLp f)).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s =>
          ((Real.sqrt (s * (Real.cosh (π * s) / Real.sinh (π * s))) : ℝ) : ℂ) *
          (((2 * π) ^ 2 : ℂ)⁻¹ *
            ∫ g, f g * ⟪oHat (-(2 * s)) p.1, principalSeries 1 (-(2 * s)) g (oHat (-(2 * s)) p.2)⟫_ℂ ∂haarR)) ∧
    (∀ (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi), Continuous T →
      (∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
        (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun s => ((Real.sqrt (s * Real.tanh (π * s)) : ℝ) : ℂ) * (((2 * π) ^ 2 : ℂ)⁻¹ *
            ∫ g, f g * ⟪eHat (-(2 * s)) p.1, principalSeries 0 (-(2 * s)) g (eHat (-(2 * s)) p.2)⟫_ℂ ∂haarR)) →
      T = fun F => ((planT F).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p) ∧
    (∀ (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi), Continuous T →
      (∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
        (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun s => ((Real.sqrt (s * (Real.cosh (π * s) / Real.sinh (π * s))) : ℝ) : ℂ) * (((2 * π) ^ 2 : ℂ)⁻¹ *
            ∫ g, f g * ⟪oHat (-(2 * s)) p.1, principalSeries 1 (-(2 * s)) g (oHat (-(2 * s)) p.2)⟫_ℂ ∂haarR)) →
      T = fun F => ((planT F).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p) ∧
    (∀ (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ), ((planT F).snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q =
      ((Real.sqrt (kitaevLambda q.1 - 1 / 2) : ℝ) : ℂ) * (((2 * π) ^ 2 : ℂ)⁻¹ *
        ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeries (q.1 + 2) g
          (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarR)) ∧
    (∀ (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ), ((planT F).snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q =
      ((Real.sqrt (kitaevLambda q.1 - 1 / 2) : ℝ) : ℂ) * (((2 * π) ^ 2 : ℂ)⁻¹ *
        ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeriesMinus (q.1 + 2) g
          (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarR)) ∧
    (∀ F : Lp ℂ 2 haarR, ((2 * π) ^ 2)⁻¹ * ∫ g, ‖F g‖ ^ 2 ∂haarR = ‖planT F‖ ^ 2) ∧
    Function.Bijective planT := by
  have hlam : ∀ ν : ℕ, kitaevLambda ν - 1 / 2 = ((ν + 2 : ℕ) : ℝ) / 2 - 1 / 2 := fun ν => by
    unfold kitaevLambda; push_cast; ring
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := planT_tie
  refine ⟨fun p f hf1 hf => ?_, fun p f hf1 hf => ?_, fun p T hT h => t3 p T hT fun f hf hs => ?_,
    fun p T hT h => t4 p T hT fun f hf hs => ?_, fun F q => ?_, fun F q => ?_, fun F => ?_, t8⟩
  · have hfN : MemLp f 2 haarN := hf.smul_measure ENNReal.ofReal_ne_top
    have h := t1 p (hf1.smul_measure ENNReal.ofReal_ne_top) hfN
    filter_upwards [h] with s hs
    rw [hs, integral_haarN_complex]
  · have hfN : MemLp f 2 haarN := hf.smul_measure ENNReal.ofReal_ne_top
    have h := t2 p (hf1.smul_measure ENNReal.ofReal_ne_top) hfN
    filter_upwards [h] with s hs
    rw [hs, integral_haarN_complex]
  · filter_upwards [h f hf hs] with s hs'
    rw [hs', integral_haarN_complex]
  · filter_upwards [h f hf hs] with s hs'
    rw [hs', integral_haarN_complex]
  · rw [t5, integral_haarN_complex, hlam]
  · rw [t6, integral_haarN_complex, hlam]
  · rw [t7, integral_haarN]
    unfold normK
    rw [smul_eq_mul]
    ring

end Lightlike.Lorentz.SL2ROddPlancherel
