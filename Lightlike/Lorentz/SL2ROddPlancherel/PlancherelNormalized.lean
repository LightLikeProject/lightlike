import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelTie
import Lightlike.Lorentz.SL2ROddPlancherel.TieCompact
import Lightlike.Lorentz.SL2ROddPlancherel.WeightNorm

/-!
# The Plancherel formula of `SL(2,ℝ)` with the normalised Haar measure and orthonormal `K`-type bases

With the Haar measure `μ = haarR / (4π²)` (`haarN`) and the orthonormal `K`-type bases `ê_k = π^{-1/2} e_k` of the even and
the odd principal series (`eHat`, `oHat`, `norm_eHat`, `norm_oHat`), the Plancherel formula has no constants: for every
`f ∈ L¹(μ) ∩ L²(μ)` (`plancherel_normalized`),
`∫ |f|² dμ = ∑_{(a,b) ∈ ℤ²} ∫_0^∞ ρ tanh(πρ) |∫ f(g) ⟨ê_a, π^{even}_{-2ρ}(g) ê_b⟩ dμ(g)|² dρ
  + ∑_{(a,b) ∈ ℤ²} ∫_0^∞ ρ coth(πρ) |∫ f(g) ⟨ê_a, π^{odd}_{±2ρ}(g) ê_b⟩ dμ(g)|² dρ
  + ∑_{n ≥ 2} (n/2 - 1/2) (∑_{j,l} |∫ f(g) ⟨ê_j, D_n⁺(g) ê_l⟩ dμ(g)|² + ∑_{j,l} |∫ f(g) ⟨ê_j, D_n⁻(g) ê_l⟩ dμ(g)|²)`.
Every term is a matrix coefficient of a representation of the library (`principalSeries 0`, `principalSeries 1`,
`discreteSeries n`, `discreteSeriesMinus n`) in its orthonormal `K`-type basis, over all `K`-types; the inner product is
conjugate-linear in its first argument, so `⟨ê_a, π(g) ê_b⟩` is the `(a, b)` matrix entry.

The label of the discrete series: `D_n^±` is indexed by its lowest `K`-weight `n ≥ 2`; its Bargmann label is `j = n/2`
(`j = 1, 3/2, 2, …`), and the weight `n/2 - 1/2` is `j - 1/2`.  The parameter of the principal series: the library's
`principalSeries ε ν` has the multiplier `|t|^{iν - 1}`, so `ν = -2ρ` is the parameter `s = 1/2 + iρ`; the odd blocks
`(a, b)` with `a ≥ 0 > b` use `ν = 2ρ` (`oddParam`), the equivalent representation: `π_{-ν} ≅ π_ν` through an
intertwining operator that is diagonal in the `K`-type basis with entries of modulus one, so the moduli of the coefficients
are the same at `±2ρ` (this intertwiner is not formalised here; the formula is stated with the parameter used).

For a general `f ∈ L²(μ)` the coefficient integrals need not converge (the principal-series coefficients are not square
integrable).  There the formula holds with the transforms `tieOutEven F (a, b)` and `tieOutOdd F (a, b)` of `L²(0, ∞)`
(`plancherel_normalized_L2`), which are, for `f ∈ L¹ ∩ L²` and almost every `ρ > 0`, exactly
`√(ρ tanh(πρ)) ∫ f(g) ⟨ê_a, π^{even}_{-2ρ}(g) ê_b⟩ dμ(g)` and `√(ρ coth(πρ)) ∫ f(g) ⟨ê_a, π^{odd}_{±2ρ}(g) ê_b⟩ dμ(g)`
(`tieOutEven_ae_normalized`, `tieOutOdd_ae_normalized`), and are the unique continuous extension of these values
(`tieOutEven_unique_normalized`, `tieOutOdd_unique_normalized`).  Not proved: surjectivity of the transform.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-! ### The constant of the normalisation -/

/-- The normalisation constant `K = 1/(4π²)`. -/
def normK : ℝ := (4 * π ^ 2)⁻¹

lemma normK_pos : 0 < normK := by unfold normK; positivity

/-- **The normalised Haar measure** `μ = haarR / (4π²)` of `SL(2,ℝ)`, for which the Plancherel weights are exactly
`ρ tanh(πρ)`, `ρ coth(πρ)` and `n/2 - 1/2`. -/
def haarN : Measure SL2R := ENNReal.ofReal normK • haarR

/-- **The orthonormal `K`-type basis of the even principal series**: `ê_k = π^{-1/2} e_k`. -/
def eHat (ν : ℝ) (k : ℤ) : L2R := (((Real.sqrt π)⁻¹ : ℝ) : ℂ) • kVecL2 ν k

/-- **The orthonormal `K`-type basis of the odd principal series**: `ê_k = π^{-1/2} e_k`. -/
def oHat (ν : ℝ) (k : ℤ) : L2R := (((Real.sqrt π)⁻¹ : ℝ) : ℂ) • weightL2 1 ν k

/-- **The Hilbert–Schmidt-type sum for the normalised Haar measure**: `∑_{j,l} |∫ f(g) ⟨ê_j, D(g) ê_l⟩ dμ(g)|²`. -/
def hsSeriesN {n : ℕ} (hn : 2 ≤ n) (D : ContRepresentation ℂ SL2R (holoSubmodule n)) (f : SL2R → ℂ) : ℝ :=
  ∑' p : ℕ × ℕ, ‖∫ g, ⟪kUnit hn p.1, D g (kUnit hn p.2)⟫_ℂ * f g ∂haarN‖ ^ 2

lemma norm_sqrt_pi_inv_smul (v : L2R) (hv : ‖v‖ ^ 2 = π) : ‖(((Real.sqrt π)⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  have hv' : ‖v‖ = Real.sqrt π := by rw [← hv, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), hv',
    inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne']

/-- The even basis vectors `ê_k` are unit vectors. -/
theorem norm_eHat (ν : ℝ) (k : ℤ) : ‖eHat ν k‖ = 1 := norm_sqrt_pi_inv_smul _ (norm_sq_kVecL2 ν k)

/-- The odd basis vectors `ê_k` are unit vectors. -/
theorem norm_oHat (ν : ℝ) (k : ℤ) : ‖oHat ν k‖ = 1 := norm_sqrt_pi_inv_smul _ (norm_sq_weightL2 1 ν k)

lemma ofReal_normK_ne_zero : ENNReal.ofReal normK ≠ 0 := by
  simpa using normK_pos

lemma toReal_ofReal_normK : (ENNReal.ofReal normK).toReal = normK := ENNReal.toReal_ofReal normK_pos.le

lemma integral_haarN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SL2R → E) :
    ∫ g, f g ∂haarN = normK • ∫ g, f g ∂haarR := by
  rw [haarN, integral_smul_measure, toReal_ofReal_normK]

lemma integrable_haarR_of_haarN {f : SL2R → ℂ} (hf : Integrable f haarN) : Integrable f haarR :=
  (integrable_smul_measure ofReal_normK_ne_zero ENNReal.ofReal_ne_top).1 hf

lemma memLp_haarR_of_haarN {f : SL2R → ℂ} (hf : MemLp f 2 haarN) : MemLp f 2 haarR := by
  have := hf.smul_measure (c := (ENNReal.ofReal normK)⁻¹) (ENNReal.inv_ne_top.2 ofReal_normK_ne_zero)
  rwa [haarN, smul_smul, ENNReal.inv_mul_cancel ofReal_normK_ne_zero ENNReal.ofReal_ne_top, one_smul] at this

/-- `‖F‖² = ∫ |f|²` for the `L²` class of `f`. -/
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

/-- `‖v‖² = ∫_0^∞ |v(ρ)|² dρ` in `L²(0, ∞)`. -/
lemma norm_sq_L2Ioi (v : L2Ioi) : ‖v‖ ^ 2 = ∫ ρ in Ioi (0 : ℝ), ‖(v : ℝ → ℂ) ρ‖ ^ 2 := by
  have h := norm_toLp_sq (Lp.memLp v)
  rwa [Lp.toLp_coeFn] at h

/-! ### The coefficients for the normalised measure -/

/-- The even coefficient for `μ` and `ê`: `∫ f ⟨ê_a, π_ν ê_b⟩ dμ = piCoeff ν f a b / (4π³)`. -/
lemma coeffN_even (ν : ℝ) (f : SL2R → ℂ) (a b : ℤ) :
    ∫ g, f g * ⟪eHat ν a, principalSeries 0 ν g (eHat ν b)⟫_ℂ ∂haarN =
      ((normK * π⁻¹ : ℝ) : ℂ) * piCoeff ν f a b := by
  rw [integral_haarN, piCoeff, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h : ⟪eHat ν a, principalSeries 0 ν g (eHat ν b)⟫_ℂ =
      ((π⁻¹ : ℝ) : ℂ) * ⟪kVecL2 ν a, principalSeries 0 ν g (kVecL2 ν b)⟫_ℂ := by
    simp only [eHat, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  dsimp only
  rw [h, Complex.ofReal_mul]
  ring

/-- The odd coefficient for `μ` and `ê`: `∫ f ⟨ê_a, π_ν ê_b⟩ dμ = piCoeffO ν f a b / (4π³)`. -/
lemma coeffN_odd (ν : ℝ) (f : SL2R → ℂ) (a b : ℤ) :
    ∫ g, f g * ⟪oHat ν a, principalSeries 1 ν g (oHat ν b)⟫_ℂ ∂haarN =
      ((normK * π⁻¹ : ℝ) : ℂ) * piCoeffO ν f a b := by
  rw [integral_haarN, piCoeffO, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h : ⟪oHat ν a, principalSeries 1 ν g (oHat ν b)⟫_ℂ =
      ((π⁻¹ : ℝ) : ℂ) * ⟪weightL2 1 ν a, principalSeries 1 ν g (weightL2 1 ν b)⟫_ℂ := by
    simp only [oHat, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  dsimp only
  rw [h, Complex.ofReal_mul]
  ring

lemma normK_mul_pi_inv : normK * π⁻¹ = (Real.pi * (2 * Real.pi) ^ 2)⁻¹ := by
  rw [normK]; field_simp; ring

lemma tieDensityE_mul_piCoeff (ρ : ℝ) (f : SL2R → ℂ) (a b : ℤ) :
    ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f a b = ((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ) *
      ∫ g, f g * ⟪eHat (-(2 * ρ)) a, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) b)⟫_ℂ ∂haarN := by
  rw [coeffN_even, normK_mul_pi_inv, tieDensityE, ← mul_assoc, ← Complex.ofReal_mul, div_eq_mul_inv]

lemma tieDensityO_mul_piCoeffO (p : ℤ × ℤ) (ρ : ℝ) (f : SL2R → ℂ) :
    ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2 =
      ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
        ∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ ∂haarN := by
  rw [coeffN_odd, normK_mul_pi_inv, tieDensityO, ← mul_assoc, ← Complex.ofReal_mul, div_eq_mul_inv]
  rfl

/-- **The even transform is the square root of the density times the normalised coefficient**, for `f ∈ L¹ ∩ L²`:
`tieOutEven F (a, b)(ρ) = √(ρ tanh(πρ)) ∫ f(g) ⟨ê_a, π^{even}_{-2ρ}(g) ê_b⟩ dμ(g)` for almost every `ρ > 0`. -/
theorem tieOutEven_ae_normalized (p : ℤ × ℤ) {f : SL2R → ℂ} (hf1 : Integrable f haarN) (hf : MemLp f 2 haarN) :
    (tieOutEven ((memLp_haarR_of_haarN hf).toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ) *
        ∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN := by
  filter_upwards [tieOutEven_ae_of_integrable p (integrable_haarR_of_haarN hf1) (memLp_haarR_of_haarN hf)] with ρ hρ
  rw [hρ, tieDensityE_mul_piCoeff]

/-- **The odd transform is the square root of the density times the normalised coefficient**, for `f ∈ L¹ ∩ L²`:
`tieOutOdd F (a, b)(ρ) = √(ρ coth(πρ)) ∫ f(g) ⟨ê_a, π^{odd}_{±2ρ}(g) ê_b⟩ dμ(g)` for almost every `ρ > 0`. -/
theorem tieOutOdd_ae_normalized (p : ℤ × ℤ) {f : SL2R → ℂ} (hf1 : Integrable f haarN) (hf : MemLp f 2 haarN) :
    (tieOutOdd ((memLp_haarR_of_haarN hf).toLp f) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
        ∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ ∂haarN := by
  filter_upwards [tieOutOdd_ae_of_integrable p (integrable_haarR_of_haarN hf1) (memLp_haarR_of_haarN hf)] with ρ hρ
  rw [hρ, tieDensityO_mul_piCoeffO]

/-- **The even transform is the unique continuous extension of the normalised coefficients**: a continuous
`T : L²(SL(2,ℝ)) → L²(0, ∞)` that is `√(ρ tanh(πρ)) ∫ f(g) ⟨ê_a, π^{even}_{-2ρ}(g) ê_b⟩ dμ(g)` almost everywhere on every
smooth compactly supported `f` is `F ↦ tieOutEven F (a, b)`. -/
theorem tieOutEven_unique_normalized (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi) (hT : Continuous T)
    (h : ∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => ((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ) *
          ∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN) :
    T = fun F => tieOutEven F p :=
  tieOutEven_unique p T hT fun f hf hs => (h f hf hs).trans (Eventually.of_forall fun ρ =>
    (tieDensityE_mul_piCoeff ρ f p.1 p.2).symm)

/-- **The odd transform is the unique continuous extension of the normalised coefficients**, as for the even one, with
`√(ρ coth(πρ))` and `π^{odd}_{±2ρ}`. -/
theorem tieOutOdd_unique_normalized (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi) (hT : Continuous T)
    (h : ∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => ((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ) *
          ∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ
            ∂haarN) :
    T = fun F => tieOutOdd F p :=
  tieOutOdd_unique p T hT fun f hf hs => (h f hf hs).trans (Eventually.of_forall fun ρ =>
    (tieDensityO_mul_piCoeffO p ρ f).symm)

/-! ### The formula -/

lemma hsSeriesN_eq {n : ℕ} (hn : 2 ≤ n) (D : ContRepresentation ℂ SL2R (holoSubmodule n)) {f : SL2R → ℂ}
    (hf : MemLp f 2 haarN) :
    hsSeriesN hn D f = normK ^ 2 * hsSeries hn D ((memLp_haarR_of_haarN hf).toLp f) := by
  rw [hsSeriesN, hsSeries, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [integral_haarN, norm_smul, mul_pow, Real.norm_of_nonneg normK_pos.le]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarR_of_haarN hf).coeFn_toLp] with g hg
  rw [hg]

lemma weight_eq (n : ℕ) : normK * formalDegree n = ((n : ℝ) / 2 - 1 / 2) * normK ^ 2 := by
  rw [formalDegree, normK]
  field_simp
  ring

/-- **The Plancherel formula of `SL(2,ℝ)` for every `f ∈ L²(μ)`**, `μ = haarR/(4π²)`, with the transforms
`tieOutEven`, `tieOutOdd` (the unique continuous extension of `√(density)` times the normalised coefficients,
`tieOutEven_ae_normalized`, `tieOutEven_unique_normalized`) and the weights `n/2 - 1/2 = j - 1/2` of `D_n^±`, `j = n/2`. -/
theorem plancherel_normalized_L2 {f : SL2R → ℂ} (hf : MemLp f 2 haarN) :
    ∫ g, ‖f g‖ ^ 2 ∂haarN =
      ∑' p : ℤ × ℤ, ‖tieOutEven ((memLp_haarR_of_haarN hf).toLp f) p‖ ^ 2 +
        ∑' p : ℤ × ℤ, ‖tieOutOdd ((memLp_haarR_of_haarN hf).toLp f) p‖ ^ 2 +
      ((∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) f +
          ∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) f) +
        (∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) f +
          ∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) f)) := by
  have hL : ∫ g, ‖f g‖ ^ 2 ∂haarN = normK * ‖(memLp_haarR_of_haarN hf).toLp f‖ ^ 2 := by
    rw [integral_haarN, norm_toLp_sq, smul_eq_mul]
  have hK : normK * (2 * π) ^ 2 = 1 := by rw [normK]; field_simp; ring
  rw [hL, plancherel_tie]
  simp only [hsSeriesN_eq _ _ hf, mul_add, ← mul_assoc, ← tsum_mul_left, hK, one_mul, weight_eq]

/-- **The Plancherel formula of `SL(2,ℝ)` for every `f ∈ L¹(μ) ∩ L²(μ)` in matrix coefficients**, `μ = haarR/(4π²)`:
`∫ |f|² dμ = ∑_{a,b} ∫_0^∞ ρ tanh(πρ) |∫ f ⟨ê_a, π^{even}_{-2ρ} ê_b⟩ dμ|² dρ
  + ∑_{a,b} ∫_0^∞ ρ coth(πρ) |∫ f ⟨ê_a, π^{odd}_{±2ρ} ê_b⟩ dμ|² dρ + ∑_{n ≥ 2} (n/2 - 1/2) (‖D_n⁺(f)‖²_HS + ‖D_n⁻(f)‖²_HS)`,
in the orthonormal `K`-type bases of the library's `principalSeries 0`, `principalSeries 1`, `discreteSeries n` and
`discreteSeriesMinus n`; `n/2 - 1/2 = j - 1/2` with `j = n/2` the Bargmann label of `D_n^±`. -/
theorem plancherel_normalized {f : SL2R → ℂ} (hf1 : Integrable f haarN) (hf : MemLp f 2 haarN) :
    ∫ g, ‖f g‖ ^ 2 ∂haarN =
      ∑' p : ℤ × ℤ, (∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (π * ρ) *
          ‖∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN‖ ^ 2) +
        ∑' p : ℤ × ℤ, (∫ ρ in Ioi (0 : ℝ), ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ)) *
          ‖∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ
            ∂haarN‖ ^ 2) +
      ((∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) f +
          ∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) f) +
        (∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) f +
          ∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) f)) := by
  have hE : ∀ p : ℤ × ℤ, ‖tieOutEven ((memLp_haarR_of_haarN hf).toLp f) p‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (π * ρ) *
        ‖∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN‖ ^ 2 := by
    intro p
    rw [norm_sq_L2Ioi]
    refine integral_congr_ae ?_
    filter_upwards [tieOutEven_ae_normalized p hf1 hf, ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
    rw [hρ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (mul_nonneg (le_of_lt hρ0) (tanh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le (le_of_lt hρ0))))]
  have hO : ∀ p : ℤ × ℤ, ‖tieOutOdd ((memLp_haarR_of_haarN hf).toLp f) p‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ)) *
        ‖∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ
          ∂haarN‖ ^ 2 := by
    intro p
    rw [norm_sq_L2Ioi]
    refine integral_congr_ae ?_
    filter_upwards [tieOutOdd_ae_normalized p hf1 hf, ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
    rw [hρ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (show 0 ≤ ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ)) from rhoCothR_nonneg hρ0)]
  rw [plancherel_normalized_L2 hf]
  simp only [hE, hO]

end Lightlike.Lorentz.SL2ROddPlancherel
