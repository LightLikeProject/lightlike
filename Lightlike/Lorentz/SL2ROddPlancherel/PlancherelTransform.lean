import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelNormalized
import Lightlike.Lorentz.SL2ROddPlancherel.OddPhase
import Lightlike.Lorentz.SL2ROddPlancherel.UnimodularMul
import Lightlike.Lorentz.SL2RPlancherel.KKSurjective
import Lightlike.Lorentz.SL2RPlancherel.DiscretePlancherelTotal
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBarWeights
import Lightlike.Lorentz.SL2ROddPlancherel.DiscreteMinusTie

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


/-! ### The transform -/

lemma summable_norm_sq_kkL2 (F : Lp ℂ 2 haarR) : Summable fun m : Fin 2 → ℤ => ‖kkL2 F m‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 (kkIso F).2
  have e : ∀ m, ‖(kkIso F : ∀ _ : Fin 2 → ℤ, L2Ioi) m‖ ^ (2 : ENNReal).toReal = (2 * π) ^ 2 * ‖kkL2 F m‖ ^ 2 := by
    intro m
    rw [kkIso_apply_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num
    ring
  simp_rw [e] at h
  exact (h.mul_left ((2 * π) ^ 2)⁻¹).congr fun m => by field_simp

lemma memℓp_tieOutEven (F : Lp ℂ 2 haarR) : Memℓp (fun p : ℤ × ℤ => tieOutEven F p) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun p : ℤ × ℤ => ‖kkL2 F ![2 * p.1, 2 * p.2]‖ ^ 2 :=
    (summable_norm_sq_kkL2 F).comp_injective fun p q h => by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp at h0 h1
      exact Prod.ext (by omega) (by omega)
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
  rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_tieOutEven,
    norm_sq_kkL2_even_L2]
  have : 0 ≤ discEven F p.1 p.2 := by unfold discEven; split_ifs <;> positivity
  linarith

lemma memℓp_tieOutOddU (F : Lp ℂ 2 haarR) : Memℓp (fun p : ℤ × ℤ => tieOutOddU F p) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun p : ℤ × ℤ => ‖kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1]‖ ^ 2 :=
    (summable_norm_sq_kkL2 F).comp_injective fun p q h => by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp at h0 h1
      exact Prod.ext (by omega) (by omega)
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
  rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_tieOutOddU, norm_tieOutOdd,
    norm_sq_kkL2_odd_L2]
  have : 0 ≤ discOdd F p.1 p.2 := by unfold discOdd; split_ifs <;> positivity
  linarith

/-- The `D_n⁺` coefficient `√(n/2 - 1/2) ∫ ⟨ê_j, D_n⁺(g) ê_l⟩ F(g) dμ(g)`, `n = ν + 2`. -/
def discCoefP (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) : ℂ :=
  ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) : ℝ) : ℂ) *
    ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeries (q.1 + 2) g
      (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarN

/-- The `D_n⁻` coefficient `√(n/2 - 1/2) ∫ ⟨ê_j, D_n⁻(g) ê_l⟩ F(g) dμ(g)`, `n = ν + 2`. -/
def discCoefM (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) : ℂ :=
  ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) : ℝ) : ℂ) *
    ∫ g, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1, discreteSeriesMinus (q.1 + 2) g
      (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ * F g ∂haarN

lemma weight_schur {n : ℕ} (hn : 2 ≤ n) : ((n : ℝ) / 2 - 1 / 2) * normK ^ 2 * schurRatio hn = normK := by
  have hfd := formalDegree_eq_inv hn
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  rw [← weight_eq, hfd, mul_assoc, inv_mul_cancel₀ hsr.ne', mul_one]

lemma norm_sq_discCoefP (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    ‖discCoefP F q‖ ^ 2 = normK * ‖⟪uLpBar (show 2 ≤ q.1 + 2 by omega) q.2, F⟫_ℂ‖ ^ 2 := by
  have hn : 2 ≤ q.1 + 2 := by omega
  have hw : (0 : ℝ) ≤ ((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg q.1 : (0 : ℝ) ≤ q.1)]
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn q.2.1, discreteSeries (q.1 + 2) g (kUnit hn q.2.2)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLpBar hn q.2, F⟫_ℂ := by
    rw [inner_uLpBar_eq_integral, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    rfl
  unfold discCoefP
  rw [integral_haarN, hI, norm_mul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos normK_pos]
  calc (Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK * (Real.sqrt (schurRatio hn) *
        ‖⟪uLpBar hn q.2, F⟫_ℂ‖))) ^ 2
      = (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * normK ^ 2 * schurRatio hn * ‖⟪uLpBar hn q.2, F⟫_ℂ‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hsr.le]; ring
    _ = _ := by rw [weight_schur hn]

lemma norm_sq_discCoefM (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    ‖discCoefM F q‖ ^ 2 = normK * ‖⟪uLp (show 2 ≤ q.1 + 2 by omega) q.2, F⟫_ℂ‖ ^ 2 := by
  have hn : 2 ≤ q.1 + 2 := by omega
  have hw : (0 : ℝ) ≤ ((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg q.1 : (0 : ℝ) ≤ q.1)]
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn q.2.1, discreteSeriesMinus (q.1 + 2) g (kUnit hn q.2.2)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLp hn q.2, F⟫_ℂ := by
    rw [inner_uLp_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    simp_rw [inner_discreteSeriesMinus_kUnit]
  unfold discCoefM
  rw [integral_haarN, hI, norm_mul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos normK_pos]
  calc (Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK * (Real.sqrt (schurRatio hn) *
        ‖⟪uLp hn q.2, F⟫_ℂ‖))) ^ 2
      = (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * normK ^ 2 * schurRatio hn * ‖⟪uLp hn q.2, F⟫_ℂ‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hsr.le]; ring
    _ = _ := by rw [weight_schur hn]

lemma memℓp_discCoefP (F : Lp ℂ 2 haarR) : Memℓp (discCoefP F) 2 := by
  refine memℓp_gen ?_
  have hB := discFam_orthonormal.inner_products_summable F
  have hs : Summable fun q : ℕ × ℕ × ℕ => ‖⟪discFam (false, q.1, q.2), F⟫_ℂ‖ ^ 2 :=
    hB.comp_injective fun a b h => by simpa using h
  refine (hs.mul_left normK).congr fun q => ?_
  rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_sq_discCoefP]
  rfl

lemma memℓp_discCoefM (F : Lp ℂ 2 haarR) : Memℓp (discCoefM F) 2 := by
  refine memℓp_gen ?_
  have hB := discFam_orthonormal.inner_products_summable F
  have hs : Summable fun q : ℕ × ℕ × ℕ => ‖⟪discFam (true, q.1, q.2), F⟫_ℂ‖ ^ 2 :=
    hB.comp_injective fun a b h => by simpa using h
  refine (hs.mul_left normK).congr fun q => ?_
  rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_sq_discCoefM]
  rfl

/-- **The Plancherel transform of `SL(2,ℝ)`** into `planH`: the even and odd principal-series transforms
`tieOutEven F (a, b)`, `tieOutOddU F (a, b)` at the parameter `-2ρ`, and the discrete-series coefficients
`√(n/2 - 1/2) ∫ ⟨ê_j, D_n^±(g) ê_l⟩ F(g) dμ(g)`, `μ = haarR/(4π²)`. -/
def planT (F : Lp ℂ 2 haarR) : planH :=
  WithLp.toLp 2 (WithLp.toLp 2 (⟨fun p => tieOutEven F p, memℓp_tieOutEven F⟩, ⟨fun p => tieOutOddU F p, memℓp_tieOutOddU F⟩),
    WithLp.toLp 2 (⟨discCoefP F, memℓp_discCoefP F⟩, ⟨discCoefM F, memℓp_discCoefM F⟩))

lemma planT_even (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) :
    ((planT F).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p = tieOutEven F p := rfl

lemma planT_odd (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) :
    ((planT F).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p = tieOutOddU F p := rfl

lemma planT_discP (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    ((planT F).snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = discCoefP F q := rfl

lemma planT_discM (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    ((planT F).snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = discCoefM F q := rfl

/-! ### Linearity -/

lemma discCoefP_eq (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    discCoefP F q = ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK *
      Real.sqrt (schurRatio (show 2 ≤ q.1 + 2 by omega))) : ℝ) : ℂ) * ⟪uLpBar (show 2 ≤ q.1 + 2 by omega) q.2, F⟫_ℂ := by
  have hn : 2 ≤ q.1 + 2 := by omega
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn q.2.1, discreteSeries (q.1 + 2) g (kUnit hn q.2.2)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLpBar hn q.2, F⟫_ℂ := by
    rw [inner_uLpBar_eq_integral, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    rfl
  unfold discCoefP
  rw [integral_haarN, hI, Complex.real_smul]
  push_cast
  ring

lemma discCoefM_eq (F : Lp ℂ 2 haarR) (q : ℕ × ℕ × ℕ) :
    discCoefM F q = ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK *
      Real.sqrt (schurRatio (show 2 ≤ q.1 + 2 by omega))) : ℝ) : ℂ) * ⟪uLp (show 2 ≤ q.1 + 2 by omega) q.2, F⟫_ℂ := by
  have hn : 2 ≤ q.1 + 2 := by omega
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn q.2.1, discreteSeriesMinus (q.1 + 2) g (kUnit hn q.2.2)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLp hn q.2, F⟫_ℂ := by
    rw [inner_uLp_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    simp_rw [inner_discreteSeriesMinus_kUnit]
  unfold discCoefM
  rw [integral_haarN, hI, Complex.real_smul]
  push_cast
  ring

lemma evenOut_add (F G : Lp ℂ 2 haarR) (p : ℤ × ℤ) : evenOut (F + G) p = evenOut F p + evenOut G p := by
  unfold evenOut; split_ifs <;> simp [map_add]

lemma evenOut_smul (c : ℂ) (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : evenOut (c • F) p = c • evenOut F p := by
  unfold evenOut; split_ifs <;> simp [map_smul]

lemma oddOut_add (F G : Lp ℂ 2 haarR) (p : ℤ × ℤ) : oddOut (F + G) p = oddOut F p + oddOut G p := by
  unfold oddOut; split_ifs <;> simp [map_add]

lemma oddOut_smul (c : ℂ) (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : oddOut (c • F) p = c • oddOut F p := by
  unfold oddOut; split_ifs <;> simp [map_smul]

lemma planT_add (F G : Lp ℂ 2 haarR) : planT (F + G) = planT F + planT G := by
  have h1 : ∀ p, tieOutEven (F + G) p = tieOutEven F p + tieOutEven G p := fun p => by
    simp only [tieOutEven, evenOut_add, map_add]
  have h2 : ∀ p, tieOutOddU (F + G) p = tieOutOddU F p + tieOutOddU G p := fun p => by
    simp only [tieOutOddU, tieOutOdd, oddOut_add, map_add]
  have h3 : ∀ q, discCoefP (F + G) q = discCoefP F q + discCoefP G q := fun q => by
    simp only [discCoefP_eq, inner_add_right, mul_add]
  have h4 : ∀ q, discCoefM (F + G) q = discCoefM F q + discCoefM G q := fun q => by
    simp only [discCoefM_eq, inner_add_right, mul_add]
  unfold planT
  simp only [← WithLp.toLp_add, Prod.mk_add_mk]
  congr 3 <;> (try refine Prod.ext ?_ ?_) <;> refine lp.ext (funext fun x => ?_) <;> simp only [lp.coeFn_add, Pi.add_apply] <;>
    first | exact h1 x | exact h2 x | exact h3 x | exact h4 x

lemma planT_smul (c : ℂ) (F : Lp ℂ 2 haarR) : planT (c • F) = c • planT F := by
  have h1 : ∀ p, tieOutEven (c • F) p = c • tieOutEven F p := fun p => by
    simp only [tieOutEven, evenOut_smul, map_smul]
  have h2 : ∀ p, tieOutOddU (c • F) p = c • tieOutOddU F p := fun p => by
    simp only [tieOutOddU, tieOutOdd, oddOut_smul, map_smul]
  have h3 : ∀ q, discCoefP (c • F) q = c • discCoefP F q := fun q => by
    simp only [discCoefP_eq, inner_smul_right, smul_eq_mul]; ring
  have h4 : ∀ q, discCoefM (c • F) q = c • discCoefM F q := fun q => by
    simp only [discCoefM_eq, inner_smul_right, smul_eq_mul]; ring
  unfold planT
  simp only [← WithLp.toLp_smul, Prod.smul_mk]
  congr 3 <;> (try refine Prod.ext ?_ ?_) <;> refine lp.ext (funext fun x => ?_) <;> simp only [lp.coeFn_smul, Pi.smul_apply] <;>
    first | exact h1 x | exact h2 x | exact h3 x | exact h4 x

/-- **The Plancherel transform as a linear map.** -/
def planTL : Lp ℂ 2 haarR →ₗ[ℂ] planH where
  toFun := planT
  map_add' := planT_add
  map_smul' := planT_smul

/-! ### The Plancherel identity -/

lemma memLp_haarN (F : Lp ℂ 2 haarR) : MemLp (F : SL2R → ℂ) 2 haarN := (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top

lemma norm_sq_lp {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

lemma norm_sq_lp_mk {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (f : ∀ i, E i) (hf : Memℓp f 2) :
    ‖(⟨f, hf⟩ : lp E 2)‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := norm_sq_lp _

lemma summable_mk {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (f : ∀ i, E i) (hf : Memℓp f 2) :
    Summable fun i => ‖f i‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 hf
  simpa [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

lemma summable_lp {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) :
    Summable fun i => ‖f i‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 f.2
  simpa [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

lemma hsSeriesN_congr {n n' : ℕ} (h : n = n') (hn : 2 ≤ n) (hn' : 2 ≤ n') (f : SL2R → ℂ) :
    hsSeriesN hn (discreteSeries n) f = hsSeriesN hn' (discreteSeries n') f := by subst h; rfl

lemma hsSeriesN_congr' {n n' : ℕ} (h : n = n') (hn : 2 ≤ n) (hn' : 2 ≤ n') (f : SL2R → ℂ) :
    hsSeriesN hn (discreteSeriesMinus n) f = hsSeriesN hn' (discreteSeriesMinus n') f := by subst h; rfl

lemma tsum_discCoefP (F : Lp ℂ 2 haarR) (m : ℕ) :
    ∑' jl : ℕ × ℕ, ‖discCoefP F (m, jl)‖ ^ 2 =
      (((m + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ m + 2 by omega) (discreteSeries (m + 2)) F := by
  have hw : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [hsSeriesN, ← tsum_mul_left]
  refine tsum_congr fun jl => ?_
  rw [discCoefP, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]

lemma tsum_discCoefM (F : Lp ℂ 2 haarR) (m : ℕ) :
    ∑' jl : ℕ × ℕ, ‖discCoefM F (m, jl)‖ ^ 2 =
      (((m + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ m + 2 by omega) (discreteSeriesMinus (m + 2)) F := by
  have hw : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [hsSeriesN, ← tsum_mul_left]
  refine tsum_congr fun jl => ?_
  rw [discCoefM, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]

/-- Splitting a discrete sum into the even and odd `n`. -/
lemma tsum_disc_split (a : ℕ × ℕ × ℕ → ℝ) (ha : Summable a) :
    ∑' q, a q = ∑' ν : ℕ, ∑' jl : ℕ × ℕ, a (2 * ν, jl) + ∑' ν : ℕ, ∑' jl : ℕ × ℕ, a (2 * ν + 1, jl) := by
  have hf : ∀ m, Summable fun jl : ℕ × ℕ => a (m, jl) := fun m => ha.prod_factor m
  set b : ℕ → ℝ := fun m => ∑' jl : ℕ × ℕ, a (m, jl) with hb
  have hS : Summable b := ha.prod
  have h2 : ∑' q, a q = ∑' m, b m := ha.tsum_prod' hf
  have he : Summable fun k => b (2 * k) := hS.comp_injective (i := fun k : ℕ => 2 * k) fun x y h => by
    simp only at h; omega
  have ho : Summable fun k => b (2 * k + 1) := hS.comp_injective (i := fun k : ℕ => 2 * k + 1) fun x y h => by
    simp only at h; omega
  rw [h2]
  exact (tsum_even_add_odd he ho).symm

/-- **The Plancherel identity for the transform**: `‖planT F‖² = ∫ |F|² dμ`, `μ = haarR/(4π²)`, for every
`F ∈ L²(SL(2,ℝ))`. -/
theorem norm_sq_planT (F : Lp ℂ 2 haarR) : ‖planT F‖ ^ 2 = ∫ g, ‖F g‖ ^ 2 ∂haarN := by
  have hf := memLp_haarN F
  have hF : (memLp_haarR_of_haarN hf).toLp (F : SL2R → ℂ) = F := Lp.toLp_coeFn F _
  rw [plancherel_normalized_L2 hf, hF, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [planT, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_sq_lp_mk, norm_sq_lp_mk, norm_sq_lp_mk, norm_sq_lp_mk]
  simp_rw [norm_tieOutOddU]
  rw [tsum_disc_split _ (summable_mk _ (memℓp_discCoefP F)),
    tsum_disc_split _ (summable_mk _ (memℓp_discCoefM F))]
  simp_rw [tsum_discCoefP, tsum_discCoefM]
  have e1 : ∀ ν : ℕ, (((2 * ν + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ 2 * ν + 2 by omega)
      (discreteSeries (2 * ν + 2)) F = (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
        hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) F := fun ν => by
    rw [hsSeriesN_congr (show 2 * ν + 2 = 2 * (ν + 1) by ring) _ (show 2 ≤ 2 * (ν + 1) by omega)]
    push_cast; ring_nf
  have e2 : ∀ ν : ℕ, (((2 * ν + 1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ 2 * ν + 1 + 2 by omega)
      (discreteSeries (2 * ν + 1 + 2)) F = (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
        hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) F := fun ν => by
    rw [hsSeriesN_congr (show 2 * ν + 1 + 2 = 2 * (ν + 1) + 1 by ring) _ (show 2 ≤ 2 * (ν + 1) + 1 by omega)]
    push_cast; ring_nf
  have e3 : ∀ ν : ℕ, (((2 * ν + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ 2 * ν + 2 by omega)
      (discreteSeriesMinus (2 * ν + 2)) F = (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
        hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) F := fun ν => by
    rw [hsSeriesN_congr' (show 2 * ν + 2 = 2 * (ν + 1) by ring) _ (show 2 ≤ 2 * (ν + 1) by omega)]
    push_cast; ring_nf
  have e4 : ∀ ν : ℕ, (((2 * ν + 1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * hsSeriesN (show 2 ≤ 2 * ν + 1 + 2 by omega)
      (discreteSeriesMinus (2 * ν + 1 + 2)) F = (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
        hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) F := fun ν => by
    rw [hsSeriesN_congr' (show 2 * ν + 1 + 2 = 2 * (ν + 1) + 1 by ring) _ (show 2 ≤ 2 * (ν + 1) + 1 by omega)]
    push_cast; ring_nf
  simp_rw [e1, e2, e3, e4]
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
