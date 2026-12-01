import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelEquivariant
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelTransform
import Lightlike.Lorentz.SL2ROddPlancherel.TieExtension

/-!
# Equivariance of the Plancherel transform of `SL(2,ℝ)` on all of `L²`

The transforms of the Plancherel formula intertwine the left and the right regular representations of `SL(2,ℝ)`
(`regRep`, `regRepR`) with the action of `π_ρ(h)` on the first, resp. of `π_ρ(h)⁻¹ = π_ρ(h⁻¹)` on the second index
of the `K`-type matrices, for **every** `F ∈ L²(SL(2,ℝ))`, every `h ∈ SL(2,ℝ)` and almost every `ρ > 0`:

* `tieOutEven_regRep`: `tieOutEven (L_h F) (a, b)(ρ) = ∑_c ⟨ê_a, π_{-2ρ}(h) ê_c⟩ tieOutEven F (c, b)(ρ)`;
* `tieOutEven_regRepR`: `tieOutEven (R_h F) (a, b)(ρ) = ∑_d tieOutEven F (a, d)(ρ) ⟨ê_d, π_{-2ρ}(h⁻¹) ê_b⟩`;
* `tieOutOddU_regRep`, `tieOutOddU_regRepR`: the same for the odd transform at the single parameter `-2ρ`
  (`tieOutOddU`) in the basis `oHat`;
* `discInt_regRep`, `discInt_regRepR` (`D_n⁺`) and `discIntMinus_regRep`, `discIntMinus_regRepR` (`D_n⁻`): the
  coefficients `∫ ⟨ê_j, D(g) ê_l⟩ F(g) dμ(g)` in the basis `kUnit`, every `F ∈ L²`.

The series converge (`HasSum`), with no hypothesis on `F` beyond `F ∈ L²`.  Measures as in `PlancherelEquivariant`:
`L²` is for `haarR`, the coefficient integrals are for `μ = haarN = haarR/(4π²)`.

**Proof.** On `L¹ ∩ L²` the transforms are the literal coefficient integrals times `√(density)`
(`tieOutEven_ae_normalized`, `tieOutOddU_ae_normalized`), and the identities are the Parseval identities of
`PlancherelEquivariant` (`hasSum_coeff_regular`, `hasSum_coeff_regularR`).  The extension to `L²` is
`ae_hasSum_of_dense`: if a family of `L²(0, ∞)`-valued maps has `∑_c ‖Φ F c‖² ≤ C ‖F‖²` (here from `plancherel_tie`) and
the coefficients `m(ρ)` have `∑_c |m(ρ, c)|² ≤ 1` (a row or a column of a unitary matrix in an orthonormal basis), an
almost-everywhere identity `∑_c m(ρ, c) Φ F c (ρ) = Ψ F (ρ)` on a dense set extends to every `F`: approximants with
summable errors, Borel–Cantelli for the pointwise errors and Cauchy–Schwarz for the series.  For the discrete series
the coefficients are inner products with an orthonormal system (`uLpBar_orthonormal`, `uLp_orthonormal`), and the
extension is by continuity (`hasSum_of_dense`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-! ### Cauchy–Schwarz for series -/

lemma summable_mul_and_norm_tsum_le {ι : Type*} {m d : ι → ℂ} (hm : Summable fun c => ‖m c‖ ^ 2)
    (hd : Summable fun c => ‖d c‖ ^ 2) :
    Summable (fun c => m c * d c) ∧
      ‖∑' c, m c * d c‖ ≤ Real.sqrt (∑' c, ‖m c‖ ^ 2) * Real.sqrt (∑' c, ‖d c‖ ^ 2) := by
  have hm' : Summable fun c => ‖m c‖ ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hm
  have hd' : Summable fun c => ‖d c‖ ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hd
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun c => norm_nonneg (m c)) (fun c => norm_nonneg (d c)) hm' hd'
  have hs' : Summable fun c => ‖m c * d c‖ := by simpa only [norm_mul] using hs
  refine ⟨hs'.of_norm, ?_⟩
  calc ‖∑' c, m c * d c‖ ≤ ∑' c, ‖m c * d c‖ := norm_tsum_le_tsum_norm hs'
    _ = ∑' c, ‖m c‖ * ‖d c‖ := by simp only [norm_mul]
    _ ≤ _ := hle
    _ = _ := by simp only [Real.rpow_two, Real.sqrt_eq_rpow]

/-! ### Extension from a dense set -/

lemma lintegral_ofReal_norm_sq_Ioi (v : L2Ioi) :
    ∫⁻ ρ, ENNReal.ofReal (‖(v : ℝ → ℂ) ρ‖ ^ 2) ∂(volume.restrict (Ioi (0 : ℝ))) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [norm_sq_L2Ioi]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v))
    (Eventually.of_forall fun _ => by positivity)).symm

lemma aemeasurable_ofReal_norm_sq (v : L2Ioi) :
    AEMeasurable (fun ρ => ENNReal.ofReal (‖(v : ℝ → ℂ) ρ‖ ^ 2)) (volume.restrict (Ioi (0 : ℝ))) :=
  ENNReal.measurable_ofReal.comp_aemeasurable ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2)

lemma lintegral_tsum_ofReal_norm_sq_Ioi {ι : Type*} [Countable ι] (v : ι → L2Ioi) (hv : Summable fun c => ‖v c‖ ^ 2) :
    ∫⁻ ρ, ∑' c, ENNReal.ofReal (‖(v c : ℝ → ℂ) ρ‖ ^ 2) ∂(volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal (∑' c, ‖v c‖ ^ 2) := by
  rw [lintegral_tsum fun c => aemeasurable_ofReal_norm_sq (v c)]
  simp only [lintegral_ofReal_norm_sq_Ioi]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hv).symm

lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {x : ι → ℝ} (hx : ∀ c, 0 ≤ x c)
    (h : ∑' c, ENNReal.ofReal (x c) ≠ ∞) : Summable x := by
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_ofReal (hx _)] using this

/-- **An almost-everywhere series identity extends from a dense set to every `F`**: `Φ F c ∈ L²(0, ∞)` with
`∑_c ‖Φ F c‖² ≤ C ‖F‖²`, `Ψ` continuous, coefficients with `∑_c |m(ρ, c)|² ≤ 1`. -/
theorem ae_hasSum_of_dense {X : Type*} [NormedAddCommGroup X] {ι : Type*} [Countable ι]
    (Φ : X → ι → L2Ioi) (Ψ : X → L2Ioi) (m : ℝ → ι → ℂ)
    (hm : ∀ ρ, Summable (fun c => ‖m ρ c‖ ^ 2) ∧ ∑' c, ‖m ρ c‖ ^ 2 ≤ 1)
    (hΦs : ∀ F, Summable fun c => ‖Φ F c‖ ^ 2) {C : ℝ} (hC : 0 ≤ C)
    (hΦb : ∀ F, ∑' c, ‖Φ F c‖ ^ 2 ≤ C * ‖F‖ ^ 2)
    (hΦsub : ∀ F G c, Φ (F - G) c = Φ F c - Φ G c) (hΨ : Continuous Ψ) {D : Set X} (hD : Dense D)
    (hDs : ∀ F ∈ D, ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun c => m ρ c * (Φ F c : ℝ → ℂ) ρ) ((Ψ F : ℝ → ℂ) ρ)) (F : X) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), HasSum (fun c => m ρ c * (Φ F c : ℝ → ℂ) ρ) ((Ψ F : ℝ → ℂ) ρ) := by
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμ
  -- approximants with summable errors
  have happ : ∀ n : ℕ, ∃ G ∈ D, ‖G - F‖ < (1 / 2 : ℝ) ^ n ∧ ‖Ψ G - Ψ F‖ < (1 / 2 : ℝ) ^ n := by
    intro n
    have hε : (0 : ℝ) < (1 / 2) ^ n := by positivity
    obtain ⟨δ, hδ, hδΨ⟩ := Metric.continuous_iff.1 hΨ F _ hε
    obtain ⟨G, hGD, hGF⟩ := hD.exists_dist_lt F (lt_min hδ hε)
    rw [dist_comm] at hGF
    refine ⟨G, hGD, ?_, ?_⟩
    · rw [← dist_eq_norm]; exact lt_of_lt_of_le hGF (min_le_right _ _)
    · rw [← dist_eq_norm]; exact hδΨ G (lt_of_lt_of_le hGF (min_le_left _ _))
  choose G hGD hGF hGΨ using happ
  -- the pointwise errors
  set e : ℕ → ℝ → ℝ≥0∞ := fun n ρ =>
    (∑' c, ENNReal.ofReal (‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2)) +
      ENNReal.ofReal (‖((Ψ (G n) - Ψ F : L2Ioi) : ℝ → ℂ) ρ‖ ^ 2) with he
  have hem : ∀ n, AEMeasurable (e n) μ := fun n =>
    (AEMeasurable.tsum fun c => aemeasurable_ofReal_norm_sq _).add (aemeasurable_ofReal_norm_sq _)
  have hint : ∀ n, ∫⁻ ρ, e n ρ ∂μ ≤ ENNReal.ofReal ((C + 1) * (1 / 4 : ℝ) ^ n) := by
    intro n
    rw [he, lintegral_add_right' _ (aemeasurable_ofReal_norm_sq _), lintegral_tsum_ofReal_norm_sq_Ioi _ (hΦs _),
      lintegral_ofReal_norm_sq_Ioi, ← ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖G n - F‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n := by
      rw [show (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGF n).le 2
    have h2 : ‖Ψ (G n) - Ψ F‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n := by
      rw [show (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGΨ n).le 2
    nlinarith [hΦb (G n - F), mul_le_mul_of_nonneg_left h1 hC]
  have hgeo : Summable fun n : ℕ => (C + 1) * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htot : ∫⁻ ρ, ∑' n, e n ρ ∂μ ≠ ∞ := by
    rw [lintegral_tsum hem]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top' (AEMeasurable.tsum hem) htot
  -- pointwise square summability of `Φ F`
  have hA : ∫⁻ ρ, ∑' c, ENNReal.ofReal (‖(Φ F c : ℝ → ℂ) ρ‖ ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_tsum_ofReal_norm_sq_Ioi _ (hΦs F)]
    exact ENNReal.ofReal_ne_top
  have hAfin := ae_lt_top' (AEMeasurable.tsum fun c => aemeasurable_ofReal_norm_sq _) hA
  have hsubΦ : ∀ q : ℕ × ι, (Φ (G q.1 - F) q.2 : ℝ → ℂ) =ᵐ[μ] (Φ (G q.1) q.2 : ℝ → ℂ) - (Φ F q.2 : ℝ → ℂ) := by
    intro q
    rw [hΦsub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hfin, hAfin, ae_all_iff.2 fun n => hDs (G n) (hGD n), ae_all_iff.2 hsubΦ,
    ae_all_iff.2 fun n => Lp.coeFn_sub (Ψ (G n)) (Ψ F)] with ρ hρfin hρA hρD hρΦ hρΨ
  -- at a good point `ρ`
  have hen : Tendsto (fun n => e n ρ) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hρfin.ne
  have hφ : Summable fun c => ‖(Φ F c : ℝ → ℂ) ρ‖ ^ 2 :=
    summable_of_tsum_ofReal_ne_top (fun _ => by positivity) hρA.ne
  have he_le : ∀ n, e n ρ ≤ ∑' k, e k ρ := fun n => ENNReal.le_tsum (f := fun k => e k ρ) n
  -- the errors of the series
  have hd_ne : ∀ n, ∑' c, ENNReal.ofReal (‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top hρfin.ne ((le_self_add).trans (he_le n))
  have hd : ∀ n, Summable fun c => ‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2 := fun n =>
    summable_of_tsum_ofReal_ne_top (fun _ => by positivity) (hd_ne n)
  have hD0 : Tendsto (fun n => ∑' c, ‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑' c, ENNReal.ofReal (‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hen (fun _ => zero_le)
        fun n => le_self_add
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hd n), ENNReal.toReal_ofReal
      (tsum_nonneg fun _ => by positivity)]
  have hΨ0 : Tendsto (fun n => ‖((Ψ (G n) - Ψ F : L2Ioi) : ℝ → ℂ) ρ‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (‖((Ψ (G n) - Ψ F : L2Ioi) : ℝ → ℂ) ρ‖ ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hen (fun _ => zero_le)
        fun n => le_add_self
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h2
    exact h2.congr fun n => by rw [Function.comp_apply, ENNReal.toReal_ofReal (by positivity)]
  -- the limit of the approximating values
  have hlimF : Tendsto (fun n => (Ψ (G n) : ℝ → ℂ) ρ) atTop (𝓝 ((Ψ F : ℝ → ℂ) ρ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp hΨ0
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
    rw [hρΨ n, Pi.sub_apply]
  obtain ⟨hmρs, hmρ⟩ := hm ρ
  have hS := (summable_mul_and_norm_tsum_le hmρs hφ).1
  have hlimS : Tendsto (fun n => (Ψ (G n) : ℝ → ℂ) ρ) atTop
      (𝓝 (∑' c, m ρ c * (Φ F c : ℝ → ℂ) ρ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp hD0
    simp only [Real.sqrt_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
    rw [← (hρD n).tsum_eq, ← (hρD n).summable.tsum_sub hS]
    have e1 : (fun c => m ρ c * (Φ (G n) c : ℝ → ℂ) ρ - m ρ c * (Φ F c : ℝ → ℂ) ρ) =
        fun c => m ρ c * (Φ (G n - F) c : ℝ → ℂ) ρ := by
      funext c
      rw [hρΦ (n, c), Pi.sub_apply, mul_sub]
    rw [e1]
    refine ((summable_mul_and_norm_tsum_le hmρs (hd n)).2).trans ?_
    simp only [Function.comp_apply]
    calc Real.sqrt (∑' c, ‖m ρ c‖ ^ 2) * Real.sqrt (∑' c, ‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2)
        ≤ 1 * Real.sqrt (∑' c, ‖(Φ (G n - F) c : ℝ → ℂ) ρ‖ ^ 2) := by
          gcongr
          exact Real.sqrt_le_one.mpr hmρ
      _ = _ := one_mul _
  have heq := tendsto_nhds_unique hlimS hlimF
  rw [← heq]
  exact hS.hasSum

/-- **A series identity extends from a dense set by continuity**: coefficients `Φ F c = κ ⟨u_c, F⟩` against an
orthonormal system, coefficients `m` with `∑_c |m_c|² < ∞`, `Ψ` continuous. -/
theorem hasSum_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    (u : ι → E) (hu : Orthonormal ℂ u) (κ : ℂ) (m : ι → ℂ) (hm : Summable fun c => ‖m c‖ ^ 2)
    (Ψ : E → ℂ) (hΨ : Continuous Ψ) {D : Set E} (hD : Dense D)
    (hDs : ∀ F ∈ D, HasSum (fun c => m c * (κ * ⟪u c, F⟫_ℂ)) (Ψ F)) (F : E) :
    HasSum (fun c => m c * (κ * ⟪u c, F⟫_ℂ)) (Ψ F) := by
  have hs : ∀ F, Summable fun c => ‖κ * ⟪u c, F⟫_ℂ‖ ^ 2 := fun F => by
    simpa only [norm_mul, mul_pow] using (hu.inner_products_summable F).mul_left (‖κ‖ ^ 2)
  have hb : ∀ F, ∑' c, ‖κ * ⟪u c, F⟫_ℂ‖ ^ 2 ≤ ‖κ‖ ^ 2 * ‖F‖ ^ 2 := fun F => by
    simp only [norm_mul, mul_pow]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hu.tsum_inner_products_le F) (by positivity)
  set S : E → ℂ := fun F => ∑' c, m c * (κ * ⟪u c, F⟫_ℂ) with hSdef
  have hlip : ∀ F G, ‖S F - S G‖ ≤ Real.sqrt (∑' c, ‖m c‖ ^ 2) * (‖κ‖ * ‖F - G‖) := by
    intro F G
    rw [hSdef, ← ((summable_mul_and_norm_tsum_le hm (hs F)).1).tsum_sub (summable_mul_and_norm_tsum_le hm (hs G)).1]
    have e1 : (fun c => m c * (κ * ⟪u c, F⟫_ℂ) - m c * (κ * ⟪u c, G⟫_ℂ)) =
        fun c => m c * (κ * ⟪u c, F - G⟫_ℂ) := by
      funext c; rw [inner_sub_right]; ring
    rw [e1]
    refine ((summable_mul_and_norm_tsum_le hm (hs (F - G))).2).trans ?_
    gcongr
    calc Real.sqrt (∑' c, ‖κ * ⟪u c, F - G⟫_ℂ‖ ^ 2) ≤ Real.sqrt (‖κ‖ ^ 2 * ‖F - G‖ ^ 2) :=
          Real.sqrt_le_sqrt (hb (F - G))
      _ = ‖κ‖ * ‖F - G‖ := by
          rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hSc : Continuous S := by
    refine Metric.continuous_iff.2 fun F ε hε => ?_
    set K := Real.sqrt (∑' c, ‖m c‖ ^ 2) * ‖κ‖ + 1 with hK
    have hK0 : 0 < K := by positivity
    refine ⟨ε / K, by positivity, fun G hG => ?_⟩
    rw [dist_eq_norm] at hG ⊢
    calc ‖S G - S F‖ ≤ Real.sqrt (∑' c, ‖m c‖ ^ 2) * (‖κ‖ * ‖G - F‖) := hlip G F
      _ ≤ K * ‖G - F‖ := by rw [hK, ← mul_assoc]; nlinarith [norm_nonneg (G - F)]
      _ < K * (ε / K) := by gcongr
      _ = ε := by field_simp
  have hext : S = Ψ := Continuous.ext_on hD hSc hΨ fun F hF => (hDs F hF).tsum_eq
  rw [← hext]
  exact (summable_mul_and_norm_tsum_le hm (hs F)).1.hasSum

/-! ### Rows and columns of a unitary matrix -/

section Unitary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma hasSum_norm_sq_inner {ι : Type*} (e : HilbertBasis ι ℂ V) (v : V) :
    HasSum (fun d => ‖⟪e d, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have h := e.hasSum_inner_mul_inner v v
  have e1 : (fun d => ⟪v, e d⟫_ℂ * ⟪e d, v⟫_ℂ) = fun d => ((‖⟪e d, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext d
    rw [← inner_conj_symm, Complex.conj_mul']
    push_cast; rfl
  rw [e1, inner_self_eq_norm_sq_to_K] at h
  have h3 := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at h3
  convert h3 using 1
  have : ((‖v‖ : ℂ)) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _) |>.symm

variable (σ : ContRepresentation ℂ SL2R V) (hu : ∀ g v, ‖σ g v‖ = ‖v‖)

include hu in
lemma inner_rep_eq (h : SL2R) (x y : V) : ⟪x, σ h y⟫_ℂ = ⟪σ h⁻¹ x, y⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(σ h : V →ₗ[ℂ] V), hu h⟩
  have hv : σ h (σ h⁻¹ x) = x := by
    change (σ h * σ h⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← L.inner_map_map (σ h⁻¹ x) y]
  change ⟪x, σ h y⟫_ℂ = ⟪σ h (σ h⁻¹ x), σ h y⟫_ℂ
  rw [hv]

include hu in
/-- A column of the matrix of a unitary operator in an orthonormal basis has norm one. -/
lemma column_norm_sq {ι : Type*} (e : HilbertBasis ι ℂ V) (h : SL2R) (b : ι) :
    Summable (fun d => ‖⟪e d, σ h (e b)⟫_ℂ‖ ^ 2) ∧ ∑' d, ‖⟪e d, σ h (e b)⟫_ℂ‖ ^ 2 ≤ 1 := by
  have hs := hasSum_norm_sq_inner e (σ h (e b))
  rw [hu, e.orthonormal.1 b, one_pow] at hs
  exact ⟨hs.summable, hs.tsum_eq.le⟩

include hu in
/-- A row of the matrix of a unitary operator in an orthonormal basis has norm one. -/
lemma row_norm_sq {ι : Type*} (e : HilbertBasis ι ℂ V) (h : SL2R) (a : ι) :
    Summable (fun c => ‖⟪e a, σ h (e c)⟫_ℂ‖ ^ 2) ∧ ∑' c, ‖⟪e a, σ h (e c)⟫_ℂ‖ ^ 2 ≤ 1 := by
  have e1 : (fun c => ‖⟪e a, σ h (e c)⟫_ℂ‖ ^ 2) = fun c => ‖⟪e c, σ h⁻¹ (e a)⟫_ℂ‖ ^ 2 := by
    funext c
    rw [inner_rep_eq σ hu, norm_inner_symm]
  rw [e1]
  have hs := hasSum_norm_sq_inner e (σ h⁻¹ (e a))
  rw [hu, e.orthonormal.1 a, one_pow] at hs
  exact ⟨hs.summable, hs.tsum_eq.le⟩

end Unitary

/-! ### The transforms: linearity, `ℓ²` bounds, the dense class -/

lemma kkL2_sub_apply (F G : Lp ℂ 2 (haarR : Measure SL2R)) (m : Fin 2 → ℤ) :
    kkL2 (F - G) m = kkL2 F m - kkL2 G m := by
  rw [map_sub, Pi.sub_apply]

lemma tieOutEven_sub (F G : Lp ℂ 2 (haarR : Measure SL2R)) (p : ℤ × ℤ) :
    tieOutEven (F - G) p = tieOutEven F p - tieOutEven G p := by
  simp only [tieOutEven, evenOut, kkL2_sub_apply]
  split_ifs <;> simp only [map_sub]

lemma tieOutOddU_sub (F G : Lp ℂ 2 (haarR : Measure SL2R)) (p : ℤ × ℤ) :
    tieOutOddU (F - G) p = tieOutOddU F p - tieOutOddU G p := by
  simp only [tieOutOddU, tieOutOdd, oddOut, kkL2_sub_apply]
  split_ifs <;> simp only [map_sub]

lemma continuous_tieOutOddU (p : ℤ × ℤ) : Continuous fun F : Lp ℂ 2 haarR => tieOutOddU F p :=
  (LinearIsometry.continuous _).comp (continuous_tieOutOdd p)

lemma formalDegree_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ formalDegree n := by
  unfold formalDegree
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  positivity

lemma hsSeries_nonneg {n : ℕ} (hn : 2 ≤ n) (D : ContRepresentation ℂ SL2R (holoSubmodule n))
    (F : Lp ℂ 2 (haarR : Measure SL2R)) : 0 ≤ hsSeries hn D F :=
  tsum_nonneg fun _ => by positivity

lemma plancherel_tie_bounds (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    ∑' p : ℤ × ℤ, ‖tieOutEven F p‖ ^ 2 ≤ ((2 * π) ^ 2)⁻¹ * ‖F‖ ^ 2 ∧
      ∑' p : ℤ × ℤ, ‖tieOutOddU F p‖ ^ 2 ≤ ((2 * π) ^ 2)⁻¹ * ‖F‖ ^ 2 := by
  have h := plancherel_tie F
  have hE : 0 ≤ ∑' p : ℤ × ℤ, ‖tieOutEven F p‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have hO : 0 ≤ ∑' p : ℤ × ℤ, ‖tieOutOdd F p‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have hR : 0 ≤ (∑' ν : ℕ, formalDegree (2 * (ν + 1)) *
            hsSeries (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1)) *
            hsSeries (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) F) +
        (∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) *
            hsSeries (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) *
            hsSeries (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) F) := by
    refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_) <;>
      exact tsum_nonneg fun ν => mul_nonneg (formalDegree_nonneg (by omega)) (hsSeries_nonneg _ _ _)
  have hπ : 0 < (2 * π) ^ 2 := by positivity
  simp only [norm_tieOutOddU]
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ hπ]; nlinarith
  · rw [inv_mul_eq_div, le_div_iff₀ hπ]; nlinarith

lemma summable_slice {f : ℤ × ℤ → ℝ} (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) (b : ℤ) :
    (Summable fun c => f (c, b)) ∧ ∑' c, f (c, b) ≤ ∑' p, f p :=
  ⟨hf.comp_injective fun _ _ h => (Prod.ext_iff.1 h).1,
    (hf.comp_injective fun _ _ h => (Prod.ext_iff.1 h).1).tsum_le_tsum_of_inj (fun c => (c, b))
      (fun _ _ h => (Prod.ext_iff.1 h).1) (fun p _ => hf0 p) (fun _ => le_rfl) hf⟩

lemma summable_slice' {f : ℤ × ℤ → ℝ} (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) (a : ℤ) :
    (Summable fun d => f (a, d)) ∧ ∑' d, f (a, d) ≤ ∑' p, f p :=
  ⟨hf.comp_injective fun _ _ h => (Prod.ext_iff.1 h).2,
    (hf.comp_injective fun _ _ h => (Prod.ext_iff.1 h).2).tsum_le_tsum_of_inj (fun d => (a, d))
      (fun _ _ h => (Prod.ext_iff.1 h).2) (fun p _ => hf0 p) (fun _ => le_rfl) hf⟩

lemma summable_norm_sq_of_memℓp {f : ℤ × ℤ → L2Ioi} (hf : Memℓp f 2) : Summable fun p => ‖f p‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 hf
  simpa only [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

/-- The classes of the functions in `L¹(μ) ∩ L²(μ)`. -/
lemma dense_L1L2 : Dense {F : Lp ℂ 2 (haarR : Measure SL2R) |
    ∃ (f : SL2R → ℂ) (_ : Integrable f haarN) (hf : MemLp f 2 haarN), F = (memLp_haarR_of_haarN hf).toLp f} := by
  refine dense_smoothClassSet.mono ?_
  rintro F ⟨f, hf, hs, rfl⟩
  obtain ⟨Fs, hFs, hfF, hc⟩ := hs
  have hcont : Continuous f := by
    have : f = Fs ∘ entriesOf := funext hfF
    rw [this]
    exact hFs.continuous.comp continuous_entriesOf
  have hi : Integrable f haarN := by
    unfold haarN
    exact (hcont.integrable_of_hasCompactSupport hc).smul_measure ENNReal.ofReal_ne_top
  have hm : MemLp f 2 haarN := by
    unfold haarN
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact ⟨f, hi, hm, rfl⟩

lemma memLp_comp_left {f : SL2R → ℂ} (hf : MemLp f 2 haarN) (h : SL2R) :
    MemLp (fun g => f (h⁻¹ * g)) 2 haarN :=
  hf.comp_measurePreserving (measurePreserving_mul_left haarN h⁻¹)

lemma memLp_comp_right {f : SL2R → ℂ} (hf : MemLp f 2 haarN) (h : SL2R) :
    MemLp (fun g => f (g * h)) 2 haarN :=
  hf.comp_measurePreserving (measurePreserving_mul_right haarN h)

lemma regRep_toLp_haarN (h : SL2R) {f : SL2R → ℂ} (hf : MemLp f 2 haarN) :
    regRep h ((memLp_haarR_of_haarN hf).toLp f) =
      (memLp_haarR_of_haarN (memLp_comp_left hf h)).toLp (fun g => f (h⁻¹ * g)) :=
  regRep_toLp h _

lemma regRepR_toLp_haarN (h : SL2R) {f : SL2R → ℂ} (hf : MemLp f 2 haarN) :
    regRepR h ((memLp_haarR_of_haarN hf).toLp f) =
      (memLp_haarR_of_haarN (memLp_comp_right hf h)).toLp (fun g => f (g * h)) :=
  regRepR_toLp h _

/-! ### The principal series: every `F ∈ L²`, every `h` -/

lemma hasSum_coeff_regularR_even (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R) (a b : ℤ) :
    HasSum (fun d => (∫ g, f g * ⟪eHat ν a, principalSeries 0 ν g (eHat ν d)⟫_ℂ ∂haarN) *
        ⟪eHat ν d, principalSeries 0 ν h⁻¹ (eHat ν b)⟫_ℂ)
      (∫ g, f (g * h) * ⟪eHat ν a, principalSeries 0 ν g (eHat ν b)⟫_ℂ ∂haarN) := by
  simpa only [coe_eHatBasis] using hasSum_coeff_regularR (principalSeries 0 ν) (continuous_principalSeries 0 ν)
    (principalSeries_norm 0 ν) (eHatBasis ν) hf h a b

lemma hasSum_coeff_regularR_odd (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R) (a b : ℤ) :
    HasSum (fun d => (∫ g, f g * ⟪oHat ν a, principalSeries 1 ν g (oHat ν d)⟫_ℂ ∂haarN) *
        ⟪oHat ν d, principalSeries 1 ν h⁻¹ (oHat ν b)⟫_ℂ)
      (∫ g, f (g * h) * ⟪oHat ν a, principalSeries 1 ν g (oHat ν b)⟫_ℂ ∂haarN) := by
  simpa only [coe_oHatBasis] using hasSum_coeff_regularR (principalSeries 1 ν) (continuous_principalSeries 1 ν)
    (principalSeries_norm 1 ν) (oHatBasis ν) hf h a b

/-- **The even transform intertwines the left regular representation**: for every `F ∈ L²(SL(2,ℝ))`, every
`h ∈ SL(2,ℝ)` and almost every `ρ > 0`,
`tieOutEven (L_h F) (a, b)(ρ) = ∑_c ⟨ê_a, π_{-2ρ}(h) ê_c⟩ tieOutEven F (c, b)(ρ)`. -/
theorem tieOutEven_regRep (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun c => ⟪eHat (-(2 * ρ)) a, principalSeries 0 (-(2 * ρ)) h (eHat (-(2 * ρ)) c)⟫_ℂ *
          (tieOutEven F (c, b) : ℝ → ℂ) ρ)
        ((tieOutEven (regRep h F) (a, b) : ℝ → ℂ) ρ) := by
  refine ae_hasSum_of_dense (fun F c => tieOutEven F (c, b)) (fun F => tieOutEven (regRep h F) (a, b))
    (fun ρ c => ⟪eHat (-(2 * ρ)) a, principalSeries 0 (-(2 * ρ)) h (eHat (-(2 * ρ)) c)⟫_ℂ)
    (fun ρ => by simpa only [coe_eHatBasis] using
      row_norm_sq (principalSeries 0 (-(2 * ρ))) (principalSeries_norm 0 _) (eHatBasis _) h a)
    (fun F => (summable_slice (summable_norm_sq_of_memℓp (memℓp_tieOutEven F)) (fun _ => by positivity) b).1)
    (C := ((2 * π) ^ 2)⁻¹) (by positivity)
    (fun F => ((summable_slice (summable_norm_sq_of_memℓp (memℓp_tieOutEven F))
      (fun _ => by positivity) b).2).trans (plancherel_tie_bounds F).1)
    (fun F G c => tieOutEven_sub F G (c, b))
    ((continuous_tieOutEven (a, b)).comp (regRep h).continuous) dense_L1L2 ?_ F
  rintro _ ⟨f, hf1, hf, rfl⟩
  rw [regRep_toLp_haarN h hf]
  filter_upwards [tieOutEven_ae_normalized (a, b) (hf1.comp_mul_left h⁻¹) (memLp_comp_left hf h),
    ae_all_iff.2 fun c => tieOutEven_ae_normalized (c, b) hf1 hf] with ρ hL hR
  simp only [hR, hL]
  have := (hasSum_coeff_regular_even (-(2 * ρ)) hf1 h a b).mul_left
    (((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ))
  convert this using 1
  · funext c; ring

/-- **The even transform intertwines the right regular representation**: for every `F ∈ L²(SL(2,ℝ))`, every
`h ∈ SL(2,ℝ)` and almost every `ρ > 0`,
`tieOutEven (R_h F) (a, b)(ρ) = ∑_d tieOutEven F (a, d)(ρ) ⟨ê_d, π_{-2ρ}(h⁻¹) ê_b⟩`. -/
theorem tieOutEven_regRepR (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun d => (tieOutEven F (a, d) : ℝ → ℂ) ρ *
          ⟪eHat (-(2 * ρ)) d, principalSeries 0 (-(2 * ρ)) h⁻¹ (eHat (-(2 * ρ)) b)⟫_ℂ)
        ((tieOutEven (regRepR h F) (a, b) : ℝ → ℂ) ρ) := by
  have key := ae_hasSum_of_dense (fun F d => tieOutEven F (a, d)) (fun F => tieOutEven (regRepR h F) (a, b))
    (fun ρ d => ⟪eHat (-(2 * ρ)) d, principalSeries 0 (-(2 * ρ)) h⁻¹ (eHat (-(2 * ρ)) b)⟫_ℂ)
    (fun ρ => by simpa only [coe_eHatBasis] using
      column_norm_sq (principalSeries 0 (-(2 * ρ))) (principalSeries_norm 0 _) (eHatBasis _) h⁻¹ b)
    (fun F => (summable_slice' (summable_norm_sq_of_memℓp (memℓp_tieOutEven F)) (fun _ => by positivity) a).1)
    (C := ((2 * π) ^ 2)⁻¹) (by positivity)
    (fun F => ((summable_slice' (summable_norm_sq_of_memℓp (memℓp_tieOutEven F))
      (fun _ => by positivity) a).2).trans (plancherel_tie_bounds F).1)
    (fun F G d => tieOutEven_sub F G (a, d))
    ((continuous_tieOutEven (a, b)).comp (regRepR h).continuous) dense_L1L2 ?_ F
  · filter_upwards [key] with ρ hρ
    convert hρ using 1
    funext d; ring
  rintro _ ⟨f, hf1, hf, rfl⟩
  rw [regRepR_toLp_haarN h hf]
  filter_upwards [tieOutEven_ae_normalized (a, b) (hf1.comp_mul_right h) (memLp_comp_right hf h),
    ae_all_iff.2 fun d => tieOutEven_ae_normalized (a, d) hf1 hf] with ρ hL hR
  simp only [hR, hL]
  have := (hasSum_coeff_regularR_even (-(2 * ρ)) hf1 h a b).mul_left
    (((Real.sqrt (ρ * Real.tanh (π * ρ)) : ℝ) : ℂ))
  convert this using 1
  · funext d; ring

/-- **The odd transform at `-2ρ` intertwines the left regular representation**: for every `F ∈ L²(SL(2,ℝ))`, every
`h` and almost every `ρ > 0`, `tieOutOddU (L_h F) (a, b)(ρ) = ∑_c ⟨ê_a, π^{odd}_{-2ρ}(h) ê_c⟩ tieOutOddU F (c, b)(ρ)`. -/
theorem tieOutOddU_regRep (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun c => ⟪oHat (-(2 * ρ)) a, principalSeries 1 (-(2 * ρ)) h (oHat (-(2 * ρ)) c)⟫_ℂ *
          (tieOutOddU F (c, b) : ℝ → ℂ) ρ)
        ((tieOutOddU (regRep h F) (a, b) : ℝ → ℂ) ρ) := by
  refine ae_hasSum_of_dense (fun F c => tieOutOddU F (c, b)) (fun F => tieOutOddU (regRep h F) (a, b))
    (fun ρ c => ⟪oHat (-(2 * ρ)) a, principalSeries 1 (-(2 * ρ)) h (oHat (-(2 * ρ)) c)⟫_ℂ)
    (fun ρ => by simpa only [coe_oHatBasis] using
      row_norm_sq (principalSeries 1 (-(2 * ρ))) (principalSeries_norm 1 _) (oHatBasis _) h a)
    (fun F => (summable_slice (summable_norm_sq_of_memℓp (memℓp_tieOutOddU F)) (fun _ => by positivity) b).1)
    (C := ((2 * π) ^ 2)⁻¹) (by positivity)
    (fun F => ((summable_slice (summable_norm_sq_of_memℓp (memℓp_tieOutOddU F))
      (fun _ => by positivity) b).2).trans (plancherel_tie_bounds F).2)
    (fun F G c => tieOutOddU_sub F G (c, b))
    ((continuous_tieOutOddU (a, b)).comp (regRep h).continuous) dense_L1L2 ?_ F
  rintro _ ⟨f, hf1, hf, rfl⟩
  rw [regRep_toLp_haarN h hf]
  filter_upwards [tieOutOddU_ae_normalized (a, b) (hf1.comp_mul_left h⁻¹) (memLp_comp_left hf h),
    ae_all_iff.2 fun c => tieOutOddU_ae_normalized (c, b) hf1 hf] with ρ hL hR
  simp only [hR, hL]
  have := (hasSum_coeff_regular_odd (-(2 * ρ)) hf1 h a b).mul_left
    (((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ))
  convert this using 1
  · funext c; ring

/-- **The odd transform at `-2ρ` intertwines the right regular representation**: for every `F ∈ L²(SL(2,ℝ))`,
every `h` and almost every `ρ > 0`,
`tieOutOddU (R_h F) (a, b)(ρ) = ∑_d tieOutOddU F (a, d)(ρ) ⟨ê_d, π^{odd}_{-2ρ}(h⁻¹) ê_b⟩`. -/
theorem tieOutOddU_regRepR (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun d => (tieOutOddU F (a, d) : ℝ → ℂ) ρ *
          ⟪oHat (-(2 * ρ)) d, principalSeries 1 (-(2 * ρ)) h⁻¹ (oHat (-(2 * ρ)) b)⟫_ℂ)
        ((tieOutOddU (regRepR h F) (a, b) : ℝ → ℂ) ρ) := by
  have key := ae_hasSum_of_dense (fun F d => tieOutOddU F (a, d)) (fun F => tieOutOddU (regRepR h F) (a, b))
    (fun ρ d => ⟪oHat (-(2 * ρ)) d, principalSeries 1 (-(2 * ρ)) h⁻¹ (oHat (-(2 * ρ)) b)⟫_ℂ)
    (fun ρ => by simpa only [coe_oHatBasis] using
      column_norm_sq (principalSeries 1 (-(2 * ρ))) (principalSeries_norm 1 _) (oHatBasis _) h⁻¹ b)
    (fun F => (summable_slice' (summable_norm_sq_of_memℓp (memℓp_tieOutOddU F)) (fun _ => by positivity) a).1)
    (C := ((2 * π) ^ 2)⁻¹) (by positivity)
    (fun F => ((summable_slice' (summable_norm_sq_of_memℓp (memℓp_tieOutOddU F))
      (fun _ => by positivity) a).2).trans (plancherel_tie_bounds F).2)
    (fun F G d => tieOutOddU_sub F G (a, d))
    ((continuous_tieOutOddU (a, b)).comp (regRepR h).continuous) dense_L1L2 ?_ F
  · filter_upwards [key] with ρ hρ
    convert hρ using 1
    funext d; ring
  rintro _ ⟨f, hf1, hf, rfl⟩
  rw [regRepR_toLp_haarN h hf]
  filter_upwards [tieOutOddU_ae_normalized (a, b) (hf1.comp_mul_right h) (memLp_comp_right hf h),
    ae_all_iff.2 fun d => tieOutOddU_ae_normalized (a, d) hf1 hf] with ρ hL hR
  simp only [hR, hL]
  have := (hasSum_coeff_regularR_odd (-(2 * ρ)) hf1 h a b).mul_left
    (((Real.sqrt (ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ))) : ℝ) : ℂ))
  convert this using 1
  · funext d; ring

/-! ### The discrete series: every `F ∈ L²`, every `h` -/

lemma integral_mul_toLp_haarN (φ : SL2R → ℂ) {f : SL2R → ℂ} (hf : MemLp f 2 haarN) :
    ∫ g, φ g * ((memLp_haarR_of_haarN hf).toLp f : SL2R → ℂ) g ∂haarN = ∫ g, f g * φ g ∂haarN := by
  refine integral_congr_ae ?_
  have h := (memLp_haarR_of_haarN hf).coeFn_toLp
  have h' : ∀ᵐ g ∂haarN, ((memLp_haarR_of_haarN hf).toLp f : SL2R → ℂ) g = f g := by
    unfold haarN
    exact Measure.ae_smul_measure h _
  filter_upwards [h'] with g hg
  rw [hg, mul_comm]

section Disc

variable {n : ℕ} (hn : 2 ≤ n) (D : ContRepresentation ℂ SL2R (holoSubmodule n))
  (hc : ∀ v, Continuous fun g => D g v) (hu : ∀ g v, ‖D g v‖ = ‖v‖)
  (u : ℕ × ℕ → Lp ℂ 2 (haarR : Measure SL2R)) (hon : Orthonormal ℂ u) (κ : ℂ)
  (hκ : ∀ (F : Lp ℂ 2 (haarR : Measure SL2R)) (k l : ℕ),
    ∫ g, ⟪kUnit hn k, D g (kUnit hn l)⟫_ℂ * F g ∂haarN = κ * ⟪u (k, l), F⟫_ℂ)

include hc hu hon hκ in
/-- The coefficients of a discrete series in `kUnit` intertwine the left regular representation, every `F ∈ L²`. -/
theorem disc_regRep_gen (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun k => ⟪kUnit hn j, D h (kUnit hn k)⟫_ℂ * ∫ g, ⟪kUnit hn k, D g (kUnit hn l)⟫_ℂ * F g ∂haarN)
      (∫ g, ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ * (regRep h F : SL2R → ℂ) g ∂haarN) := by
  have key := hasSum_of_dense (fun k => u (k, l)) (hon.comp _ fun k k' hk => (Prod.ext_iff.1 hk).1) κ
    (fun k => ⟪kUnit hn j, D h (kUnit hn k)⟫_ℂ)
    (by simpa only [kBasis_apply] using (row_norm_sq D hu (kBasis hn) h j).1)
    (fun F => κ * ⟪u (j, l), regRep h F⟫_ℂ)
    (continuous_const.mul ((continuous_const.inner continuous_id).comp (regRep h).continuous))
    dense_L1L2 ?_ F
  · simpa only [hκ] using key
  rintro _ ⟨f, hf1, hf, rfl⟩
  simp only [← hκ]
  have e1 : ∀ c, ∫ g, ⟪kUnit hn c, D g (kUnit hn l)⟫_ℂ * ((memLp_haarR_of_haarN hf).toLp f : SL2R → ℂ) g ∂haarN =
      ∫ g, f g * ⟪kUnit hn c, D g (kUnit hn l)⟫_ℂ ∂haarN := fun c =>
    integral_mul_toLp_haarN (fun g => ⟪kUnit hn c, D g (kUnit hn l)⟫_ℂ) hf
  have e2 : ∫ g, ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ *
        (regRep h ((memLp_haarR_of_haarN hf).toLp f) : SL2R → ℂ) g ∂haarN =
      ∫ g, f (h⁻¹ * g) * ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ ∂haarN := by
    rw [regRep_toLp_haarN h hf]
    exact integral_mul_toLp_haarN (fun g => ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ) (memLp_comp_left hf h)
  rw [e2]
  simp only [e1]
  simpa only [kBasis_apply] using hasSum_coeff_regular D hc hu (kBasis hn) hf1 h j l

include hc hu hon hκ in
/-- The coefficients of a discrete series in `kUnit` intertwine the right regular representation, every `F ∈ L²`. -/
theorem disc_regRepR_gen (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun d => (∫ g, ⟪kUnit hn j, D g (kUnit hn d)⟫_ℂ * F g ∂haarN) * ⟪kUnit hn d, D h⁻¹ (kUnit hn l)⟫_ℂ)
      (∫ g, ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ * (regRepR h F : SL2R → ℂ) g ∂haarN) := by
  have key := hasSum_of_dense (fun d => u (j, d)) (hon.comp _ fun k k' hk => (Prod.ext_iff.1 hk).2) κ
    (fun d => ⟪kUnit hn d, D h⁻¹ (kUnit hn l)⟫_ℂ)
    (by simpa only [kBasis_apply] using (column_norm_sq D hu (kBasis hn) h⁻¹ l).1)
    (fun F => κ * ⟪u (j, l), regRepR h F⟫_ℂ)
    (continuous_const.mul ((continuous_const.inner continuous_id).comp (regRepR h).continuous))
    dense_L1L2 ?_ F
  · simp only [hκ]
    convert key using 1
    funext d; ring
  rintro _ ⟨f, hf1, hf, rfl⟩
  simp only [← hκ]
  have e1 : ∀ d, ∫ g, ⟪kUnit hn j, D g (kUnit hn d)⟫_ℂ * ((memLp_haarR_of_haarN hf).toLp f : SL2R → ℂ) g ∂haarN =
      ∫ g, f g * ⟪kUnit hn j, D g (kUnit hn d)⟫_ℂ ∂haarN := fun d =>
    integral_mul_toLp_haarN (fun g => ⟪kUnit hn j, D g (kUnit hn d)⟫_ℂ) hf
  have e2 : ∫ g, ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ *
        (regRepR h ((memLp_haarR_of_haarN hf).toLp f) : SL2R → ℂ) g ∂haarN =
      ∫ g, f (g * h) * ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ ∂haarN := by
    rw [regRepR_toLp_haarN h hf]
    exact integral_mul_toLp_haarN (fun g => ⟪kUnit hn j, D g (kUnit hn l)⟫_ℂ) (memLp_comp_right hf h)
  rw [e2]
  simp only [e1]
  have := hasSum_coeff_regularR D hc hu (kBasis hn) hf1 h j l
  simp only [kBasis_apply] at this
  convert this using 1
  funext d; ring

end Disc

lemma integral_discP_eq {n : ℕ} (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) (k l : ℕ) :
    ∫ g, ⟪kUnit hn k, discreteSeries n g (kUnit hn l)⟫_ℂ * F g ∂haarN =
      ((normK * Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLpBar hn (k, l), F⟫_ℂ := by
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn k, discreteSeries n g (kUnit hn l)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLpBar hn (k, l), F⟫_ℂ := by
    rw [inner_uLpBar_eq_integral, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    rfl
  rw [integral_haarN, hI, Complex.real_smul]
  push_cast
  ring

lemma integral_discM_eq {n : ℕ} (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) (k l : ℕ) :
    ∫ g, ⟪kUnit hn k, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ * F g ∂haarN =
      ((normK * Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLp hn (k, l), F⟫_ℂ := by
  have hsr : 0 < schurRatio hn := schurRatio_pos hn
  have hI : ∫ g, ⟪kUnit hn k, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ * F g ∂haarR =
      ((Real.sqrt (schurRatio hn) : ℝ) : ℂ) * ⟪uLp hn (k, l), F⟫_ℂ := by
    rw [inner_uLp_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hsr).ne',
      Complex.ofReal_one, one_mul]
    simp_rw [inner_discreteSeriesMinus_kUnit]
  rw [integral_haarN, hI, Complex.real_smul]
  push_cast
  ring

/-- **The coefficients of `D_n⁺` intertwine the left regular representation**: for every `F ∈ L²(SL(2,ℝ))` and every
`h`, `∫ ⟨ê_j, D_n⁺(g) ê_l⟩ (L_h F)(g) dμ = ∑_k ⟨ê_j, D_n⁺(h) ê_k⟩ ∫ ⟨ê_k, D_n⁺(g) ê_l⟩ F(g) dμ`. -/
theorem discInt_regRep {n : ℕ} (hn : 2 ≤ n) (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun k => ⟪kUnit hn j, discreteSeries n h (kUnit hn k)⟫_ℂ *
        ∫ g, ⟪kUnit hn k, discreteSeries n g (kUnit hn l)⟫_ℂ * F g ∂haarN)
      (∫ g, ⟪kUnit hn j, discreteSeries n g (kUnit hn l)⟫_ℂ * (regRep h F : SL2R → ℂ) g ∂haarN) :=
  disc_regRep_gen hn (discreteSeries n) (continuous_discreteSeries n) (discreteSeries_norm n) (uLpBar hn)
    (uLpBar_orthonormal hn) _ (integral_discP_eq hn) h F j l

/-- **The coefficients of `D_n⁺` intertwine the right regular representation**: for every `F ∈ L²(SL(2,ℝ))` and every
`h`, `∫ ⟨ê_j, D_n⁺(g) ê_l⟩ (R_h F)(g) dμ = ∑_d (∫ ⟨ê_j, D_n⁺(g) ê_d⟩ F(g) dμ) ⟨ê_d, D_n⁺(h⁻¹) ê_l⟩`. -/
theorem discInt_regRepR {n : ℕ} (hn : 2 ≤ n) (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun d => (∫ g, ⟪kUnit hn j, discreteSeries n g (kUnit hn d)⟫_ℂ * F g ∂haarN) *
        ⟪kUnit hn d, discreteSeries n h⁻¹ (kUnit hn l)⟫_ℂ)
      (∫ g, ⟪kUnit hn j, discreteSeries n g (kUnit hn l)⟫_ℂ * (regRepR h F : SL2R → ℂ) g ∂haarN) :=
  disc_regRepR_gen hn (discreteSeries n) (continuous_discreteSeries n) (discreteSeries_norm n) (uLpBar hn)
    (uLpBar_orthonormal hn) _ (integral_discP_eq hn) h F j l

/-- **The coefficients of `D_n⁻` intertwine the left regular representation**, every `F ∈ L²`, every `h`. -/
theorem discIntMinus_regRep {n : ℕ} (hn : 2 ≤ n) (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun k => ⟪kUnit hn j, discreteSeriesMinus n h (kUnit hn k)⟫_ℂ *
        ∫ g, ⟪kUnit hn k, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ * F g ∂haarN)
      (∫ g, ⟪kUnit hn j, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ * (regRep h F : SL2R → ℂ) g ∂haarN) :=
  disc_regRep_gen hn (discreteSeriesMinus n) (continuous_discreteSeriesMinus n) (discreteSeriesMinus_norm n)
    (uLp hn) (uLp_orthonormal hn) _ (integral_discM_eq hn) h F j l

/-- **The coefficients of `D_n⁻` intertwine the right regular representation**, every `F ∈ L²`, every `h`. -/
theorem discIntMinus_regRepR {n : ℕ} (hn : 2 ≤ n) (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (j l : ℕ) :
    HasSum (fun d => (∫ g, ⟪kUnit hn j, discreteSeriesMinus n g (kUnit hn d)⟫_ℂ * F g ∂haarN) *
        ⟪kUnit hn d, discreteSeriesMinus n h⁻¹ (kUnit hn l)⟫_ℂ)
      (∫ g, ⟪kUnit hn j, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ * (regRepR h F : SL2R → ℂ) g ∂haarN) :=
  disc_regRepR_gen hn (discreteSeriesMinus n) (continuous_discreteSeriesMinus n) (discreteSeriesMinus_norm n)
    (uLp hn) (uLp_orthonormal hn) _ (integral_discM_eq hn) h F j l

end Lightlike.Lorentz.SL2ROddPlancherel
