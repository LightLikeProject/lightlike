import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddSameTrans
import Lightlike.Lorentz.SL2ROddPlancherel.OddSchur
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockSplit
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteTotal

/-!
# The moment functions of the odd opposite-sign block are orthogonal to the principal-series coefficients

The moment vectors `momVec` of the odd opposite-sign block span the discrete span, which is spanned by the profiles `ψ_ν` of
the odd discrete series, so each moment function is a finite combination of the `ψ_ν` on `(0, ∞)`, and by the Schur
orthogonality `∫ Φ_{l,s} conj ψ_ν sinh = 0` (`integral_oppMom_mul_conj_mcoefO_eq_zero`).  Their truncations by bump functions
are test functions of `(0, ∞)` whose sources converge to the moment vectors in `L²` and whose pairings with the coefficients tend
to `0` (`tendsto_srcL_truncT`, `tendsto_pairO_truncFun`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

lemma momSrc_eq_ofReal (s l i : ℕ) (ξ : ℝ) :
    momSrc s l i ξ = (((Real.sqrt (Real.sinh ξ)) * oppMom s l i ξ : ℝ) : ℂ) := by
  unfold momSrc phiSrc oppMom
  push_cast
  ring

lemma coeFn_finset_sum_ae {μ : Measure ℝ} {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ((∑ i ∈ S, f i : Lp ℂ 2 μ) : ℝ → ℂ) x = ∑ i ∈ S, (f i : ℝ → ℂ) x := by
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hx
  | insert a S ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ S, f i), ih] with x h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, Pi.add_apply, h2]

/-- On `(0, ∞)` a moment function is a finite combination of the profiles of the odd discrete series. -/
theorem exists_oppMom_eq_sum (s l : ℕ) (i : DiscIdx l s) :
    ∃ c : OppIdx l s → ℂ, ∀ ξ : ℝ, 0 < ξ →
      ((oppMom s l i.1 ξ : ℝ) : ℂ) = ∑ ν, c ν * psiFunO l s ν ξ := by
  classical
  have hmem : momVec s l i ∈ discSpanO l s := by
    rw [← momSpan_eq_discSpanO]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun ξ hξ => ?_⟩
  have hae : momSrc s l i.1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ξ => ∑ ν, c ν * psiSrcO l s ν ξ := by
    have h1 : (momVec s l i : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] momSrc s l i.1 :=
      MemLp.coeFn_toLp (memLp_momSrc s l i.1 i.2 i.1.2)
    have hν : ∀ ν : OppIdx l s, ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        ((c ν • psiVecO l s ν : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℂ) ξ =
          c ν * psiSrcO l s ν ξ := by
      intro ν
      have hp : (psiVecO l s ν : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO l s ν :=
        MemLp.coeFn_toLp (memLp_psiSrcO l s ν)
      filter_upwards [Lp.coeFn_smul (c ν) (psiVecO l s ν), hp] with ξ e1 e2
      rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    filter_upwards [h1, coeFn_finset_sum_ae (Finset.univ : Finset (OppIdx l s))
      (fun ν => c ν • psiVecO l s ν), ae_all_iff.2 hν] with ξ e1 e2 e3
    rw [← e1, ← hc, e2]
    exact Finset.sum_congr rfl fun ν _ => e3 ν
  have hmomc : ContinuousOn (momSrc s l i.1) (Ioi 0) := by
    unfold momSrc phiSrc
    refine (Complex.continuous_ofReal.comp continuous_cosh_inv).continuousOn.mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (Real.continuous_sqrt.comp Real.continuous_sinh).continuousOn.mul ?_
    unfold phiN
    refine ((Real.continuous_cosh.sub continuous_const).pow _).continuousOn.div
      (Real.continuous_sinh.pow _).continuousOn fun x hx => pow_ne_zero _ (Real.sinh_pos_iff.2 hx).ne'
  have hpsic : ContinuousOn (fun ξ => ∑ ν, c ν * psiSrcO l s ν ξ) (Ioi 0) := by
    refine (continuous_finsetSum _ fun ν _ => ?_).continuousOn
    refine continuous_const.mul ?_
    unfold psiSrcO
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_sinh)).mul
      (continuous_psiFunO l s ν)
  have heq : EqOn (momSrc s l i.1) (fun ξ => ∑ ν, c ν * psiSrcO l s ν ξ) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hmomc hpsic
  have hh := heq hξ
  have hsq : ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hξ)).ne'
  rw [momSrc_eq_ofReal] at hh
  simp only [psiSrcO] at hh
  apply mul_left_cancel₀ hsq
  rw [Finset.mul_sum]
  push_cast at hh
  rw [hh]
  exact Finset.sum_congr rfl fun ν _ => by ring

lemma psiFunO_decay (s l : ℕ) (ν : OppIdx s l) :
    ∃ C : ℝ, ∀ ξ : ℝ, 0 ≤ ξ →
      ‖psiFunO s l ν ξ‖ ≤ C * Real.exp (-(((2 * nu ν + 1 : ℕ) : ℝ) / 2 * ξ)) :=
  ⟨_, fun ξ hξ => norm_profileFun_le_decay (nu ν) (l - nu ν) (s - nu ν) _ ξ hξ⟩

lemma integrableOn_psiFunO_mul_conj (t : ℝ) (s l : ℕ) (ν : OppIdx l s) :
    IntegrableOn (fun ξ => psiFunO l s ν ξ * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) *
      (Real.sinh ξ : ℂ)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := psiFunO_decay l s ν
  have h1 := integrableOn_bdd_mul_conj_decay (continuous_mcoefO 1 t (l : ℤ) (s : ℤ))
    (fun ξ => norm_mcoefO_le 1 t (l : ℤ) (s : ℤ) ξ) (continuous_psiFunO l s ν)
    (one_lt_half_two_mul_add_one _ (nu_pos ν)) hC
  exact integrableOn_conj_swap h1

lemma integrableOn_oppMom_mul_conj (t : ℝ) (s l : ℕ) (i : DiscIdx l s) :
    IntegrableOn (fun ξ => ((oppMom s l i.1 ξ : ℝ) : ℂ) * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) *
      (Real.sinh ξ : ℂ)) (Ioi 0) := by
  classical
  obtain ⟨c, hc⟩ := exists_oppMom_eq_sum s l i
  have h := integrable_finsetSum (Finset.univ : Finset (OppIdx l s))
    (fun ν _ => (integrableOn_psiFunO_mul_conj t s l ν).const_mul (c ν))
  refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
  rw [hc ξ hξ, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- **The moment functions are orthogonal to the principal-series coefficients**:
`∫_{(0,∞)} m_i conj Φ_{l,s} sinh = 0`. -/
theorem integral_oppMom_mul_conj_mcoefO_eq_zero (t : ℝ) (s l : ℕ) (i : DiscIdx l s) :
    ∫ ξ in Ioi 0, ((oppMom s l i.1 ξ : ℝ) : ℂ) * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) *
      (Real.sinh ξ : ℂ) = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_oppMom_eq_sum s l i
  have hint := integrableOn_psiFunO_mul_conj t s l
  have hz : ∀ ν : OppIdx l s, ∫ ξ in Ioi 0, psiFunO l s ν ξ *
      (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) * (Real.sinh ξ : ℂ) = 0 := by
    intro ν
    have h0 := integral_mcoefO_mul_conj_psiFunO_eq_zero t s l ν
    have := congrArg (starRingEnd ℂ) h0
    rw [← integral_conj, map_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    simp only [map_mul, Complex.conj_ofReal, conj_psiFunO]
    ring
  have e : ∫ ξ in Ioi 0, ((oppMom s l i.1 ξ : ℝ) : ℂ) * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) *
      (Real.sinh ξ : ℂ) = ∑ ν, c ν * ∫ ξ in Ioi 0, psiFunO l s ν ξ *
        (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) ξ) * (Real.sinh ξ : ℂ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun ν _ => (hint ν).const_mul (c ν))]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    rw [hc ξ hξ, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [e]
  exact Finset.sum_eq_zero fun ν _ => by rw [hz ν, mul_zero]

/-! ### Truncations of the moment functions -/

lemma contDiffOn_oppMom_infty (s l i : ℕ) : ContDiffOn ℝ ∞ (oppMom s l i) (Ioi 0) := by
  unfold oppMom
  refine (contDiffOn_phiN_infty l s i).div
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2))).contDiffOn fun x _ => ?_
  positivity

/-- The truncated moment function `m_i η_n / π`. -/
def truncFunO (s l i n : ℕ) (ξ : ℝ) : ℂ :=
  ((oppMom s l i ξ * (cutoffBump n : ℝ → ℝ) ξ / Real.pi : ℝ) : ℂ)

lemma tsupport_truncFunO (s l i n : ℕ) :
    tsupport (truncFunO s l i n) ⊆ tsupport (cutoffBump n : ℝ → ℝ) :=
  closure_mono fun ξ hξ => by
    rw [Function.mem_support] at hξ ⊢
    intro h0
    exact hξ (by simp [truncFunO, h0])

lemma contDiff_truncFunO (s l i n : ℕ) : ContDiff ℝ ∞ (truncFunO s l i n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (cutoffBump n : ℝ → ℝ)
  · have hx0 : 0 < x := tsupport_cutoffBump n hx
    have hφ : ContDiffAt ℝ ∞ (oppMom s l i) x :=
      (contDiffOn_oppMom_infty s l i).contDiffAt (Ioi_mem_nhds hx0)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hφ.mul ((cutoffBump n).contDiff (n := ⊤)).contDiffAt).div_const _)
  · have h0 : truncFunO s l i n =ᶠ[𝓝 x] fun _ => 0 := by
      have := (notMem_tsupport_iff_eventuallyEq.1 hx)
      filter_upwards [this] with y hy
      simp only [Pi.zero_apply] at hy
      simp [truncFunO, hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The truncated moment function as a test function of `(0, ∞)`. -/
def truncTO (s l i n : ℕ) : testPos :=
  ⟨⟨truncFunO s l i n, contDiff_truncFunO s l i n,
    ((cutoffBump n).hasCompactSupport).mono'
      ((subset_tsupport _).trans (tsupport_truncFunO s l i n))⟩,
    (tsupport_truncFunO s l i n).trans (tsupport_cutoffBump n)⟩

/-- **The truncations converge to the moment vector in `L²(0, ∞)`.** -/
theorem tendsto_srcL_truncTO (s l : ℕ) (i : DiscIdx l s) :
    Tendsto (fun n => srcL (truncTO s l i.1 n)) atTop (𝓝 (momVec s l i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmem := memLp_momSrc s l i.1 i.2 i.1.2
  have hsq : Tendsto (fun n => ‖srcL (truncTO s l i.1 n) - momVec s l i‖ ^ 2) atTop (𝓝 0) := by
    have he : ∀ n, ‖srcL (truncTO s l i.1 n) - momVec s l i‖ ^ 2 = ∫ ξ in Ioi (0 : ℝ),
        ‖momSrc s l i.1 ξ * (((cutoffBump n : ℝ → ℝ) ξ - 1 : ℝ) : ℂ)‖ ^ 2 := by
      intro n
      rw [norm_sq_Lp_two_eq']
      refine integral_congr_ae ?_
      have h1 := Lp.coeFn_sub (srcL (truncTO s l i.1 n)) (momVec s l i)
      have h2 : (srcL (truncTO s l i.1 n) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          srcFun (truncTO s l i.1 n).1 := MemLp.coeFn_toLp (memLp_srcFun _)
      have h3 : (momVec s l i : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] momSrc s l i.1 :=
        MemLp.coeFn_toLp hmem
      filter_upwards [h1, h2, h3] with ξ e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]
      congr 2
      show srcFun (truncFunO s l i.1 n) ξ - momSrc s l i.1 ξ = _
      simp only [srcFun, truncFunO, momSrc_eq_ofReal]
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      push_cast
      field_simp
    simp_rw [he]
    have hint : Integrable (fun ξ => ‖momSrc s l i.1 ξ‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
      hmem.integrable_norm_pow two_ne_zero
    have hlim := tendsto_integral_of_dominated_convergence (fun ξ => ‖momSrc s l i.1 ξ‖ ^ 2)
      (F := fun (n : ℕ) ξ => ‖momSrc s l i.1 ξ * (((cutoffBump n : ℝ → ℝ) ξ - 1 : ℝ) : ℂ)‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun n => ((hmem.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        (((cutoffBump n).contDiff (n := 0)).continuous.sub
          continuous_const)).aestronglyMeasurable).norm.pow 2))
      hint (fun n => Eventually.of_forall fun ξ => ?_) ?_
    · simpa using hlim
    · have h0 : 0 ≤ (cutoffBump n : ℝ → ℝ) ξ := (cutoffBump n).nonneg
      have h1 : (cutoffBump n : ℝ → ℝ) ξ ≤ 1 := (cutoffBump n).le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      have : |(cutoffBump n : ℝ → ℝ) ξ - 1| ^ 2 ≤ 1 := by
        rw [sq_abs]; nlinarith
      nlinarith [sq_nonneg ‖momSrc s l i.1 ξ‖]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoffBump_eq_one hξ] with n hn
      simp [hn]
  have := hsq.sqrt
  simp only [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **The pairings of the truncations tend to `0`**, by the orthogonality of the moment function to the coefficient. -/
theorem tendsto_pairO_truncFunO (t : ℝ) (s l : ℕ) (i : DiscIdx l s) :
    Tendsto (fun n => pairO 1 t (l : ℤ) (s : ℤ) (truncFunO s l i.1 n)) atTop (𝓝 0) := by
  have hint := integrableOn_oppMom_mul_conj t s l i
  have hz := integral_oppMom_mul_conj_mcoefO_eq_zero t s l i
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := (atTop : Filter ℕ))
    (F := fun n x => truncFunO s l i.1 n x * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) x) *
      (Real.sinh x : ℂ))
    (f := fun x => ((oppMom s l i.1 x : ℝ) : ℂ) * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) x) *
      (Real.sinh x : ℂ) / (Real.pi : ℂ))
    (fun x => ‖((oppMom s l i.1 x : ℝ) : ℂ) * (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) x) *
      (Real.sinh x : ℂ)‖)
    (Eventually.of_forall fun n => (((contDiff_truncFunO s l i.1 n).continuous.mul
      (Complex.continuous_conj.comp (continuous_mcoefO 1 t (l : ℤ) (s : ℤ)))).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hint.norm ?_
  · unfold pairO
    rw [show (0 : ℂ) = ∫ x in Ioi 0, ((oppMom s l i.1 x : ℝ) : ℂ) *
        (starRingEnd ℂ) (mcoefO 1 t (l : ℤ) (s : ℤ) x) * (Real.sinh x : ℂ) / (Real.pi : ℂ) by
      rw [integral_div, hz, zero_div]]
    exact hlim
  · have h0 : 0 ≤ (cutoffBump n : ℝ → ℝ) x := (cutoffBump n).nonneg
    have h1 : (cutoffBump n : ℝ → ℝ) x ≤ 1 := (cutoffBump n).le_one
    simp only [truncFunO, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg h0, abs_of_pos Real.pi_pos]
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hk : (cutoffBump n : ℝ → ℝ) x / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (h1.trans hπ)
    have e : |oppMom s l i.1 x| * (cutoffBump n : ℝ → ℝ) x / Real.pi =
        |oppMom s l i.1 x| * ((cutoffBump n : ℝ → ℝ) x / Real.pi) := by ring
    rw [e]
    have hk0 : 0 ≤ (cutoffBump n : ℝ → ℝ) x / Real.pi := div_nonneg h0 Real.pi_pos.le
    gcongr
    calc |oppMom s l i.1 x| * ((cutoffBump n : ℝ → ℝ) x / Real.pi) ≤ |oppMom s l i.1 x| * 1 := by
          gcongr
      _ = _ := mul_one _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoffBump_eq_one hx] with n hn
    simp only [truncFunO, hn, mul_one]
    push_cast
    ring

end Lightlike.Lorentz.SL2ROddPlancherel
