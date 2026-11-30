import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddTrans
import Lightlike.Lorentz.SL2RPlancherel.PrincipalBlockFull

/-!
# The same-sign odd blocks are the principal-series transform

For the same-sign odd block `(1/2 + j, 1/2 + k)` the Plancherel isometry `sameBlockIso j k` of `L²(0, ∞)` is the transform
`transSameO j k` on every test function (`sameBlockIso_srcL`: every test function is the profile of a generator), and, by the
cut-offs near `ξ = 0`, on the source `π √sinh g` of every smooth compactly supported `g`, the `K × K` components included,
which need not vanish near `K` (`sameBlockIso_srcFun`).  Hence
`‖sameBlockIso (π √sinh g)‖² = ∫_{(0,∞)} ρ coth(πρ) |⟪g, Φ^{2ρ}_{-1-k, j}⟫|² dρ` (`norm_sq_sameBlockIso_srcFun`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- The transform of the same-sign odd block `(1/2 + j, 1/2 + k)`. -/
def transSameO (j k : ℕ) (χ : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  transO (sameConstO j k) (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) (-1 - (k : ℤ)) (j : ℤ) χ ρ

/-- **On test functions the same-sign block isometry is the transform.** -/
theorem sameBlockIso_srcL (j k : ℕ) (K : testPos) :
    (sameBlockIso j k (srcL K) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] transSameO j k K.1 := by
  obtain ⟨G, hG, hGeq⟩ := exists_sameProf_eq j k (H := (K.1 : ℝ → ℂ)) K.1.2.1 K.1.2.2 K.2
  have hsrc : srcL K = blockE (good_sameProf k j) ⟨G, hG.1, hG.2⟩ := by
    refine MemLp.toLp_congr (memLp_srcFun K.1) (memLp_blockSrc (good_sameProf k j) hG) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    show srcFun K.1 ξ = blockSrc (fun G => sameProf G j k) G ξ
    rw [srcFun, blockSrc, hGeq ξ hξ]
  have hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ ρ ^ 2 * Wn j ρ * Wn k ρ := fun ρ _ => by
    have := Wn_pos j ρ; have := Wn_pos k ρ; positivity
  have happ : sameBlockIso j k (blockE (good_sameProf k j) ⟨G, hG.1, hG.2⟩) =
      blockF (continuous_sameWeight j k) hW0 (sameClaim_all j k) ⟨G, hG.1, hG.2⟩ :=
    blockL2_apply (good_sameProf k j) (continuous_sameWeight j k) hW0 (sameClaim_all j k)
      (denseRange_sameBlockE j k) ⟨G, hG.1, hG.2⟩
  rw [hsrc, happ]
  filter_upwards [MemLp.coeFn_toLp (memLp_blockTgt (continuous_sameWeight j k) hW0 (sameClaim_all j k) hG),
    ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
  have hρ0' : (0 : ℝ) < ρ := hρ0
  have hρ' : ((blockF (continuous_sameWeight j k) hW0 (sameClaim_all j k) ⟨G, hG.1, hG.2⟩ :
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℂ) ρ =
      blockTgt (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) G ρ := hρ
  rw [hρ']
  unfold transSameO
  rw [transO_congr (sameConstO j k) (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) (-1 - (k : ℤ)) (j : ℤ)
    (fun ξ hξ => (hGeq ξ hξ).symm)]
  exact (transO_eq_blockTgt (P := fun G => sameProf G j k) (fun ν => pairO_sameProf_explicit hG j k ν)
    (sameConstO_ne_zero j k hρ0'.ne')).symm

lemma integrableOn_pairO (ν : ℝ) (m n : ℤ) {χ : ℝ → ℂ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    IntegrableOn (fun x => χ x * (starRingEnd ℂ) (mcoefO 1 ν m n x) * (Real.sinh x : ℂ)) (Ioi 0) :=
  (((hχ.mul (Complex.continuous_conj.comp (continuous_mcoefO 1 ν m n))).mul
    (Complex.continuous_ofReal.comp Real.continuous_sinh)).integrable_of_hasCompactSupport
    (hc.mul_right.mul_right)).integrableOn

/-- The pairings of the cut-offs converge. -/
theorem tendsto_pairO_cutNearZero (ν : ℝ) (m n : ℤ) {g : ℝ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Tendsto (fun N => pairO 1 ν m n (cutNearZero g N)) atTop (𝓝 (pairO 1 ν m n g)) := by
  unfold pairO
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x * (starRingEnd ℂ) (mcoefO 1 ν m n x) * (Real.sinh x : ℂ)‖)
    (Eventually.of_forall fun N => (((hg.mul (Complex.continuous_ofReal.comp
      ((cutoffBump N).contDiff (n := 0)).continuous)).mul
      (Complex.continuous_conj.comp (continuous_mcoefO 1 ν m n))).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)).aestronglyMeasurable)
    (Eventually.of_forall fun N => Eventually.of_forall fun x => ?_)
    (integrableOn_pairO ν m n hg hc).norm ?_
  · have h0 : 0 ≤ (cutoffBump N : ℝ → ℝ) x := (cutoffBump N).nonneg
    have h1 : (cutoffBump N : ℝ → ℝ) x ≤ 1 := (cutoffBump N).le_one
    simp only [cutNearZero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    have := norm_nonneg (g x)
    have := norm_nonneg ((starRingEnd ℂ) (mcoefO 1 ν m n x))
    have := abs_nonneg (Real.sinh x)
    calc ‖g x‖ * (cutoffBump N : ℝ → ℝ) x * ‖(starRingEnd ℂ) (mcoefO 1 ν m n x)‖ * |Real.sinh x|
        ≤ ‖g x‖ * 1 * ‖(starRingEnd ℂ) (mcoefO 1 ν m n x)‖ * |Real.sinh x| := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoffBump_eq_one hx] with N hN
    simp [cutNearZero, hN]

/-- **The same-sign block isometry is the transform on every smooth compactly supported source**, the `K × K` components of
a smooth compactly supported function on `SL(2,ℝ)` included. -/
theorem sameBlockIso_srcFun (j k : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (sameBlockIso j k ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g)) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] transSameO j k g := by
  refine ae_eq_of_cut (sameBlockIso j k).toContinuousLinearMap hg hc
    (fun N => transSameO j k (cutNearZero g N)) _ (fun N => ?_) (fun ρ _ => ?_)
  · exact sameBlockIso_srcL j k (cutNearZeroT hg N)
  · unfold transSameO transO
    exact (tendsto_pairO_cutNearZero (2 * ρ) (-1 - (k : ℤ)) (j : ℤ) hg.continuous hc).const_mul _

/-- `‖transO χ ρ‖ = √(ρ coth(πρ)) ‖⟪χ, Φ^{2ρ}⟫‖` for `ρ > 0`, when `‖c(2ρ)‖² = W(ρ) > 0`. -/
theorem norm_transO (c : ℝ → ℂ) (W : ℝ → ℝ) (m n : ℤ) (χ : ℝ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ‖c (2 * ρ)‖ ^ 2 = W ρ) (hW : 0 < W ρ) :
    ‖transO c W m n χ ρ‖ = Real.sqrt (rhoCothR ρ) * ‖pairO 1 (2 * ρ) m n χ‖ := by
  have hr := rhoCothR_nonneg hρ
  have hnC : ‖c (2 * ρ)‖ = Real.sqrt (W ρ) := by rw [← hc, Real.sqrt_sq (norm_nonneg _)]
  rw [transO, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hnC,
    Real.sqrt_mul hr, mul_div_assoc, div_self (Real.sqrt_pos.2 hW).ne', mul_one]

/-- **The Plancherel identity of a same-sign odd block for every smooth compactly supported source**:
`‖sameBlockIso (π √sinh g)‖² = ∫_{(0,∞)} ρ coth(πρ) |⟪g, Φ^{2ρ}_{-1-k, j}⟫|² dρ`. -/
theorem norm_sq_sameBlockIso_srcFun (j k : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ‖sameBlockIso j k ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g))‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * ‖pairO 1 (2 * ρ) (-1 - (k : ℤ)) (j : ℤ) g‖ ^ 2 := by
  rw [norm_sq_Lp_two_eq']
  refine integral_congr_ae ?_
  filter_upwards [sameBlockIso_srcFun j k hg hc, ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
  have hρ0' : (0 : ℝ) < ρ := hρ0
  rw [hρ, transSameO, norm_transO _ _ _ _ _ hρ0' (norm_sq_sameConstO j k ρ)
    (by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity), mul_pow,
    Real.sq_sqrt (rhoCothR_nonneg hρ0')]

end Lightlike.Lorentz.SL2ROddPlancherel
