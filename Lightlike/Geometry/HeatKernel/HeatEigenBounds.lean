import Mathlib
import Lightlike.Geometry.HeatKernel.SolOpSmooth
import Lightlike.Geometry.HeatKernel.HeatEigenfunction

/-!
# Bounds for the eigenfunctions of the heat semigroup

Let `b` be a unit vector with `P_t b = e^{-tλ} b` for `t ∈ (0, 1)`, and let `φ` be a continuous representative of `b`.
- The real and imaginary parts of `φ` solve `S_t u = e^{-tλ} u` (`Lightlike.ParametrixAtlas.solOp_eigen_of_heatOp`).
- They are `C^∞`, with chart `C^ℓ` bounds `C e^{sλ}` for any `s ∈ (0, 1)`, where `C` does not depend on the eigenvector
  (`Lightlike.ParametrixAtlas.eigen_isCBound`). This uses `u = e^{sλ} S_s u` and the chart bounds of `S_s`
  (`ParametrixAtlas.solOp_isCBound`).
- `∫ |Re φ|, ∫ |Im φ| ≤ (vol_g(M) + 1)/2` (`Lightlike.ParametrixAtlas.integral_abs_re_le`), since `∫ |φ|² = ‖b‖² = 1`.

These are the bounds behind the termwise differentiation of the eigenfunction expansion of the heat kernel.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel).
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- The real and imaginary parts of a continuous representative of a heat eigenvector are eigenfunctions of the
solution operators. -/
theorem solOp_eigen_of_heatOp (hN : (n : ℝ) / 2 + 2 ≤ N)
    {b : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} {lam : ℝ}
    (hPt : ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t b = ((Real.exp (-t * lam) : ℝ) : ℂ) • b) {φ : C(M, ℂ)}
    (hbφ : (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, A.solOp t (fun y => (φ y).re) x = Real.exp (-t * lam) * (φ x).re ∧
      A.solOp t (fun y => (φ y).im) x = Real.exp (-t * lam) * (φ x).im := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have hkt : ∀ t ∈ Ioo (0 : ℝ) 1, OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure
      (A.heatKerC t) b = ((Real.exp (-t * lam) : ℝ) : ℂ) • φ := by
    intro t ht
    have h1 : (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ
        (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b) : M → ℂ)
        =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] fun x => ((Real.exp (-t * lam) : ℝ) : ℂ) * φ x := by
      have e : ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ
          (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b) =
          ((Real.exp (-t * lam) : ℝ) : ℂ) • b := hPt t ht
      rw [e]
      filter_upwards [Lp.coeFn_smul (((Real.exp (-t * lam) : ℝ) : ℂ)) b, hbφ] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]
    have h2 := (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
      (𝕜 := ℂ) (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b)).symm.trans h1
    ext x
    have := congr_fun ((Continuous.ae_eq_iff_eq (NondegMetric.ofRiemannian hR).volumeMeasure
      (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b).continuous
      (continuous_const.mul φ.continuous)).1 h2) x
    rw [this, ContinuousMap.smul_apply, smul_eq_mul]
    rfl
  intro t ht x
  have hri := A.re_im_kernelToC hN ⟨ht.1, ht.2.le⟩ φ.continuous hbφ x
  have hr1 := hri.1
  have hr2 := hri.2
  rw [hkt t ht, ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at hr1
  rw [hkt t ht, ContinuousMap.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] at hr2
  exact ⟨hr1.symm, hr2.symm⟩

/-- **Chart bounds of the heat eigenfunctions**: for an atlas of order `N ≥ n/2 + ℓ + 2` and `s ∈ (0, 1)`, a continuous
`u` with `S_s u = e^{-sλ} u` is `C^ℓ` with chart bounds `C e^{sλ} ∫ |u|`, `C` independent of `u` and `λ`. -/
theorem eigen_isCBound (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ + 2 ≤ N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (u : M → ℝ), Continuous u → (∀ x, A.solOp s u x = Real.exp (-s * lam) * u x) →
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ u ∧
      A.IsCBound ℓ u (C * Real.exp (s * lam) * ∫ y, |u y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure) := by
  obtain ⟨C, hC0, hC⟩ := A.solOp_isCBound ℓ hN hs
  refine ⟨C, hC0, fun lam u hu hS => ?_⟩
  obtain ⟨hSs, hSb⟩ := hC u hu
  have hE : 0 < Real.exp (s * lam) := Real.exp_pos _
  have hu_eq : u = fun x => Real.exp (s * lam) * A.solOp s u x := funext fun x => by
    rw [hS x, ← mul_assoc, ← Real.exp_add, show s * lam + -s * lam = 0 by ring, Real.exp_zero, one_mul]
  refine ⟨hu_eq ▸ contMDiff_const.mul hSs, fun i m hm p hp => ?_⟩
  have hcd : ContDiffAt ℝ m (A.solOp s u ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p := by
    have hpt : p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target := A.mem_target_of_lt i (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
    exact ((contDiffOn_comp_chart_symm (k := ℓ) hSs (A.z i)).contDiffAt
      ((isOpen_extChartAt_target (A.z i)).mem_nhds hpt)).of_le (by exact_mod_cast hm)
  have hfun : u ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm =
      Real.exp (s * lam) • (A.solOp s u ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) := by
    conv_lhs => rw [hu_eq]
    rfl
  rw [hfun, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_eq_abs, abs_of_pos hE]
  calc Real.exp (s * lam) * ‖iteratedFDeriv ℝ m (A.solOp s u ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p‖
      ≤ Real.exp (s * lam) * (C * ∫ y, |u y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure) :=
        mul_le_mul_of_nonneg_left (hSb i m hm p hp) hE.le
    _ = C * Real.exp (s * lam) * ∫ y, |u y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by ring

/-- **`∫ |Re φ| ≤ (vol + 1)/2`** for a continuous representative `φ` of a unit vector of `L²`; the same for `Im φ`. -/
theorem integral_abs_re_le {b : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} (hb : ‖b‖ = 1)
    {φ : C(M, ℂ)} (hbφ : (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ) :
    (∫ y, |(φ y).re| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤
      ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2) ∧
    ∫ y, |(φ y).im| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤
      ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2 := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F (NondegMetric.ofRiemannian hR).volumeMeasure := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hnorm : ∫ y, ‖φ y‖ ^ 2 ∂(NondegMetric.ofRiemannian hR).volumeMeasure = 1 := by
    have h1 : RCLike.re (inner ℂ b b) = 1 := by rw [inner_self_eq_norm_sq, hb, one_pow]
    rw [MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner b b)] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hbφ] with y hy
    rw [inner_self_eq_norm_sq, hy]
  have hb2 : ∀ r : ℝ, |r| ≤ (1 + r ^ 2) / 2 := fun r => by nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  have hn2 : Continuous fun y => ‖φ y‖ ^ 2 := (φ.continuous.norm).pow 2
  have key : ∀ {g : M → ℝ}, Continuous g → (∀ y, g y ^ 2 ≤ ‖φ y‖ ^ 2) →
      ∫ y, |g y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤
        ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2 := fun {g} hg hgφ => by
    calc ∫ y, |g y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure
        ≤ ∫ y, (1 + ‖φ y‖ ^ 2) / 2 ∂(NondegMetric.ofRiemannian hR).volumeMeasure :=
          integral_mono (hcpt hg.abs) (hcpt ((continuous_const.add hn2).div_const 2)) fun y =>
            (hb2 (g y)).trans (by linarith [hgφ y])
      _ = ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2 := by
          rw [integral_div, integral_add (integrable_const _) (hcpt hn2), hnorm, integral_const, smul_eq_mul,
            mul_one]
  refine ⟨key (Complex.continuous_re.comp φ.continuous) fun y => ?_,
    key (Complex.continuous_im.comp φ.continuous) fun y => ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (φ y).im]
  · rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (φ y).re]

end ParametrixAtlas

end Lightlike
