import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigenBounds

/-!
# The eigenfunction expansion of the heat kernel

Let `(b_i)` be a countable Hilbert basis of `L²(M, vol_g)` with `P_t b_i = e^{-tλ_i} b_i` for `t ∈ (0, 1)`, continuous
representatives `φ_i`, and `∑_i e^{-tλ_i} < ∞` for `t ∈ (0, 1)` (`Lightlike.ParametrixAtlas.exists_heat_eigenbasis`).
Then for `t ∈ (0, 1)` and all `x, y`
`K(t, x, y) = ∑_i e^{-tλ_i} (Re φ_i(x) Re φ_i(y) + Im φ_i(x) Im φ_i(y))`
(`Lightlike.ParametrixAtlas.leviKernel_hasSum`), the real form of `∑_i e^{-tλ_i} conj φ_i(x) φ_i(y)`.

## Proof

- Sup bounds: `‖φ_i‖_∞ ≤ B e^{sλ_i}` (`Lightlike.ParametrixAtlas.eigen_sup_bound`, from `eigen_isCBound` at order `0`
  and `∫ |Re φ_i| ≤ (vol + 1)/2`). With `s = t/4`, the series `G(y) = ∑_i e^{-tλ_i} conj φ_i(x) φ_i(y)` is dominated by
  `B² e^{-(t/2)λ_i}`, so it is summable and continuous in `y`.
- Coefficients: `∫ conj φ_j G = e^{-tλ_j} conj φ_j(x)` by dominated convergence and orthonormality. Since `K` is real
  and `P_t b_j = e^{-tλ_j} b_j`, the same holds for `∫ conj φ_j K(t, x, ·)`.
- So `G` and `K(t, x, ·)` have the same coefficients in the Hilbert basis. Hence they agree almost everywhere, and,
  both being continuous, everywhere.

## References

* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256 (the expansion `K = Σ e^{-tλ} φ φ`).
* A. Gheondea, *Mercer's theorem* (arXiv:2512.06475), Theorem 4.16.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

/-- An index type with a real family whose sublevel sets are finite is countable. -/
theorem countable_of_finite_sublevel {ι : Type*} (lam : ι → ℝ) (hfin : ∀ c : ℝ, {i | lam i ≤ c}.Finite) :
    Countable ι := by
  have h : (univ : Set ι) = ⋃ k : ℕ, {i | lam i ≤ k} := by
    ext i; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact exists_nat_ge (lam i)
  exact Set.countable_univ_iff.1 (h ▸ countable_iUnion fun k => (hfin k).countable)

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- The continuous representative of `P_t b` for a heat eigenvector `b`. -/
theorem kernelToC_heatKerC_eigen {b : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} {lam : ℝ}
    (hPt : ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t b = ((Real.exp (-t * lam) : ℝ) : ℂ) • b) {φ : C(M, ℂ)}
    (hbφ : (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ) :
    have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
    ∀ t ∈ Ioo (0 : ℝ) 1, OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure
      (A.heatKerC t) b = ((Real.exp (-t * lam) : ℝ) : ℂ) • φ := by
  intro _ t ht
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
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

/-- **Sup bounds of the heat eigenfunctions**: `‖φ‖_∞ ≤ B e^{sλ}` for every unit heat eigenvector, `B` independent of
it. -/
theorem eigen_sup_bound (hN : (n : ℝ) / 2 + 2 ≤ N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure) (lam : ℝ) (φ : C(M, ℂ)),
      ‖b‖ = 1 → (∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t b = ((Real.exp (-t * lam) : ℝ) : ℂ) • b) →
      (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ → ∀ z, ‖φ z‖ ≤ B * Real.exp (s * lam) := by
  obtain ⟨C, hC0, hC⟩ := A.eigen_isCBound 0 (by simpa using hN) hs
  set V := ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨2 * (C * V), by positivity, fun b lam φ hb hPt hbφ z => ?_⟩
  have hS := A.solOp_eigen_of_heatOp hN hPt hbφ
  obtain ⟨hre, him⟩ := integral_abs_re_le hb hbφ
  obtain ⟨i, hzi, hzb⟩ := A.exists_mem_ball z
  have hE : 0 < Real.exp (s * lam) := Real.exp_pos _
  have hpt : ∀ u : M → ℝ, Continuous u → (∀ x, A.solOp s u x = Real.exp (-s * lam) * u x) →
      ∫ y, |u y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤ V → |u z| ≤ C * V * Real.exp (s * lam) :=
    fun u hu hSu hIu => by
      have h := (hC lam u hu hSu).2 i 0 le_rfl _ (ball_subset_closedBall hzb)
      rw [norm_iteratedFDeriv_zero, Function.comp_apply,
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).left_inv hzi, Real.norm_eq_abs] at h
      refine h.trans ?_
      calc C * Real.exp (s * lam) * ∫ y, |u y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure
          ≤ C * Real.exp (s * lam) * V := mul_le_mul_of_nonneg_left hIu (by positivity)
        _ = C * V * Real.exp (s * lam) := by ring
  have h1 := hpt _ (Complex.continuous_re.comp φ.continuous) (fun x => (hS s hs x).1) hre
  have h2 := hpt _ (Complex.continuous_im.comp φ.continuous) (fun x => (hS s hs x).2) him
  have h1' : |(φ z).re| ≤ C * V * Real.exp (s * lam) := h1
  have h2' : |(φ z).im| ≤ C * V * Real.exp (s * lam) := h2
  calc ‖φ z‖ ≤ |(φ z).re| + |(φ z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * (C * V) * Real.exp (s * lam) := by linarith

/-- **The eigenfunction expansion of the Levi kernel**: for `t ∈ (0, 1)`,
`K(t, x, y) = ∑_i e^{-tλ_i} (Re φ_i(x) Re φ_i(y) + Im φ_i(x) Im φ_i(y))`. -/
theorem leviKernel_hasSum (hN : (n : ℝ) / 2 + 2 ≤ N) {ι : Type} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (lam : ι → ℝ)
    (hPt : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t (b i) = ((Real.exp (-t * lam i) : ℝ) : ℂ) • b i)
    (φ : ι → C(M, ℂ)) (hbφ : ∀ i, (b i : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ i)
    (hsum : ∀ t ∈ Ioo (0 : ℝ) 1, Summable fun i => Real.exp (-t * lam i)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, HasSum (fun i => Real.exp (-t * lam i) *
      ((φ i x).re * (φ i y).re + (φ i x).im * (φ i y).im)) (A.leviKernel t x y) := by
  classical
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  intro t ht x
  have ht4 : t / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨B, hB0, hB⟩ := A.eigen_sup_bound hN ht4
  have hφB : ∀ i z, ‖φ i z‖ ≤ B * Real.exp (t / 4 * lam i) := fun i =>
    hB (b i) (lam i) (φ i) (b.orthonormal.1 i) (hPt i) (hbφ i)
  -- the coefficients and the series
  set c : ι → ℂ := fun i => ((Real.exp (-t * lam i) : ℝ) : ℂ) * starRingEnd ℂ (φ i x) with hc
  set v : ι → ℝ := fun i => B ^ 2 * Real.exp (-(t / 2) * lam i) with hv
  have hvs : Summable v := (hsum _ ht2).mul_left _
  have hterm : ∀ i y, ‖c i * φ i y‖ ≤ v i := fun i y => by
    rw [norm_mul, hc, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have e : Real.exp (-t * lam i) * (B * Real.exp (t / 4 * lam i)) * (B * Real.exp (t / 4 * lam i)) = v i := by
      show _ = B ^ 2 * Real.exp (-(t / 2) * lam i)
      have : Real.exp (-t * lam i) * Real.exp (t / 4 * lam i) * Real.exp (t / 4 * lam i) =
          Real.exp (-(t / 2) * lam i) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [← this]; ring
    rw [← e]
    gcongr
    · exact hφB i x
    · exact hφB i y
  set G : M → ℂ := fun y => ∑' i, c i * φ i y with hG
  have hGs : ∀ y, HasSum (fun i => c i * φ i y) (G y) := fun y =>
    (Summable.of_norm_bounded hvs fun i => hterm i y).hasSum
  have hGc : Continuous G := continuous_tsum (fun i => continuous_const.mul (φ i).continuous) hvs hterm
  -- the kernel row as a continuous function
  set Kx : C(M, ℂ) := ⟨fun y => (A.leviKernel t x y : ℂ),
    Complex.continuous_ofReal.comp (A.continuous_leviKernel_snd (hN := hN) ht1 x)⟩ with hKx
  set Gc : C(M, ℂ) := ⟨G, hGc⟩ with hGcdef
  have hinner : ∀ (j : ι) (F : C(M, ℂ)),
      inner ℂ (b j) (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ F) = ∫ y, starRingEnd ℂ (φ j y) * F y ∂(NondegMetric.ofRiemannian hR).volumeMeasure := fun j F => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hbφ j, ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure) (𝕜 := ℂ) F] with y hy hy'
    rw [RCLike.inner_apply, hy, hy', mul_comm]
  have hcpt : ∀ {F : M → ℂ}, Continuous F → Integrable F (NondegMetric.ofRiemannian hR).volumeMeasure := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  -- the coefficients of `K(t, x, ·)`
  have hcoefK : ∀ j, inner ℂ (b j) (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Kx) = c j := fun j => by
    rw [hinner]
    have hk := congrArg (fun F : C(M, ℂ) => F x) (A.kernelToC_heatKerC_eigen (hPt j) (hbφ j) t ht)
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at hk
    rw [OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf] at hk
    have hk' : ∫ y, A.heatKerC t (x, y) * (b j) y ∂(NondegMetric.ofRiemannian hR).volumeMeasure = ∫ y, (A.leviKernel t x y : ℂ) * φ j y ∂(NondegMetric.ofRiemannian hR).volumeMeasure :=
      integral_congr_ae (by filter_upwards [hbφ j] with y hy; rw [A.heatKerC_apply hN ht1, hy])
    rw [hk'] at hk
    have : ∫ y, starRingEnd ℂ (φ j y) * Kx y ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
        starRingEnd ℂ (∫ y, (A.leviKernel t x y : ℂ) * φ j y ∂(NondegMetric.ofRiemannian hR).volumeMeasure) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hKx, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal]
      ring
    rw [this, hk, map_mul, Complex.conj_ofReal, hc]
  -- the coefficients of `G`
  have hcoefG : ∀ j, inner ℂ (b j) (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Gc) = c j := fun j => by
    rw [hinner]
    have hb2 : ∀ y, ‖starRingEnd ℂ (φ j y)‖ ≤ B * Real.exp (t / 4 * lam j) := fun y => by
      rw [Complex.norm_conj]; exact hφB j y
    have hs := hasSum_integral_of_dominated_convergence (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
      (F := fun i y => starRingEnd ℂ (φ j y) * (c i * φ i y)) (f := fun y => starRingEnd ℂ (φ j y) * G y)
      (fun i _ => (B * Real.exp (t / 4 * lam j)) * v i)
      (fun i => (hcpt ((Complex.continuous_conj.comp (φ j).continuous).mul
        (continuous_const.mul (φ i).continuous))).aestronglyMeasurable)
      (fun i => Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul (hb2 y) (hterm i y) (norm_nonneg _) (by positivity))
      (Eventually.of_forall fun _ => hvs.mul_left _) (integrable_const _)
      (Eventually.of_forall fun y => (hGs y).mul_left _)
    have hval : ∀ i, ∫ y, starRingEnd ℂ (φ j y) * (c i * φ i y) ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
        if i = j then c j else 0 := fun i => by
      have h1 : ∫ y, starRingEnd ℂ (φ j y) * (c i * φ i y) ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
          c i * inner ℂ (b j) (b i) := by
        rw [MeasureTheory.L2.inner_def, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hbφ j, hbφ i] with y hy hy'
        rw [RCLike.inner_apply, hy, hy']; ring
      rw [h1, orthonormal_iff_ite.1 b.orthonormal j i]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hval] at hs
    have := hs.unique (hasSum_ite_eq j (c j))
    exact this
  -- `G = K(t, x, ·)`
  have hEq : ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Gc = ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Kx := by
    rw [← sub_eq_zero]
    have hs := b.hasSum_repr (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Gc - ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ Kx)
    simp only [HilbertBasis.repr_apply_apply, inner_sub_right, hcoefG, hcoefK, sub_self, zero_smul] at hs
    exact (hasSum_zero.unique hs).symm
  have hGK : G = fun y => (A.leviKernel t x y : ℂ) := by
    have h1 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
      (𝕜 := ℂ) Gc
    have h2 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
      (𝕜 := ℂ) Kx
    rw [hEq] at h1
    exact (Continuous.ae_eq_iff_eq _ hGc Kx.continuous).1 (h1.symm.trans h2)
  intro y
  have hre := (Complex.reCLM.hasSum (hGs y))
  rw [congr_fun hGK y] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun i => ?_
  simp only [hc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

end ParametrixAtlas

end Lightlike
