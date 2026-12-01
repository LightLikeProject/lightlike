import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigen

/-!
# Eigenfunctions of the Laplace–Beltrami operator from the heat operator

For a parametrix atlas of order `N ≥ n/2 + 2` on a compact Riemannian manifold:

* `Lightlike.ParametrixAtlas.heatOp_injective`: `P_{1/2}` is injective. If `P_{1/2} w = 0`, then
  `P_{2^{-k}} w = 0` for every `k`, because `‖P_{s/2} w‖² = ⟪w, P_s w⟫`. So `⟪w, g⟫ = lim ⟪w, P_{2^{-k}} g⟫ = 0`
  for continuous `g` (the delta property `ParametrixAtlas.leviKernel_delta`), and continuous functions are dense
  in `L²`.
* `Lightlike.ParametrixAtlas.heatOp_eigenfunction`: if `P_{1/2} b = μ b` and `b ≠ 0`, then `μ = e^{-λ/2}` with
  `λ ≥ 0`, and `P_t b = e^{-tλ} b` for `t ∈ (0, 1)`. Further, `b` has a continuous representative `φ` whose real
  and imaginary parts are `C²` eigenfunctions of the Laplace–Beltrami operator, `Δ φ = λ φ`. The eigenvalue
  equation comes from differentiating `S_t φ = e^{-tλ} φ` in `t` (`ParametrixAtlas.hasDerivAt_solOp`). The sign
  `λ ≥ 0` comes from Green's identity `∫ u Δu ≥ 0`.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel: heat equation and delta
  property).
* P. Garrett, *Compact operators* (notes 09b, 2020), §3 (the spectral theorem for compact self-adjoint operators).
-/

open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

omit [T2Space M] in
/-- **The Laplace–Beltrami operator is homogeneous** on `C²` functions. -/
theorem laplaceBeltrami_mul_const_ofRiemannian {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f) (c : ℝ)
    (x : M) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => f x' * c) x =
      (NondegMetric.ofRiemannian hR).laplaceBeltrami f x * c := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hg := (NondegMetric.ofRiemannian_isRiemMetric hR x).coord.toLightlike
  have hfc : ContDiffOn ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) (extChartAt 𝓘(ℝ, Fin n → ℝ) x).target := by
    have := (contMDiff_iff.1 hf).2 x (0 : ℝ)
    simpa [extChartAt_model_space_eq_id] using this
  unfold NondegMetric.laplaceBeltrami
  simp only [NondegMetric.laplaceCoord_eq_coordLaplacian]
  exact hg.coordLaplacian_mul_const hfc c ((extChartAt 𝓘(ℝ, Fin n → ℝ) x).map_source (mem_extChartAt_source x))

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- The real and imaginary parts of `P_t w`, for `w` with a continuous representative `φ`, are the solution
operators of the real and imaginary parts of `φ`. -/
theorem re_im_kernelToC (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {w : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} {φ : M → ℂ} (hφ : Continuous φ)
    (hw : (w : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ) (x : M) :
    have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
    (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) w x).re =
      A.solOp t (fun y => (φ y).re) x ∧
    (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) w x).im =
      A.solOp t (fun y => (φ y).im) x := by
  intro _
  have hK : Continuous fun y => A.leviKernel t x y := A.continuous_leviKernel_snd hN ht x
  have hcpt : ∀ {F : M → ℂ}, Continuous F → Integrable F (NondegMetric.ofRiemannian hR).volumeMeasure := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hI : Integrable (fun y => (A.leviKernel t x y : ℂ) * φ y) (NondegMetric.ofRiemannian hR).volumeMeasure :=
    hcpt ((Complex.continuous_ofReal.comp hK).mul hφ)
  have heq : OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) w x =
      ∫ y, (A.leviKernel t x y : ℂ) * φ y ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
    rw [OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf]
    refine integral_congr_ae ?_
    filter_upwards [hw] with y hy
    rw [A.heatKerC_apply hN ht, hy]
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [← RCLike.re_to_complex, ← integral_re hI]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  · rw [← RCLike.im_to_complex, ← integral_im hI]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul]

/-- **`P_{1/2}` is injective.** -/
theorem heatOp_injective (hN : (n : ℝ) / 2 + 2 ≤ N) {w : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure}
    (hw : A.heatOp (1 / 2) w = 0) : w = 0 := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have hk : ∀ k : ℕ, A.heatOp (1 / 2 ^ (k + 1)) w = 0 := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have hs : (1 : ℝ) / 2 ^ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)⟩
      have hs2 : (1 : ℝ) / 2 ^ (k + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [show (1 : ℝ) / 2 ^ (k + 1 + 1) = 1 / 2 ^ (k + 1) / 2 by ring]
      refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
      have h := A.heatOp_comp hN hs2.1 hs2.1 (by linarith [hs.2])
      rw [add_halves] at h
      rw [A.heatOp_symm hN hs2 w, ← ContinuousLinearMap.comp_apply, h, ih, inner_zero_right]
  have hperp : ∀ g : C(M, ℂ),
      inner ℂ w (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ g) = 0 := by
    intro g
    set T := ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ with hT
    set C := ‖w‖ * ‖T‖ with hC
    have hC0 : 0 ≤ C := by positivity
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
    rw [zero_add]
    set ε' := ε / (2 * (C + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨s₁, hs₁, h₁⟩ := A.leviKernel_delta hN (f := fun y => (g y).re)
      (Complex.continuous_re.comp g.continuous) ε' hε'0
    obtain ⟨s₂, hs₂, h₂⟩ := A.leviKernel_delta hN (f := fun y => (g y).im)
      (Complex.continuous_im.comp g.continuous) ε' hε'0
    obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (lt_min hs₁ hs₂) (by norm_num : (1 / 2 : ℝ) < 1)
    set s : ℝ := 1 / 2 ^ (k + 1) with hsdef
    have hs : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [hsdef, div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)⟩
    have hsm : s < min s₁ s₂ := by
      calc s = (1 / 2) ^ (k + 1) := by rw [hsdef, one_div_pow]
        _ ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        _ < _ := hk'
    have hzero : inner ℂ w (A.heatOp s (T g)) = 0 := by
      rw [← A.heatOp_symm hN hs, hk k, inner_zero_left]
    set h := g - OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC s) (T g)
      with hh
    have hTh : T h = T g - A.heatOp s (T g) := by rw [hh, map_sub]; rfl
    have hhb : ‖h‖ ≤ 2 * ε' := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      have hre := (A.re_im_kernelToC hN ⟨hs.1, hs.2.le⟩ (w := T g) g.continuous
        (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure) g) x)
      have e1 := h₁ s ⟨hs.1, lt_of_lt_of_le hsm (min_le_left _ _)⟩ x
      have e2 := h₂ s ⟨hs.1, lt_of_lt_of_le hsm (min_le_right _ _)⟩ x
      rw [hh, ContinuousMap.sub_apply]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hre.1, hre.2, abs_sub_comm, abs_sub_comm (g x).im]
      exact (add_le_add e1 e2).trans (by linarith)
    have hb : ‖inner ℂ w (T g)‖ ≤ C * (2 * ε') := by
      have : inner ℂ w (T g) = inner ℂ w (T h) := by rw [hTh, inner_sub_right, hzero, sub_zero]
      rw [this]
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖w‖ * ‖T h‖ ≤ ‖w‖ * (‖T‖ * ‖h‖) := by gcongr; exact T.le_opNorm h
        _ ≤ ‖w‖ * (‖T‖ * (2 * ε')) := by gcongr
        _ = C * (2 * ε') := by rw [hC]; ring
    refine hb.trans ?_
    rw [hε', show C * (2 * (ε / (2 * (C + 1)))) = ε * (C / (C + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  have hd := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (𝕜 := ℂ) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
    (α := M) (by norm_num)
  have hww : inner ℂ w w = 0 := hd.induction_on (p := fun v => inner ℂ w v = 0) w
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hperp
  exact inner_self_eq_zero.1 hww

/-- **A continuous real eigenfunction of the solution operators is a `C²` eigenfunction of the Laplacian**: if
`S_t u = e^{-tλ} u` for `t ∈ (0, 1)`, then `u` is `C²` and `Δ u = λ u`, and `λ < 0` forces `u = 0`. -/
theorem solOp_eigen_real (hN : (n : ℝ) / 2 + 2 ≤ N) {u : M → ℝ} (hu : Continuous u) {lam : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, A.solOp t u x = Real.exp (-t * lam) * u x) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 u ∧
      (∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami u x = lam * u x) ∧ (lam < 0 → u = 0) := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSu : A.solOp (1 / 2) u = fun x => u x * Real.exp (-(1 / 2) * lam) := funext fun x => by
    rw [h _ h12, mul_comm]
  have hu2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 u := by
    have hS := (A.solOp_heat hN hu h12).1
    have : u = fun x => A.solOp (1 / 2) u x * Real.exp ((1 / 2) * lam) := funext fun x => by
      rw [hSu]; simp only
      rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [this]; exact hS.mul contMDiff_const
  have hΔ : ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami u x = lam * u x := by
    intro x
    have h1 := A.hasDerivAt_solOp hN hu h12 x
    have h2 : HasDerivAt (fun t => Real.exp (-t * lam) * u x) (Real.exp (-(1 / 2) * lam) * (-1 * lam) * u x)
        (1 / 2) := (((hasDerivAt_id (1 / 2 : ℝ)).neg.mul_const lam).exp).mul_const (u x)
    have h3 : HasDerivAt (fun t => A.solOp t u x) (Real.exp (-(1 / 2) * lam) * (-1 * lam) * u x) (1 / 2) :=
      h2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds h12] with t ht
        exact h t ht x)
    have h4 := h1.unique h3
    rw [hSu, laplaceBeltrami_mul_const_ofRiemannian hu2] at h4
    have hE : 0 < Real.exp (-(1 / 2) * lam) := Real.exp_pos _
    have : (NondegMetric.ofRiemannian hR).laplaceBeltrami u x * Real.exp (-(1 / 2) * lam) =
        lam * u x * Real.exp (-(1 / 2) * lam) := by linarith
    exact mul_right_cancel₀ hE.ne' this
  refine ⟨hu2, hΔ, fun hlam => ?_⟩
  have hG := NondegMetric.ofRiemannian_integral_mul_laplaceBeltrami_self_nonneg hR hu2
  simp_rw [hΔ] at hG
  have hcpt : Integrable (fun x => u x ^ 2) (NondegMetric.ofRiemannian hR).volumeMeasure :=
    (hu.pow 2).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have heq : ∫ x, u x * (lam * u x) ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
      lam * ∫ x, u x ^ 2 ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext x; ring
  rw [heq] at hG
  have hI0 : 0 ≤ ∫ x, u x ^ 2 ∂(NondegMetric.ofRiemannian hR).volumeMeasure :=
    integral_nonneg fun x => sq_nonneg _
  have hI : ∫ x, u x ^ 2 ∂(NondegMetric.ofRiemannian hR).volumeMeasure = 0 := by nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) hcpt).1 hI
  have hu0 : (fun x => u x ^ 2) = 0 := (Continuous.ae_eq_iff_eq _ (hu.pow 2) continuous_const).1 hae
  funext x
  have := congr_fun hu0 x
  simpa using this

/-- **Eigenvectors of `P_{1/2}` are eigenfunctions of the Laplacian**: if `P_{1/2} b = μ b` and `b ≠ 0`, then
`μ = e^{-λ/2}` with `λ ≥ 0`, `P_t b = e^{-tλ} b` for `t ∈ (0, 1)`, and `b` has a continuous representative `φ`
whose real and imaginary parts are `C²` with `Δ φ = λ φ`. -/
theorem heatOp_eigenfunction (hN : (n : ℝ) / 2 + 2 ≤ N)
    {b : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} {μ : ℝ} (hb : A.heatOp (1 / 2) b = (μ : ℂ) • b)
    (hb0 : b ≠ 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ μ = Real.exp (-lam / 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t b = ((Real.exp (-t * lam) : ℝ) : ℂ) • b) ∧
      ∃ φ : C(M, ℂ), (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).re) x = lam * (φ x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).im) x = lam * (φ x).im := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- `μ > 0`
  have hμ0 : 0 ≤ μ := by
    have hp := (A.heatOp_props hN h12).2.2.2.1 b
    rw [hb, inner_smul_left, Complex.conj_ofReal] at hp
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hp
    have hnb := inner_self_eq_norm_sq (𝕜 := ℂ) b
    rw [RCLike.re_to_complex] at hnb
    rw [hnb] at hp
    have : 0 < ‖b‖ ^ 2 := by positivity
    nlinarith
  have hμ : 0 < μ := by
    refine lt_of_le_of_ne hμ0 fun h0 => hb0 (A.heatOp_injective hN ?_)
    rw [hb, ← h0]; simp
  set lam := -2 * Real.log μ with hlam
  have hμe : μ = Real.exp (-lam / 2) := by
    rw [hlam, show -(-2 * Real.log μ) / 2 = Real.log μ by ring, Real.exp_log hμ]
  have hPt : ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t b = ((Real.exp (-t * lam) : ℝ) : ℂ) • b := by
    intro t ht
    rw [heatOp_eigen hN hμ hb t ht, Real.rpow_def_of_pos hμ]
    congr 3; rw [hlam]; ring
  -- the continuous representative
  set φ : C(M, ℂ) := ((μ : ℂ)⁻¹) • OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC (1 / 2)) b with hφ
  have hbφ : (b : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ := by
    filter_upwards [OperatorAlgebras.ae_eq_continuous_of_eigen (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC (1 / 2))
      (by exact_mod_cast hμ.ne') hb] with x hx
    rw [hx, hφ, ContinuousMap.smul_apply, smul_eq_mul]
  -- `S_t (re φ) = e^{-tλ} re φ` and the same for `im φ`
  have hkt : ∀ t ∈ Ioo (0 : ℝ) 1, OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b =
      ((Real.exp (-t * lam) : ℝ) : ℂ) • φ := by
    intro t ht
    have h1 : (ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b) : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure]
        fun x => ((Real.exp (-t * lam) : ℝ) : ℂ) * φ x := by
      have e : ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b) =
          ((Real.exp (-t * lam) : ℝ) : ℂ) • b := hPt t ht
      rw [e]
      filter_upwards [Lp.coeFn_smul (((Real.exp (-t * lam) : ℝ) : ℂ)) b, hbφ] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]
    have h2 := (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure) (𝕜 := ℂ)
      (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b)).symm.trans h1
    ext x
    have := congr_fun ((Continuous.ae_eq_iff_eq (NondegMetric.ofRiemannian hR).volumeMeasure (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) b).continuous
      (continuous_const.mul φ.continuous)).1 h2) x
    rw [this, ContinuousMap.smul_apply, smul_eq_mul]
    rfl
  have hS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, A.solOp t (fun y => (φ y).re) x = Real.exp (-t * lam) * (φ x).re ∧
      A.solOp t (fun y => (φ y).im) x = Real.exp (-t * lam) * (φ x).im := by
    intro t ht x
    have hri := A.re_im_kernelToC hN ⟨ht.1, ht.2.le⟩ φ.continuous hbφ x
    have hr1 := hri.1
    have hr2 := hri.2
    rw [hkt t ht, ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at hr1
    rw [hkt t ht, ContinuousMap.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] at hr2
    exact ⟨hr1.symm, hr2.symm⟩
  obtain ⟨hre2, hreΔ, hre0⟩ := A.solOp_eigen_real hN (Complex.continuous_re.comp φ.continuous)
    (fun t ht x => (hS t ht x).1)
  obtain ⟨him2, himΔ, him0⟩ := A.solOp_eigen_real hN (Complex.continuous_im.comp φ.continuous)
    (fun t ht x => (hS t ht x).2)
  have hlam0 : 0 ≤ lam := by
    by_contra hneg
    push Not at hneg
    have hr := hre0 hneg
    have hi := him0 hneg
    have hφ0 : φ = 0 := by
      ext x
      apply Complex.ext
      · simpa using congr_fun hr x
      · simpa using congr_fun hi x
    apply hb0
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [hbφ] with x hx
    rw [hx, hφ0]; rfl
  exact ⟨lam, hlam0, hμe, hPt, φ, hbφ, hre2, him2, fun x => ⟨hreΔ x, himΔ x⟩⟩

end ParametrixAtlas

end Lightlike
