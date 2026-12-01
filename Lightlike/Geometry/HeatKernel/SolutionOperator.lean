import Mathlib
import Lightlike.Geometry.HeatKernel.LeviSolution

/-!
# The solution operator of the Levi kernel

For `f` continuous, the solution operator `S_t f(x) = ∫ K(t, x, y) f(y) dvol(y)` of the Levi kernel
`K = H − H # Φ` (`Lightlike.ParametrixAtlas.solOp`) is `C²` in `x` and solves the heat equation
`∂ₜ S_t f + Δ S_t f = 0` for `t ∈ (0, 1)` (`Lightlike.ParametrixAtlas.solOp_heat`): the parametrix part by
`Lightlike.ParametrixAtlas.kernelOp_heat` and the correction part by differentiating under `∫ dvol(y)`, using
`(∂ₜ + Δ_x)(H # Φ) = R` (`Lightlike.ParametrixAtlas.levi_conv_kernel_heat`).
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Coord

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}

/-- **The coordinate Laplacian is homogeneous on `C²` functions.** -/
theorem IsCoordMetric.coordLaplacian_mul_const (hg : IsCoordMetric g U) {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (c : ℝ) {y : Fin n → ℝ} (hy : y ∈ U) :
    coordLaplacian g (fun z => F z * c) y = coordLaplacian g F y * c := by
  have hU := hg.isOpen
  have hFc : ContDiffOn ℝ 2 (fun z => F z * c) U := hF.mul contDiffOn_const
  have hFd : DifferentiableAt ℝ F y := (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have h1 : ∀ j, pd j (fun z => F z * c) y = pd j F y * c := fun j => by
    unfold pd
    rw [fderiv_mul_const hFd]; simp [mul_comm]
  have h2 : ∀ i j, pd i (pd j (fun z => F z * c)) y = pd i (pd j F) y * c := fun i j => by
    rw [pd_pd_eq_iteratedFDeriv_two hU hFc hy, pd_pd_eq_iteratedFDeriv_two hU hF hy]
    have : (fun z => F z * c) = c • F := funext fun z => by simp [mul_comm]
    rw [this, iteratedFDeriv_const_smul_apply (hF.contDiffAt (hU.mem_nhds hy))]
    simp [mul_comm]
  rw [hg.coordLaplacian_eq_sum hFc hy, hg.coordLaplacian_eq_sum hF hy]
  simp only [h1, h2]
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

end Coord

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- The correction operator `V_t f(x) = ∫ (H # Φ)(t, x, y) f(y) dvol(y)`. -/
def corrOp (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
    (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y * f y
    ∂(NondegMetric.ofRiemannian hR).volumeMeasure

/-- **The correction operator is `C²` in `x`** with a `C²` bound uniform in `t ∈ (0, 1]`, and its Laplacian is the
integral of the Laplacians of Levi's correction. -/
theorem corrOp_props [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (A.corrOp t f) ∧
      A.IsCBound 2 (A.corrOp t f) C ∧
      ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.corrOp t f) x =
        ∫ y, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv
          (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
          (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) x * f y
          ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  obtain ⟨CW, hCW⟩ := A.laplaceBeltrami_levi_conv_kernel hN
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set B := max Bf 0 with hB
  have hfB : ∀ y, |f y| ≤ B := fun y => by
    have := hBf y (mem_univ _); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨B * CW * μ.real univ, fun t ht => ?_⟩
  -- the chart statements
  have hchart : ∀ i : A.ι,
      ContDiffOn ℝ (2 : ℕ) (A.corrOp t f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm)
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      (∀ m ≤ 2, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (A.corrOp t f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) a‖ ≤
          B * CW * μ.real univ) ∧
      ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))
          (A.corrOp t f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) a =
        ∫ y, coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))
          (fun a => levi_conv μ A.kernel Φ t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) a * f y ∂μ := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    set U := ball (κ (A.z i)) (A.ρ i) with hU
    have hUo : IsOpen U := isOpen_ball
    have hUt : U ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_ball, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
    set G : (Fin n → ℝ) → M → ℝ := fun a y => levi_conv μ A.kernel Φ t (κ.symm a) y * f y with hG
    have hWs : ∀ y, ContDiffOn ℝ (2 : ℕ) (fun a => levi_conv μ A.kernel Φ t (κ.symm a) y) κ.target := fun y =>
      contDiffOn_comp_chart_symm (k := 2) (hCW y t ht).1 (A.z i)
    have hGs : ∀ y, ContDiffOn ℝ (2 : ℕ) (fun a => G a y) U := fun y => ((hWs y).mono hUt).mul contDiffOn_const
    have hGd : ∀ y, ∀ m ≤ 2, ∀ a ∈ U, iteratedFDerivWithin ℝ m (fun a => G a y) U a =
        f y • iteratedFDeriv ℝ m (fun a => levi_conv μ A.kernel Φ t (κ.symm a) y) a := fun y m hm a ha => by
      have h := iteratedFDerivWithin_const_smul_apply (a := f y)
        (f := fun a => levi_conv μ A.kernel Φ t (κ.symm a) y) (i := m)
        ((((hWs y).mono hUt).of_le (m := (m : WithTop ℕ∞)) (by exact_mod_cast hm)) a ha) hUo.uniqueDiffOn ha
      have h2 : iteratedFDerivWithin ℝ m (fun a => levi_conv μ A.kernel Φ t (κ.symm a) y) U a =
          iteratedFDeriv ℝ m (fun a => levi_conv μ A.kernel Φ t (κ.symm a) y) a :=
        iteratedFDerivWithin_of_isOpen m hUo ha
      rw [h2] at h
      have hfun : (fun a => G a y) = f y • fun a => levi_conv μ A.kernel Φ t (κ.symm a) y :=
        funext fun a => by simp only [hG, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun]; exact h
    have hGm : ∀ m ≤ 2, ∀ a ∈ U, AEStronglyMeasurable (fun y => iteratedFDerivWithin ℝ m (fun a => G a y) U a) μ :=
      fun m hm a ha => ((hf.smul (A.continuous_levi_conv_kernel_deriv hN ht i hm ha)).congr fun y =>
        (hGd y m hm a ha).symm).aestronglyMeasurable
    have hGb : ∀ m ≤ 2, ∀ᵐ y ∂μ, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => G a y) U a‖ ≤ B * CW :=
      fun m hm => Eventually.of_forall fun y a ha => by
        rw [hGd y m hm a ha, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hfB y) ((hCW y t ht).2.1 i m hm a (ball_subset_closedBall ha)) (norm_nonneg _) hB0
    have hint : Integrable (fun _ : M => B * CW) μ := integrable_const _
    have hfeq : A.corrOp t f ∘ κ.symm = fun a => ∫ y, G a y ∂μ := rfl
    have hF := contDiffOn_integral_of_dominated (ν := μ) hUo (Eventually.of_forall hGs) hGm hint hGb
    refine ⟨hfeq ▸ hF, fun m hm a ha => ?_, fun a ha => ?_⟩
    · rw [hfeq, ← iteratedFDerivWithin_of_isOpen m hUo ha]
      refine (norm_iteratedFDerivWithin_integral_le hUo (Eventually.of_forall hGs) hGm hint hGb hm ha).trans ?_
      rw [MeasureTheory.integral_const, smul_eq_mul]; ring_nf; rfl
    · have hgV := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike
      rw [hfeq, hgV.coordLaplacian_integral (ν := μ) hUo hUt hGs hF hGm hint
        (fun m hm y a ha => by
          rw [hGd y m hm a ha, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hfB y) ((hCW y t ht).2.1 i m hm a (ball_subset_closedBall ha)) (norm_nonneg _) hB0) ha]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact hgV.coordLaplacian_mul_const (hWs y) (f y) (hUt ha)
  obtain ⟨hVs, hVb⟩ := A.contMDiff_isCBound_of_ball (ℓ := 2) (f := A.corrOp t f) (C := B * CW * μ.real univ)
    (fun i => (hchart i).1) (fun i => (hchart i).2.1)
  have hVs2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (A.corrOp t f) := hVs
  refine ⟨hVs2, hVb, fun x => ?_⟩
  obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball x
  rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord hVs2 (A.z i) hxi,
    NondegMetric.laplaceCoord_eq_coordLaplacian, (hchart i).2.2 _ hxb]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord (hCW y t ht).1 (A.z i) hxi,
    NondegMetric.laplaceCoord_eq_coordLaplacian]
  rfl

/-- **The time derivative of the correction operator**: for `t ∈ (0, 1)`,
`∂ₜ V_t f(x) = ∫ (Φ(t, x, y) + ∫₀ᵗ dK) f(y) dvol(y)`. -/
theorem hasDerivAt_corrOp [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) (x : M)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => A.corrOp t f x)
      (∫ y, (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y +
        ∫ s in Ioo 0 t, A.dK x y (t - s) s) * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure) t := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨-, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨B, hB⟩ := A.dK_bound hN
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set δ := min (t / 2) ((1 - t) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hball : ∀ τ ∈ ball t δ, τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> linarith [hτ.1, hτ.2, min_le_left (t / 2) ((1 - t) / 2), min_le_right (t / 2) ((1 - t) / 2)]
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t) (s := ball t δ)
    (F := fun τ y => levi_conv μ A.kernel Φ τ x y * f y)
    (F' := fun τ y => (Φ τ x y + ∫ s in Ioo 0 τ, A.dK x y (τ - s) s) * f y)
    (bound := fun _ => (BΦ + B) * Bf) (ball_mem_nhds t hδ0)
    (Filter.eventually_of_mem (ball_mem_nhds t hδ0) fun τ hτ =>
      ((A.continuous_levi_conv_kernel_snd hN ⟨(hball τ hτ).1, (hball τ hτ).2.le⟩ x).mul hf).aestronglyMeasurable)
    (hcpt ((A.continuous_levi_conv_kernel_snd hN ⟨ht.1, ht.2.le⟩ x).mul hf))
    ((A.continuous_levi_conv_kernel_time_snd hN x ⟨ht.1, ht.2.le⟩).mul hf).aestronglyMeasurable
    (Eventually.of_forall fun y τ hτ => by
      have hτ1 : τ ∈ Ioc (0 : ℝ) 1 := ⟨(hball τ hτ).1, (hball τ hτ).2.le⟩
      rw [norm_mul]
      have h1 : ‖Φ τ x y + ∫ s in Ioo 0 τ, A.dK x y (τ - s) s‖ ≤ BΦ + B := by
        refine (norm_add_le _ _).trans (add_le_add (by rw [Real.norm_eq_abs]; exact hΦb τ hτ1 x y) ?_)
        refine (norm_setIntegral_le_of_norm_le_const (C := B) (by simp) (fun s hs => ?_)).trans ?_
        · rw [Real.norm_eq_abs]
          exact hB x y _ ⟨by linarith [hs.2], by linarith [hs.1, hτ1.2]⟩ s ⟨hs.1, by linarith [hs.2, hτ1.2]⟩
        · rw [Real.volume_real_Ioo_of_le hτ1.1.le, sub_zero]
          have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x y 1 ⟨one_pos, le_rfl⟩ 1 ⟨one_pos, le_rfl⟩)
          nlinarith [hτ1.2]
      exact mul_le_mul h1 (hBf y (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans h1))
    (integrable_const _)
    (Eventually.of_forall fun y τ hτ => (A.hasDerivAt_levi_conv_kernel hN x y (hball τ hτ)).mul_const (f y))
  exact h.2

/-- **The solution operator of the Levi kernel**: `S_t f(x) = ∫ K(t, x, y) f(y) dvol(y)`. -/
def solOp (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, A.leviKernel t x y * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure

theorem solOp_eq [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (x : M) : A.solOp t f x = A.kernelOp t f x - A.corrOp t f x := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hkc : Continuous fun y => A.kernel t x y :=
    continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
      (f := fun y : M => ((t, x, y) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun _ _ => ⟨ht.1, mem_univ _⟩)
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  simp only [solOp, kernelOp, corrOp]
  rw [← integral_sub (f := fun y => A.kernel t x y * f y)
    (g := fun y => levi_conv μ A.kernel (levi_series μ A.heatErr) t x y * f y)
    (hcpt (hkc.mul hf)) (hcpt ((A.continuous_levi_conv_kernel_snd hN ht x).mul hf))]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [leviKernel]; ring)

/-- **The solution operator solves the heat equation**: for `f` continuous and `t ∈ (0, 1)`, `S_t f` is `C²` and
`∂ₜ S_t f(x) + Δ S_t f(x) = 0`. -/
theorem solOp_heat [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (A.solOp t f) ∧ ∀ x, ∃ D, HasDerivAt (fun t => A.solOp t f x) D t ∧
      D + (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.solOp t f) x = 0 := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨CV, hCV⟩ := A.corrOp_props hN hf
  obtain ⟨hVs, -, hVΔ⟩ := hCV t ht1
  have hKs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (A.kernelOp t f) := (A.contMDiff_kernelOp ht.1 hf).of_le (by norm_num)
  have hSeq : A.solOp t f = fun x => A.kernelOp t f x - A.corrOp t f x := funext (A.solOp_eq hN hf ht1)
  have hSs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (A.solOp t f) := hSeq ▸ hKs.sub hVs
  refine ⟨hSs, fun x => ?_⟩
  have hev : (fun t => A.solOp t f x) =ᶠ[𝓝 t] fun t => A.kernelOp t f x - A.corrOp t f x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => A.solOp_eq hN hf ⟨hτ.1, hτ.2.le⟩ x
  have hKd := A.hasDerivAt_kernelOp ht.1 hf x
  have hVd := A.hasDerivAt_corrOp hN hf x ht
  refine ⟨_, (hKd.sub hVd).congr_of_eventuallyEq hev, ?_⟩
  rw [hSeq, laplaceBeltrami_sub_ofRiemannian hKs hVs, A.laplaceBeltrami_kernelOp ht.1 hf x, hVΔ x]
  -- the parametrix part
  obtain ⟨D, hD, hDeq⟩ := A.kernelOp_heat ht.1 hf x
  rw [A.laplaceBeltrami_kernelOp ht.1 hf x] at hDeq
  have hDe : D = ∫ z, deriv (fun s' => A.kernel s' x z) t * f z ∂μ := hD.unique hKd
  rw [hDe] at hDeq
  -- the correction part
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hgc := A.continuous_levi_conv_kernel_time_snd hN x ht1
  have hRc : Continuous fun y => A.heatErr t x y :=
    continuousOn_univ.1 (A.continuousOn_heatErr.comp (f := fun y : M => ((t, x, y) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun _ _ => ⟨ht.1, mem_univ _⟩)
  have hΔWc : Continuous fun y => (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv μ A.kernel Φ t
      x y) x := (hRc.sub hgc).congr fun y => by
    have := A.levi_conv_kernel_heat hN x y ht
    simp only [Pi.sub_apply]; linarith
  have hsum : (∫ y, (Φ t x y + ∫ s in Ioo 0 t, A.dK x y (t - s) s) * f y ∂μ) +
      ∫ y, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv μ A.kernel Φ t x y) x * f y ∂μ =
        ∫ y, A.heatErr t x y * f y ∂μ := by
    rw [← integral_add (f := fun y => (Φ t x y + ∫ s in Ioo 0 t, A.dK x y (t - s) s) * f y)
      (g := fun y => (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv μ A.kernel Φ t x y) x * f y)
      (hcpt (hgc.mul hf)) (hcpt (hΔWc.mul hf))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := A.levi_conv_kernel_heat hN x y ht
    simp only
    rw [← add_mul, this]
  linarith [hDeq, hsum]

end ParametrixAtlas

end Lightlike
