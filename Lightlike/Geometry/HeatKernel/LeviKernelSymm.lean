import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmooth

/-!
# Joint continuity and symmetry of the Levi kernel

For `t ∈ (0, 1]` the Levi kernel `(x, y) ↦ K(t, x, y)` is jointly continuous on `M × M`
(`Lightlike.ParametrixAtlas.continuous_leviKernel`): the parametrix is jointly smooth, and Levi's correction is
Lipschitz in `x` in every chart uniformly in `y` (its `C²` bound) and continuous in `y`. The solution operator is
symmetric, `∫ f · S_t g = ∫ S_t f · g` (`Lightlike.ParametrixAtlas.solOp_symm`): `s ↦ ∫ S_s f · S_{t−s} g` is constant
by Green's identity, with limits `∫ f · S_t g` and `∫ S_t f · g` at the ends. Hence `K(t, x, y) = K(t, y, x)`
(`Lightlike.ParametrixAtlas.leviKernel_symm`).
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral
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

/-- **Levi's correction is jointly continuous** in `(x, y)`. -/
theorem continuous_levi_conv_kernel [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    Continuous (fun p : M × M => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t p.1 p.2) := by
  set W := fun x y => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
    (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y with hWdef
  obtain ⟨CW, hCW⟩ := A.laplaceBeltrami_levi_conv_kernel hN
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball p₀.1
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set U := ball (κ (A.z i)) (A.ρ i) with hU
  have hUt : U ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  -- the Lipschitz bound in the chart
  have hLip : ∀ y, ∀ a ∈ U, ∀ b ∈ U, |W (κ.symm b) y - W (κ.symm a) y| ≤ CW * ‖b - a‖ := by
    intro y a ha b hb
    have hcd := contDiffOn_comp_chart_symm (k := 2) (hCW y t ht).1 (A.z i)
    have hd : ∀ c ∈ U, DifferentiableAt ℝ (fun c => W (κ.symm c) y) c := fun c hc =>
      (hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds (hUt hc))).differentiableAt (by norm_num)
    have hb' : ∀ c ∈ U, ‖fderiv ℝ (fun c => W (κ.symm c) y) c‖ ≤ CW := fun c hc => by
      rw [← norm_iteratedFDeriv_one]
      exact (hCW y t ht).2.1 i 1 (by norm_num) c (ball_subset_closedBall hc)
    have := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hd hb' ha hb
    rwa [Real.norm_eq_abs] at this
  -- continuity at `p₀`
  have hcy : Continuous fun y => W p₀.1 y := A.continuous_levi_conv_kernel_snd hN ht p₀.1
  have hO : IsOpen (κ.source ∩ κ ⁻¹' U) :=
    (continuousOn_extChartAt (A.z i)).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  have hev : ∀ᶠ p in 𝓝 p₀, |W p.1 p.2 - W p₀.1 p₀.2| ≤
      CW * ‖κ p.1 - κ p₀.1‖ + |W p₀.1 p.2 - W p₀.1 p₀.2| := by
    filter_upwards [(hO.preimage continuous_fst).mem_nhds (show p₀.1 ∈ κ.source ∩ κ ⁻¹' U from ⟨hxi, hxb⟩)]
      with p hp
    have h1 := hLip p.2 (κ p₀.1) hxb (κ p.1) hp.2
    rw [κ.left_inv hp.1, κ.left_inv hxi] at h1
    calc |W p.1 p.2 - W p₀.1 p₀.2| = |(W p.1 p.2 - W p₀.1 p.2) + (W p₀.1 p.2 - W p₀.1 p₀.2)| := by ring_nf
      _ ≤ |W p.1 p.2 - W p₀.1 p.2| + |W p₀.1 p.2 - W p₀.1 p₀.2| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 le_rfl
  have hlim : Tendsto (fun p : M × M => CW * ‖κ p.1 - κ p₀.1‖ + |W p₀.1 p.2 - W p₀.1 p₀.2|) (𝓝 p₀) (𝓝 0) := by
    have h1 : Tendsto (fun p : M × M => κ p.1) (𝓝 p₀) (𝓝 (κ p₀.1)) :=
      ((continuousAt_extChartAt' hxi).comp continuous_fst.continuousAt)
    have h2 : Tendsto (fun p : M × M => W p₀.1 p.2) (𝓝 p₀) (𝓝 (W p₀.1 p₀.2)) :=
      (hcy.comp continuous_snd).continuousAt
    have := ((h1.sub_const (κ p₀.1)).norm.const_mul CW).add ((h2.sub_const (W p₀.1 p₀.2)).abs)
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _)
    (hev.mono fun p hp => by rw [Real.norm_eq_abs]; exact hp) hlim

/-- **The Levi kernel is jointly continuous** in `(x, y)`. -/
theorem continuous_leviKernel [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Continuous (fun p : M × M => A.leviKernel t p.1 p.2) := by
  have hH : Continuous fun p : M × M => A.kernel t p.1 p.2 :=
    continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp (f := fun p : M × M => ((t, p) : ℝ × M × M))
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨ht.1, mem_univ _⟩)
  exact hH.sub (A.continuous_levi_conv_kernel hN ht)

/-- **The time derivative of the solution operator** is `−Δ S_t f`. -/
theorem hasDerivAt_solOp [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : M) :
    HasDerivAt (fun t => A.solOp t f x) (-(NondegMetric.ofRiemannian hR).laplaceBeltrami (A.solOp t f) x) t := by
  obtain ⟨D, hD, hDeq⟩ := (A.solOp_heat hN hf ht).2 x
  rwa [show -(NondegMetric.ofRiemannian hR).laplaceBeltrami (A.solOp t f) x = D by linarith]

/-- **The pairing `s ↦ ∫ S_s f · S_{t−s} g` is constant on `(0, t)`**, by Green's identity. -/
theorem solOp_pairing_const [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f) (hg : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 g) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∀ a ∈ Ioo 0 t, ∀ b ∈ Ioo 0 t,
      ∫ z, A.solOp a f z * A.solOp (t - a) g z ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
        ∫ z, A.solOp b f z * A.solOp (t - b) g z ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  set gm := NondegMetric.ofRiemannian hR with hgm
  have := gm.isFiniteMeasure_volumeMeasure
  have hfc := hf.continuous
  have hgc := hg.continuous
  obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf
  obtain ⟨CS', hCS0', hCS'⟩ := A.solOp_bounds hN hg
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  set w : ℝ → ℝ := fun s => ∫ z, A.solOp s f z * A.solOp (t - s) g z ∂μ with hw
  have hin : ∀ s ∈ Ioo 0 t, s ∈ Ioo (0 : ℝ) 1 ∧ t - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨⟨hs.1, by linarith [hs.2, ht.2]⟩, ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩⟩
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hS2 := fun {h : M → ℝ} (hh : Continuous h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) =>
    (A.solOp_heat hN hh hs).1
  -- the derivative of `w` vanishes
  have hwd : ∀ s ∈ Ioo 0 t, HasDerivAt w 0 s := by
    intro s hs
    set δ := min (s / 2) ((t - s) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hball : ∀ τ ∈ ball s δ, τ ∈ Ioo 0 t := fun τ hτ => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hτ
      constructor <;> linarith [hτ.1, hτ.2, min_le_left (s / 2) ((t - s) / 2), min_le_right (s / 2) ((t - s) / 2)]
    have hderiv : ∀ τ ∈ Ioo 0 t, ∀ z, HasDerivAt (fun s' => A.solOp s' f z * A.solOp (t - s') g z)
        (-gm.laplaceBeltrami (A.solOp τ f) z * A.solOp (t - τ) g z +
          A.solOp τ f z * gm.laplaceBeltrami (A.solOp (t - τ) g) z) τ := fun τ hτ z => by
      have h1 := A.hasDerivAt_solOp hN hfc (hin τ hτ).1 z
      have h2 := (A.hasDerivAt_solOp hN hgc (hin τ hτ).2 z).comp τ ((hasDerivAt_id τ).const_sub t)
      have := h1.mul h2
      convert this using 1
      · funext s'; simp only [Pi.mul_apply, Function.comp_apply]
      · simp only [Function.comp_apply]; ring
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s) (s := ball s δ)
      (F := fun s' z => A.solOp s' f z * A.solOp (t - s') g z)
      (F' := fun τ z => -gm.laplaceBeltrami (A.solOp τ f) z * A.solOp (t - τ) g z +
          A.solOp τ f z * gm.laplaceBeltrami (A.solOp (t - τ) g) z)
      (bound := fun _ => CL * CS * CS' + CS * (CL * CS')) (ball_mem_nhds s hδ0)
      (Filter.eventually_of_mem (ball_mem_nhds s hδ0) fun τ hτ =>
        ((hS2 hfc (hin τ (hball τ hτ)).1).continuous.mul (hS2 hgc (hin τ (hball τ hτ)).2).continuous).aestronglyMeasurable)
      (hcpt ((hS2 hfc (hin s hs).1).continuous.mul (hS2 hgc (hin s hs).2).continuous))
      ((((gm.continuous_laplaceBeltrami (hS2 hfc (hin s hs).1)).neg.mul (hS2 hgc (hin s hs).2).continuous).add
        ((hS2 hfc (hin s hs).1).continuous.mul
          (gm.continuous_laplaceBeltrami (hS2 hgc (hin s hs).2)))).aestronglyMeasurable)
      (Eventually.of_forall fun z τ hτ => by
        have hτ' := hin τ (hball τ hτ)
        have hτ1 : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ'.1.1, hτ'.1.2.le⟩
        have hτ2 : t - τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ'.2.1, hτ'.2.2.le⟩
        have hLf := hCL _ (hS2 hfc hτ'.1) _ (hCS τ hτ1).2 z
        have hLg := hCL _ (hS2 hgc hτ'.2) _ (hCS' (t - τ) hτ2).2 z
        have hf1 := (hCS τ hτ1).1 z
        have hg1 := (hCS' (t - τ) hτ2).1 z
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]; exact mul_le_mul hLf hg1 (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul hf1 hLg (abs_nonneg _) hCS0)
      (integrable_const _)
      (Eventually.of_forall fun z τ hτ => hderiv τ (hball τ hτ) z)
    have hzero : ∫ z, (-gm.laplaceBeltrami (A.solOp s f) z * A.solOp (t - s) g z +
        A.solOp s f z * gm.laplaceBeltrami (A.solOp (t - s) g) z) ∂μ = 0 := by
      have hu := hS2 hfc (hin s hs).1
      have hv := hS2 hgc (hin s hs).2
      rw [integral_add (f := fun z => -gm.laplaceBeltrami (A.solOp s f) z * A.solOp (t - s) g z)
        (g := fun z => A.solOp s f z * gm.laplaceBeltrami (A.solOp (t - s) g) z)
        (hcpt ((gm.continuous_laplaceBeltrami hu).neg.mul hv.continuous))
        (hcpt (hu.continuous.mul (gm.continuous_laplaceBeltrami hv)))]
      have hsym := gm.integral_mul_laplaceBeltrami_symm hu hv
      have e1 : ∫ z, -gm.laplaceBeltrami (A.solOp s f) z * A.solOp (t - s) g z ∂μ =
          -∫ z, A.solOp (t - s) g z * gm.laplaceBeltrami (A.solOp s f) z ∂μ := by
        rw [← MeasureTheory.integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      rw [e1, hsym]; ring
    rw [← hzero]
    exact h.2
  -- hence `w` is constant
  have hwc : ContinuousOn w (Ioo 0 t) := fun s hs => (hwd s hs).continuousAt.continuousWithinAt
  have hwdiff : DifferentiableOn ℝ w (interior (Ioo 0 t)) := by
    rw [interior_Ioo]; exact fun s hs => (hwd s hs).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ioo 0 t) hwc hwdiff (by
    rw [interior_Ioo]; intro s hs; rw [(hwd s hs).deriv])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ioo 0 t) hwc hwdiff (by
    rw [interior_Ioo]; intro s hs; rw [(hwd s hs).deriv])
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact le_antisymm (hmono ha hb hab) (hanti ha hb hab)
  · exact le_antisymm (hanti hb ha hba) (hmono hb ha hba)

/-- **The solution operator is Lipschitz in time** on `(0, 1)`, uniformly in `x`, for `C²` data. -/
theorem solOp_lipschitz_time [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, ∀ x,
      |A.solOp b f x - A.solOp a f x| ≤ L * |b - a| := by
  obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  refine ⟨CL * CS, by positivity, fun a ha b hb x => ?_⟩
  have h := (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => A.solOp t f x) (f' := fun t => -(NondegMetric.ofRiemannian hR).laplaceBeltrami (A.solOp t f) x)
    (fun τ hτ => (A.hasDerivAt_solOp hN hf.continuous hτ x).hasDerivWithinAt)
    (fun τ hτ => by
      rw [norm_neg, Real.norm_eq_abs]
      exact hCL _ (A.solOp_heat hN hf.continuous hτ).1 _ (hCS τ ⟨hτ.1, hτ.2.le⟩).2 x) ha hb
  simpa [Real.norm_eq_abs] using h

/-- **The solution operator is symmetric**: `∫ f · S_t g = ∫ S_t f · g` for `C²` functions `f, g` and `t ∈ (0, 1)`. -/
theorem solOp_symm [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f) (hg : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 g) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x, f x * A.solOp t g x ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
      ∫ x, A.solOp t f x * g x ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hfc := hf.continuous
  have hgc := hg.continuous
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf
  obtain ⟨CS', hCS0', hCS'⟩ := A.solOp_bounds hN hg
  obtain ⟨L, hL0, hL⟩ := A.solOp_lipschitz_time hN hf
  obtain ⟨L', hL0', hL'⟩ := A.solOp_lipschitz_time hN hg
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  set B := max (max Bf Bg) 0 with hB
  have hfB : ∀ y, |f y| ≤ B := fun y => by
    have := hBf y (mem_univ _); rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgB : ∀ y, |g y| ≤ B := fun y => by
    have := hBg y (mem_univ _); rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB0 : 0 ≤ B := le_max_right _ _
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have habs : ∀ (F : M → ℝ) (c : ℝ), Continuous F → (∀ z, |F z| ≤ c) → |∫ z, F z ∂μ| ≤ c * V :=
    fun F c _ hc => by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := c)
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc z)
      rwa [Real.norm_eq_abs] at this
  have hS2 := fun {h : M → ℝ} (hh : Continuous h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) =>
    (A.solOp_heat hN hh hs).1
  have hconst := A.solOp_pairing_const hN hf hg ⟨ht.1, ht.2.le⟩
  set c := ∫ z, A.solOp (t / 2) f z * A.solOp (t - t / 2) g z ∂μ with hc
  have hmid : t / 2 ∈ Ioo 0 t := ⟨by linarith [ht.1], by linarith [ht.1]⟩
  have hin : ∀ s ∈ Ioo 0 t, s ∈ Ioo (0 : ℝ) 1 ∧ t - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨⟨hs.1, by linarith [hs.2, ht.2]⟩, ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩⟩
  -- the limit `s → 0`
  have h0 : c = ∫ x, f x * A.solOp t g x ∂μ := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨s₀, hs₀, hδ⟩ := A.leviKernel_delta hN hfc (ε / (2 * (CS' * V + 1))) (by positivity)
    set s := min (min (t / 2) (s₀ / 2)) (ε / (2 * (B * L' * V + 1))) with hs
    have hs0 : 0 < s := lt_min (lt_min (by linarith [ht.1]) (by linarith)) (by positivity)
    have hst2 : s ≤ t / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hst : s ∈ Ioo 0 t := ⟨hs0, by linarith [ht.1]⟩
    have hss₀ : s < s₀ := by
      linarith [min_le_left (min (t / 2) (s₀ / 2)) (ε / (2 * (B * L' * V + 1))), min_le_right (t / 2) (s₀ / 2)]
    have hsε : s ≤ ε / (2 * (B * L' * V + 1)) := min_le_right _ _
    rw [hc, hconst (t / 2) hmid s hst, Real.dist_eq]
    have hu := hS2 hfc (hin s hst).1
    have hv := hS2 hgc (hin s hst).2
    have hvt := hS2 hgc ht
    have hsplit : (∫ z, A.solOp s f z * A.solOp (t - s) g z ∂μ) - ∫ x, f x * A.solOp t g x ∂μ =
        (∫ z, (A.solOp s f z - f z) * A.solOp (t - s) g z ∂μ) +
          ∫ z, f z * (A.solOp (t - s) g z - A.solOp t g z) ∂μ := by
      rw [← integral_add (f := fun z => (A.solOp s f z - f z) * A.solOp (t - s) g z)
        (g := fun z => f z * (A.solOp (t - s) g z - A.solOp t g z))
        (hcpt ((hu.continuous.sub hfc).mul hv.continuous))
        (hcpt (hfc.mul (hv.continuous.sub hvt.continuous))),
        ← integral_sub (f := fun z => A.solOp s f z * A.solOp (t - s) g z) (g := fun x => f x * A.solOp t g x)
        (hcpt (hu.continuous.mul hv.continuous)) (hcpt (hfc.mul hvt.continuous))]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsplit]
    have e1 : |∫ z, (A.solOp s f z - f z) * A.solOp (t - s) g z ∂μ| ≤
        (ε / (2 * (CS' * V + 1)) * CS') * V := by
      refine habs _ _ ((hu.continuous.sub hfc).mul hv.continuous) fun z => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ ((hCS' (t - s) ⟨(hin s hst).2.1, (hin s hst).2.2.le⟩).1 z) (abs_nonneg _) (by positivity)
      have := hδ s ⟨hs0, hss₀⟩ z
      simp only [solOp] at this ⊢
      exact this
    have e2 : |∫ z, f z * (A.solOp (t - s) g z - A.solOp t g z) ∂μ| ≤ (B * (L' * s)) * V := by
      refine habs _ _ (hfc.mul (hv.continuous.sub hvt.continuous)) fun z => ?_
      rw [abs_mul]
      refine mul_le_mul (hfB z) ?_ (abs_nonneg _) hB0
      have := hL' t ht (t - s) (hin s hst).2 z
      rwa [show t - s - t = -s by ring, abs_neg, abs_of_pos hs0] at this
    have k1 : (ε / (2 * (CS' * V + 1)) * CS') * V ≤ ε / 2 := by
      rw [show ε / (2 * (CS' * V + 1)) * CS' * V = ε / 2 * (CS' * V / (CS' * V + 1)) by field_simp]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [div_le_one (by positivity)]; linarith
    have k2 : (B * (L' * s)) * V ≤ ε / 2 := by
      have hpos : 0 < B * L' * V + 1 := by positivity
      calc (B * (L' * s)) * V = (B * L' * V) * s := by ring
        _ ≤ (B * L' * V) * (ε / (2 * (B * L' * V + 1))) := mul_le_mul_of_nonneg_left hsε (by positivity)
        _ = ε / 2 * (B * L' * V / (B * L' * V + 1)) := by field_simp
        _ ≤ ε / 2 := by
            refine mul_le_of_le_one_right (by linarith) ?_
            rw [div_le_one hpos]; linarith
    calc |(∫ z, (A.solOp s f z - f z) * A.solOp (t - s) g z ∂μ) +
          ∫ z, f z * (A.solOp (t - s) g z - A.solOp t g z) ∂μ| ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (e1.trans k1) (e2.trans k2)
      _ = ε := by ring
  -- the limit `s → t`
  have h1 : c = ∫ x, A.solOp t f x * g x ∂μ := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨s₀, hs₀, hδ⟩ := A.leviKernel_delta hN hgc (ε / (2 * (CS * V + 1))) (by positivity)
    set r := min (min (t / 2) (s₀ / 2)) (ε / (2 * (L * CS' * V + 1))) with hr
    have hr0 : 0 < r := lt_min (lt_min (by linarith [ht.1]) (by linarith)) (by positivity)
    have hrt : r ≤ t / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hrs₀ : r < s₀ := by
      linarith [min_le_left (min (t / 2) (s₀ / 2)) (ε / (2 * (L * CS' * V + 1))), min_le_right (t / 2) (s₀ / 2)]
    have hrε : r ≤ ε / (2 * (L * CS' * V + 1)) := min_le_right _ _
    set s := t - r with hsdef
    have hst : s ∈ Ioo 0 t := ⟨by linarith [ht.1], by linarith⟩
    have htsr : t - s = r := by ring
    rw [hc, hconst (t / 2) hmid s hst, Real.dist_eq]
    have hu := hS2 hfc (hin s hst).1
    have hv := hS2 hgc (hin s hst).2
    have hut := hS2 hfc ht
    have hsplit : (∫ z, A.solOp s f z * A.solOp (t - s) g z ∂μ) - ∫ x, A.solOp t f x * g x ∂μ =
        (∫ z, (A.solOp s f z - A.solOp t f z) * A.solOp (t - s) g z ∂μ) +
          ∫ z, A.solOp t f z * (A.solOp (t - s) g z - g z) ∂μ := by
      rw [← integral_add (f := fun z => (A.solOp s f z - A.solOp t f z) * A.solOp (t - s) g z)
        (g := fun z => A.solOp t f z * (A.solOp (t - s) g z - g z))
        (hcpt ((hu.continuous.sub hut.continuous).mul hv.continuous))
        (hcpt (hut.continuous.mul (hv.continuous.sub hgc))),
        ← integral_sub (f := fun z => A.solOp s f z * A.solOp (t - s) g z) (g := fun x => A.solOp t f x * g x)
        (hcpt (hu.continuous.mul hv.continuous)) (hcpt (hut.continuous.mul hgc))]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsplit]
    have e1 : |∫ z, (A.solOp s f z - A.solOp t f z) * A.solOp (t - s) g z ∂μ| ≤ ((L * r) * CS') * V := by
      refine habs _ _ ((hu.continuous.sub hut.continuous).mul hv.continuous) fun z => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ ((hCS' (t - s) ⟨(hin s hst).2.1, (hin s hst).2.2.le⟩).1 z) (abs_nonneg _) (by positivity)
      have := hL t ht s (hin s hst).1 z
      rwa [show s - t = -r by ring, abs_neg, abs_of_pos hr0] at this
    have e2 : |∫ z, A.solOp t f z * (A.solOp (t - s) g z - g z) ∂μ| ≤ (CS * (ε / (2 * (CS * V + 1)))) * V := by
      refine habs _ _ (hut.continuous.mul (hv.continuous.sub hgc)) fun z => ?_
      rw [abs_mul]
      refine mul_le_mul ((hCS t ⟨ht.1, ht.2.le⟩).1 z) ?_ (abs_nonneg _) hCS0
      have := hδ (t - s) ⟨by rw [htsr]; exact hr0, by rw [htsr]; exact hrs₀⟩ z
      simp only [solOp] at this ⊢
      exact this
    have k1 : ((L * r) * CS') * V ≤ ε / 2 := by
      have hpos : 0 < L * CS' * V + 1 := by positivity
      calc ((L * r) * CS') * V = (L * CS' * V) * r := by ring
        _ ≤ (L * CS' * V) * (ε / (2 * (L * CS' * V + 1))) := mul_le_mul_of_nonneg_left hrε (by positivity)
        _ = ε / 2 * (L * CS' * V / (L * CS' * V + 1)) := by field_simp
        _ ≤ ε / 2 := by
            refine mul_le_of_le_one_right (by linarith) ?_
            rw [div_le_one hpos]; linarith
    have k2 : (CS * (ε / (2 * (CS * V + 1)))) * V ≤ ε / 2 := by
      rw [show CS * (ε / (2 * (CS * V + 1))) * V = ε / 2 * (CS * V / (CS * V + 1)) by field_simp]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [div_le_one (by positivity)]; linarith
    calc |(∫ z, (A.solOp s f z - A.solOp t f z) * A.solOp (t - s) g z ∂μ) +
          ∫ z, A.solOp t f z * (A.solOp (t - s) g z - g z) ∂μ| ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (e1.trans k1) (e2.trans k2)
      _ = ε := by ring
  rw [← h0, h1]

/-- **The Levi kernel is symmetric**: `K(t, x, y) = K(t, y, x)` for `t ∈ (0, 1)`. -/
theorem leviKernel_symm [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x y : M) :
    A.leviKernel t x y = A.leviKernel t y x := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  set K : M → M → ℝ := fun x y => A.leviKernel t x y with hK
  have hKc : Continuous fun p : M × M => K p.1 p.2 := A.continuous_leviKernel hN ht1
  have hKc' : Continuous fun p : M × M => K p.2 p.1 := hKc.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨BK, hBK⟩ := isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hcpt2 : ∀ {F : M × M → ℝ}, Continuous F → Integrable F (μ.prod μ) := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  -- parametric integrals of a jointly continuous kernel are continuous
  have hpc : ∀ {G : M × M → ℝ}, Continuous G → ∀ {g : M → ℝ}, Continuous g →
      Continuous fun x => ∫ y, G (x, y) * g y ∂μ := fun {G} hG {g} hg => by
    obtain ⟨BG, hBG⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    refine continuous_of_dominated (bound := fun _ => BG * Bg) (fun x => ?_) (fun x => ?_) (integrable_const _)
      (Eventually.of_forall fun y => ?_)
    · exact ((hG.comp (continuous_const.prodMk continuous_id)).mul hg).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul]
      exact mul_le_mul (hBG (x, y) (mem_univ _)) (hBg y (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hBG (x, y) (mem_univ _)))
    · exact (hG.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  -- step A: for each smooth `g`, `x ↦ ∫ (K(x, y) − K(y, x)) g(y)` vanishes
  have hA : ∀ g : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ g → ∀ x,
      ∫ y, (K x y - K y x) * g y ∂μ = 0 := by
    intro g hg
    have hgc := hg.continuous
    have hP := hpc hKc hgc
    have hQ := hpc hKc' hgc
    have hsplit : ∀ x, ∫ y, (K x y - K y x) * g y ∂μ = (∫ y, K x y * g y ∂μ) - ∫ y, K y x * g y ∂μ := fun x => by
      rw [← integral_sub (f := fun y => K x y * g y) (g := fun y => K y x * g y)
        (hcpt ((hKc.comp (continuous_const.prodMk continuous_id)).mul hgc))
        (hcpt ((hKc'.comp (continuous_const.prodMk continuous_id)).mul hgc))]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hFc : Continuous fun x => ∫ y, (K x y - K y x) * g y ∂μ := (hP.sub hQ).congr fun x => (hsplit x).symm
    have hP' : Continuous fun x => ∫ y, K x y * g y ∂μ := hP
    have hQ' : Continuous fun x => ∫ y, K y x * g y ∂μ := hQ
    have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, Fin n → ℝ) (μ := μ)
      (f := fun x => ∫ y, (K x y - K y x) * g y ∂μ) hFc.locallyIntegrable fun f hf _ => by
        have hfc := hf.continuous
        have hsym := A.solOp_symm hN (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) ht
        simp only [solOp] at hsym
        have hswap := integral_integral_swap (μ := μ) (ν := μ)
          (f := fun x y => f x * (K y x * g y))
          (hcpt2 ((hfc.comp continuous_fst).mul (hKc'.mul (hgc.comp continuous_snd))))
        have h1 : ∫ x, f x • ∫ y, (K x y - K y x) * g y ∂μ ∂μ =
            (∫ x, f x * ∫ y, K x y * g y ∂μ ∂μ) - ∫ x, f x * ∫ y, K y x * g y ∂μ ∂μ := by
          rw [← integral_sub (f := fun x => f x * ∫ y, K x y * g y ∂μ) (g := fun x => f x * ∫ y, K y x * g y ∂μ)
            (hcpt (hfc.mul hP')) (hcpt (hfc.mul hQ'))]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [smul_eq_mul]; rw [hsplit x]; ring
        have h2 : ∫ x, f x * ∫ y, K y x * g y ∂μ ∂μ = ∫ y, (∫ x, K y x * f x ∂μ) * g y ∂μ := by
          calc ∫ x, f x * ∫ y, K y x * g y ∂μ ∂μ = ∫ x, ∫ y, f x * (K y x * g y) ∂μ ∂μ :=
                integral_congr_ae (Eventually.of_forall fun x => (MeasureTheory.integral_const_mul _ _).symm)
            _ = ∫ y, ∫ x, f x * (K y x * g y) ∂μ ∂μ := hswap
            _ = ∫ y, (∫ x, K y x * f x ∂μ) * g y ∂μ := integral_congr_ae (Eventually.of_forall fun y => by
                simp only
                rw [← MeasureTheory.integral_mul_const]
                exact integral_congr_ae (Eventually.of_forall fun x => by ring))
        rw [h1, h2]
        simp only [hK] at hsym ⊢
        rw [hsym, sub_self]
    have heq := (Continuous.ae_eq_iff_eq μ hFc continuous_const).1 hae
    exact fun x => congrFun heq x
  -- step B: hence `y ↦ K(x, y) − K(y, x)` vanishes
  have hDc : Continuous fun y => K x y - K y x :=
    (hKc.comp (continuous_const.prodMk continuous_id)).sub (hKc'.comp (continuous_const.prodMk continuous_id))
  have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, Fin n → ℝ) (μ := μ)
    (f := fun y => K x y - K y x) hDc.locallyIntegrable fun g hg _ => by
      have := hA g hg x
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [smul_eq_mul]; ring)
  have heq := (Continuous.ae_eq_iff_eq μ hDc continuous_const).1 hae
  have := congrFun heq y
  simp only [hK] at this
  linarith

end ParametrixAtlas

end Lightlike
