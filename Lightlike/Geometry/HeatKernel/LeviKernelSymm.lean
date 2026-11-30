import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSmooth

/-!
# Joint continuity of the Levi kernel

For `t ∈ (0, 1]` the Levi kernel `(x, y) ↦ K(t, x, y)` is jointly continuous on `M × M`
(`Lightlike.ParametrixAtlas.continuous_leviKernel`): the parametrix is jointly smooth, and Levi's correction is
Lipschitz in `x` in every chart uniformly in `y` (its `C²` bound) and continuous in `y`.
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

end ParametrixAtlas

end Lightlike
