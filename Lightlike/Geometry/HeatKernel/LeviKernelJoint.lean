import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSemigroup

/-!
# Uniform chart bounds of the Levi kernel in the first variable

For a parametrix of order `N ≥ n/2 + ℓ + 2` and `t ∈ (0, 1)`, the chart derivatives of order `≤ ℓ` in `x` of the
Levi kernel `K(t, x, y)` are bounded on the open chart balls uniformly in `y`, and continuous in `y`
(`Lightlike.ParametrixAtlas.leviKernel_chart_bounds`). This is what joint smoothness of `K` is built from.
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

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **Chart bounds of the parametrix on a closed atlas ball**, uniform in the second variable. -/
theorem kernel_deriv_bound_ball [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) (i : A.ι) (ℓ : ℕ) :
    ∃ C : ℝ, ∀ m ≤ ℓ, ∀ z : M,
      ∀ a ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') z) a‖ ≤ C := by
  set κ₀ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ₀
  have hδ : closedBall (κ₀ (A.z i)) (A.ρ i) ⊆ κ₀.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hb := fun i' : A.ι => by
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q => A.kernel τ (κ₀.symm q.1) (κi'.symm q.2) with hf
    set V := κ₀.target ×ˢ κi'.target with hV
    have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _)
    have hfs : ContDiffOn ℝ ∞ f V :=
      (A.contDiffOn_kernel_chart (A.z i) i').comp
        (f := fun q : (Fin n → ℝ) × (Fin n → ℝ) => ((τ, q) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
        (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨hτ, hq⟩
    have hBi' : closedBall (κi' (A.z i')) (A.ρ i') ⊆ κi'.target := fun p hp => A.mem_target_of_lt i' (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i'])
    have hK : IsCompact (closedBall (κ₀ (A.z i)) (A.ρ i) ×ˢ closedBall (κi' (A.z i')) (A.ρ i')) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hcs : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ m ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖) V :=
      continuousOn_finsetSum _ fun m _ =>
        (continuousOn_iteratedFDeriv_slice hVo hfs (m := m) (by exact_mod_cast le_top)).norm
    exact (hK.exists_bound_of_continuousOn (hcs.mono (prod_mono hδ hBi')) :
      ∃ C, ∀ p ∈ closedBall (κ₀ (A.z i)) (A.ρ i) ×ˢ closedBall (κi' (A.z i')) (A.ρ i'),
        ‖∑ m ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖‖ ≤ C)
  choose C hC using hb
  refine ⟨∑ i', |C i'|, fun m hm z a ha => ?_⟩
  obtain ⟨i', hzi', hzb⟩ := A.exists_mem_ball z
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  have h := hC i' (a, κi' z) ⟨ha, ball_subset_closedBall hzb⟩
  have hfun : (fun a' => A.kernel τ (κ₀.symm a') z) = fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z)) := by
    funext a'; rw [κi'.left_inv hzi']
  rw [hfun]
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  have h1 : ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z))) a‖ ≤
      ∑ m' ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m' (fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z))) a‖ :=
    Finset.single_le_sum (f := fun m' => ‖iteratedFDeriv ℝ m' (fun a' => A.kernel τ (κ₀.symm a')
      (κi'.symm (κi' z))) a‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  have h2 : C i' ≤ ∑ i'', |C i''| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i'' => |C i''|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i'))
  linarith

/-- **The chart derivatives of Levi's correction are continuous in `y`**, to every order `ℓ ≤ N − n/2`. -/
theorem continuous_levi_conv_kernel_deriv' [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (i : A.ι) {m : ℕ} (hm : m ≤ ℓ) {a : Fin n → ℝ}
    (ha : a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) :
    Continuous (fun y => iteratedFDeriv ℝ m (fun a' => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure
      A.kernel (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound ℓ hN
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound ℓ
  obtain ⟨CW, hCW⟩ := A.levi_conv_kernel_isCBound ℓ hN
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hat : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target := A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r i])
  have hfun : (fun y => iteratedFDeriv ℝ m (fun a' => levi_conv μ A.kernel Φ t
      ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a) = fun y => ∫ s in Ioo 0 t, iteratedFDeriv ℝ m
        (fun a' => A.kernelOp (t - s) (fun z => Φ s z y) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a')) a :=
    funext fun y => (hCW y t ht).2.2 i m hm a ha
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ => Cop * BC) (fun y => ?_) (fun y => ?_)
    (integrableOn_const (by simp)) ?_
  · exact (A.continuousOn_kernelOp_deriv_time hΦc hΦb ht y (A.z i) m hat).aestronglyMeasurable measurableSet_Ioo
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact hCop (t - s) (hts s hs) _ (hBC s (hs1 s hs) y).1 BC (hBC s (hs1 s hs) y).2 i m hm a
      (ball_subset_closedBall ha)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact A.continuous_kernelOp_levi_deriv hN' (hts s hs).1 (hs1 s hs) (A.z i) m hat

/-- **Uniform chart bounds and continuity in `y` of the chart derivatives of the Levi kernel**, to order `ℓ`, for
`N ≥ n/2 + ℓ + 2` and `t ∈ (0, 1)`. -/
theorem leviKernel_chart_bounds [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ + 2 ≤ N) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (i : A.ι) :
    ∃ C : ℝ, ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      (∀ y, ‖iteratedFDeriv ℝ m (fun a' => A.leviKernel t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a‖ ≤ C)
      ∧ Continuous (fun y => iteratedFDeriv ℝ m
          (fun a' => A.leviKernel t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a) := by
  have hNℓ : (n : ℝ) / 2 + ℓ ≤ N := by linarith
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨CH, hCH⟩ := A.kernel_deriv_bound_ball ht.1 i ℓ
  obtain ⟨CW, hCW⟩ := A.levi_conv_kernel_isCBound ℓ hNℓ
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  refine ⟨CH + CW, fun m hm a ha => ?_⟩
  have hat : a ∈ κ.target := A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r i])
  have hU := (isOpen_extChartAt_target (A.z i)).mem_nhds hat
  have hHs : ∀ y, ContDiffAt ℝ m (fun a' => A.kernel t (κ.symm a') y) a := fun y => by
    obtain ⟨i', hyi'⟩ := A.exists_mem_source y
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    have h := (A.contDiffOn_kernel_chart (A.z i) i').comp
      (f := fun a : Fin n → ℝ => ((t, a, κi' y) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) fun a ha => ⟨ht.1, ha, κi'.map_source hyi'⟩
    have h' : ContDiffOn ℝ ∞ (fun a' => A.kernel t (κ.symm a') y) κ.target :=
      h.congr fun a _ => by simp only [Function.comp_apply]; rw [κi'.left_inv hyi']
    exact (h'.contDiffAt hU).of_le (by exact_mod_cast le_top)
  have hWs : ∀ y, ContDiffAt ℝ m (fun a' => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t (κ.symm a') y) a := fun y =>
    ((contDiffOn_comp_chart_symm (k := (ℓ : ℕ∞)) (hCW y t ht1).1 (A.z i)).contDiffAt hU).of_le (by exact_mod_cast hm)
  have heq : ∀ y, iteratedFDeriv ℝ m (fun a' => A.leviKernel t (κ.symm a') y) a =
      iteratedFDeriv ℝ m (fun a' => A.kernel t (κ.symm a') y) a -
        iteratedFDeriv ℝ m (fun a' => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
          (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t (κ.symm a') y) a := fun y => by
    rw [← iteratedFDeriv_sub_apply (hHs y) (hWs y)]; rfl
  refine ⟨fun y => ?_, ?_⟩
  · rw [heq y]
    exact (norm_sub_le _ _).trans (add_le_add (hCH m hm y a (ball_subset_closedBall ha))
      ((hCW y t ht1).2.1 i m hm a (ball_subset_closedBall ha)))
  · rw [show (fun y => iteratedFDeriv ℝ m (fun a' => A.leviKernel t (κ.symm a') y) a) = _ from funext heq]
    exact (A.continuous_kernel_deriv ht.1 (A.z i) m hat).sub
      (A.continuous_levi_conv_kernel_deriv' ℓ hNℓ ht1 i hm ha)

end ParametrixAtlas

end Lightlike
