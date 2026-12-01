import Mathlib
import Lightlike.Geometry.HeatKernel.LeviCBound
import Lightlike.Geometry.HeatKernel.KernelOpLaplacian

/-!
# The Laplacian of Levi's correction term

For the manifold parametrix `H` of order `N ≥ n/2 + 2` and its Volterra series `Φ`, the correction term
`W(t, x) = (H # Φ)(t, x, y) = ∫₀ᵗ (K_{t−s} Φ(s, ·, y))(x) ds` is `C²` in `x`, and
`Δ_x W(t, x) = ∫₀ᵗ Δ_x (K_{t−s} Φ(s, ·, y))(x) ds` (`Lightlike.ParametrixAtlas.laplaceBeltrami_levi_conv_kernel`): the
derivatives fall on the parametrix operators, bounded on `C²` uniformly in the time by
`Lightlike.ParametrixAtlas.kernelOp_isCBound`, since `Φ(s, ·, y)` is `C²` with a uniform bound
(`Lightlike.ParametrixAtlas.levi_series_isCBound`). This is the Laplacian half of Duhamel's formula (Liu Bo,
*Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115, read).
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

/-- **The chart derivatives of `K_{t−s} f_s` are continuous in `s`**, for a kernel `Q` continuous and bounded on
`(0, 1] × M × M`, `f_s = Q(s, ·, y)`. -/
theorem continuousOn_kernelOp_deriv_time [CompactSpace M] {Q : ℝ → M → M → ℝ}
    (hQc : ContinuousOn (fun p : ℝ × M × M => Q p.1 p.2.1 p.2.2) (leviDom M)) {BQ : ℝ}
    (hQb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ BQ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (y : M) (x₀ : M) (m : ℕ)
    {a : Fin n → ℝ} (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ContinuousOn (fun s => iteratedFDeriv ℝ m
      (fun a' => A.kernelOp (t - s) (fun z => Q s z y) ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a')) a) (Ioo 0 t) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hfc : ∀ s ∈ Ioo 0 t, Continuous fun z => Q s z y := fun s hs =>
    continuous_of_continuousOn_leviDom' hQc (hs1 s hs) y
  intro s₀ hs₀
  refine ContinuousAt.continuousWithinAt ?_
  -- the time interval around `t - s₀`
  set τ₁ := (t - s₀) / 2 with hτ₁
  have hτ₁0 : 0 < τ₁ := by linarith [hs₀.2]
  obtain ⟨δ, hδ, -, hCb, hform⟩ := A.iteratedFDeriv_kernelOp_chart (τ₂ := t) hτ₁0 x₀ ha
  obtain ⟨C, hC⟩ := hCb m
  set S := Ioo (0 : ℝ) ((t + s₀) / 2) with hS
  have hSo : IsOpen S := isOpen_Ioo
  have hs₀S : s₀ ∈ S := ⟨hs₀.1, by linarith [hs₀.2]⟩
  have hSt : ∀ s ∈ S, s ∈ Ioo 0 t := fun s hs => ⟨hs.1, by linarith [hs.2, hs₀.2]⟩
  have hSτ : ∀ s ∈ S, t - s ∈ Icc τ₁ t := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hfun : ∀ s ∈ S, iteratedFDeriv ℝ m (fun a' => A.kernelOp (t - s) (fun z => Q s z y) (κ.symm a')) a =
      ∫ z, Q s z y • iteratedFDeriv ℝ m (fun a' => A.kernel (t - s) (κ.symm a') z) a ∂μ := fun s hs =>
    hform (t - s) (hSτ s hs) (hfc s (hSt s hs)) m a (mem_ball_self hδ)
  have hcont : ContinuousOn (fun s => ∫ z, Q s z y • iteratedFDeriv ℝ m
      (fun a' => A.kernel (t - s) (κ.symm a') z) a ∂μ) S := by
    refine continuousOn_of_dominated (bound := fun _ => BQ * C) (fun s hs => ?_) (fun s hs => ?_)
      (integrable_const _) (Eventually.of_forall fun z => ?_)
    · exact ((hfc s (hSt s hs)).smul (A.continuous_kernel_deriv (by linarith [(hSτ s hs).1]) x₀ m ha)).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hQb s (hs1 s (hSt s hs)) z y) (hC m le_rfl (t - s) (hSτ s hs) z a (mem_ball_self hδ))
        (norm_nonneg _) ((abs_nonneg _).trans (hQb s (hs1 s (hSt s hs)) z y))
    · have h1 : ContinuousOn (fun s => Q s z y) S :=
        hQc.comp (f := fun s : ℝ => ((s, z, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
          fun s hs => ⟨hs1 s (hSt s hs), mem_univ _⟩
      have h2 : ContinuousOn (fun s => iteratedFDeriv ℝ m (fun a' => A.kernel (t - s) (κ.symm a') z) a) S :=
        (A.continuousOn_kernel_deriv x₀ m ha).comp (f := fun s : ℝ => ((t - s, z) : ℝ × M))
          (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨show 0 < t - s by linarith [(hSτ s hs).1], mem_univ _⟩
      exact h1.smul h2
  refine ((hcont.continuousAt (hSo.mem_nhds hs₀S))).congr ?_
  exact Filter.eventually_of_mem (hSo.mem_nhds hs₀S) fun s hs => (hfun s hs).symm

/-- **Levi's correction term is `C²` in `x`, and its Laplacian is the integral of the Laplacians**: for
`N ≥ n/2 + 2`, `t ∈ (0, 1]` and `y`, `x ↦ (H # Φ)(t, x, y)` is `C²` on `M` and
`Δ_x (H # Φ)(t, x, y) = ∫₀ᵗ Δ_x (K_{t−s} Φ(s, ·, y))(x) ds`. -/
theorem laplaceBeltrami_levi_conv_kernel [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) :
    ∃ C : ℝ, ∀ y : M, ∀ t ∈ Ioc (0 : ℝ) 1,
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) ∧
    A.IsCBound 2 (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) C ∧
    (∀ x : M, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv
        (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) x =
      ∫ s in Ioo 0 t, (NondegMetric.ofRiemannian hR).laplaceBeltrami
        (A.kernelOp (t - s) fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y) x) ∧
    ∀ i : A.ι, ∀ m ≤ 2, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      iteratedFDeriv ℝ m (fun a => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) a =
      ∫ s in Ioo 0 t, iteratedFDeriv ℝ m (fun a => A.kernelOp (t - s)
        (fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound 2 (by exact_mod_cast hN)
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound 2
  refine ⟨Cop * BC, fun y t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  set f : ℝ → M → ℝ := fun s z => Φ s z y with hf
  have hfm : ∀ s ∈ Ioo 0 t, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (2 : ℕ) (f s) := fun s hs => (hBC s (hs1 s hs) y).1
  have hfc : ∀ s ∈ Ioo 0 t, Continuous (f s) := fun s hs => (hfm s hs).continuous
  have hKb : ∀ s ∈ Ioo 0 t, A.IsCBound 2 (A.kernelOp (t - s) (f s)) (Cop * BC) := fun s hs =>
    hCop (t - s) (hts s hs) (f s) (hfm s hs) BC (hBC s (hs1 s hs) y).2
  have hW : ∀ x, levi_conv μ A.kernel Φ t x y = ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x := fun x => by
    rw [levi_conv, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
    rfl
  -- the chart statement on every open chart ball
  have hchart : ∀ i : A.ι,
      ContDiffOn ℝ (2 : ℕ) (fun a => ∫ s in Ioo 0 t,
        A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a))
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      (∀ m ≤ 2, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (fun a => ∫ s in Ioo 0 t,
          A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a‖ ≤ Cop * BC) ∧
      (∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))
          (fun a => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a =
        ∫ s in Ioo 0 t, coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))
          (fun a => A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a) ∧
      ∀ m ≤ 2, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        iteratedFDeriv ℝ m (fun a => ∫ s in Ioo 0 t,
          A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a =
        ∫ s in Ioo 0 t, iteratedFDeriv ℝ m
          (fun a => A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    set V := ball (κ (A.z i)) (A.ρ i) with hV
    have hVo : IsOpen V := isOpen_ball
    have hVt : V ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_ball, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
    set g : (Fin n → ℝ) → ℝ → ℝ := fun a s => if s ∈ Ioo 0 t then A.kernelOp (t - s) (f s) (κ.symm a) else 0
      with hg
    have hB0 : 0 ≤ Cop * BC := by
      obtain ⟨s, hs⟩ : (Ioo (0 : ℝ) t).Nonempty := nonempty_Ioo.2 ht0
      exact (norm_nonneg _).trans (hKb s hs i 0 (Nat.zero_le _) _ (mem_closedBall_self (A.ρ_pos i).le))
    have hgs : ∀ s, ContDiffOn ℝ (2 : ℕ) (fun a => g a s) V := fun s => by
      by_cases hs : s ∈ Ioo 0 t
      · simp only [hg, hs, ite_true]
        exact ((contDiffOn_comp_chart_symm (A.contMDiff_kernelOp (hts s hs).1 (hfc s hs)) (A.z i)).of_le
          (by norm_num)).mono hVt
      · simp only [hg, hs, ite_false]; exact contDiffOn_const
    have hgd : ∀ s ∈ Ioo 0 t, ∀ m, ∀ a ∈ V, iteratedFDerivWithin ℝ m (fun a => g a s) V a =
        iteratedFDeriv ℝ m (fun a => A.kernelOp (t - s) (f s) (κ.symm a)) a := fun s hs m a ha => by
      simp only [hg, hs, ite_true]
      exact iteratedFDerivWithin_of_isOpen m hVo ha
    have hgb : ∀ m ≤ 2, ∀ s, ∀ a ∈ V, ‖iteratedFDerivWithin ℝ m (fun a => g a s) V a‖ ≤ Cop * BC := by
      intro m hm s a ha
      by_cases hs : s ∈ Ioo 0 t
      · rw [hgd s hs m a ha]; exact hKb s hs i m hm a (ball_subset_closedBall ha)
      · simp only [hg, hs, ite_false]
        rw [iteratedFDerivWithin_of_isOpen m hVo ha, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        exact hB0
    have hgm : ∀ m ≤ 2, ∀ a ∈ V, AEStronglyMeasurable (fun s => iteratedFDerivWithin ℝ m (fun a => g a s) V a)
        (volume.restrict (Ioo (0 : ℝ) t)) := fun m _ a ha =>
      ((A.continuousOn_kernelOp_deriv_time hΦc hΦb ht y (A.z i) m (hVt ha)).aestronglyMeasurable
        measurableSet_Ioo).congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hgd s hs m a ha).symm)
    have hint : Integrable (fun _ : ℝ => Cop * BC) (volume.restrict (Ioo (0 : ℝ) t)) := integrableOn_const (by simp)
    have hfeq : (fun a => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) (κ.symm a)) =
        fun a => ∫ s in Ioo 0 t, g a s :=
      funext fun a => setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [hg, hs, ite_true]
    have hgb' : ∀ m ≤ 2, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ a ∈ V,
        ‖iteratedFDerivWithin ℝ m (fun a => g a s) V a‖ ≤ Cop * BC := fun m hm =>
      Eventually.of_forall fun s a ha => hgb m hm s a ha
    have hF := contDiffOn_integral_of_dominated (ν := volume.restrict (Ioo (0 : ℝ) t)) hVo
      (Eventually.of_forall hgs) hgm hint hgb'
    refine ⟨hfeq ▸ hF, fun m hm a ha => ?_, fun a ha => ?_, fun m hm a ha => ?_⟩
    · rw [hfeq, ← iteratedFDerivWithin_of_isOpen m hVo ha]
      refine (norm_iteratedFDerivWithin_integral_le hVo (Eventually.of_forall hgs) hgm hint hgb' hm ha).trans ?_
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le ht0.le, sub_zero]
      calc t * (Cop * BC) ≤ 1 * (Cop * BC) := mul_le_mul_of_nonneg_right ht.2 hB0
        _ = _ := one_mul _
    · have hgV := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike
      rw [hfeq, hgV.coordLaplacian_integral (ν := volume.restrict (Ioo (0 : ℝ) t)) hVo hVt hgs hF hgm hint
        (fun m hm s a ha => hgb m hm s a ha) ha]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [hg, hs, ite_true]
    · rw [hfeq, ← iteratedFDerivWithin_of_isOpen m hVo ha,
        iteratedFDerivWithin_integral_of_dominated hVo (Eventually.of_forall hgs) hgm hint hgb' hm ha]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => hgd s hs m a ha
  have hWfun : (fun x => levi_conv μ A.kernel Φ t x y) = fun x => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x :=
    funext hW
  obtain ⟨hWs, hWb⟩ := A.contMDiff_isCBound_of_ball (ℓ := 2)
    (f := fun x => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x) (C := Cop * BC) (fun i => (hchart i).1)
    (fun i => (hchart i).2.1)
  have hWs2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x) := hWs
  refine ⟨hWfun ▸ hWs2, hWfun ▸ hWb, fun x => ?_, fun i m hm a ha => ?_⟩
  swap
  · rw [show (fun a => levi_conv μ A.kernel Φ t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) =
      fun a => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) from
      funext fun a => hW _]
    exact (hchart i).2.2.2 m hm a ha
  obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball x
  rw [hWfun, (NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord hWs2 (A.z i) hxi,
    NondegMetric.laplaceCoord_eq_coordLaplacian]
  refine ((hchart i).2.2.1 _ hxb).trans (setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_)
  rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord
    ((A.contMDiff_kernelOp (hts s hs).1 (hfc s hs)).of_le (by norm_num)) (A.z i) hxi,
    NondegMetric.laplaceCoord_eq_coordLaplacian]
  rfl

end ParametrixAtlas

end Lightlike
