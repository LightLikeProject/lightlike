import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelUnique

/-!
# The Levi kernel is smooth in the first variable

For a parametrix of order `N ≥ n/2 + ℓ`, Levi's correction `x ↦ (H # Φ)(t, x, y)` is `C^ℓ`
(`Lightlike.ParametrixAtlas.contMDiff_levi_conv_kernel`): the derivatives fall on the parametrix operators, bounded on
`C^ℓ` uniformly in time (`Lightlike.ParametrixAtlas.kernelOp_isCBound`), and the Volterra series is `C^ℓ` with a
uniform bound (`Lightlike.ParametrixAtlas.levi_series_isCBound`). Since the Levi kernel does not depend on the order of
the parametrix (`Lightlike.ParametrixAtlas.leviKernel_unique`), `x ↦ K(t, x, y)` is `C^ℓ` for every `ℓ`, hence smooth
(`Lightlike.ParametrixAtlas.contMDiff_leviKernel_fst`).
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

/-- **Levi's correction is `C^ℓ` in `x` with a `C^ℓ` bound uniform in `t` and `y`**, for a parametrix of order
`N ≥ n/2 + ℓ`, and its chart derivatives are the time integrals of those of the parametrix operators. -/
theorem levi_conv_kernel_isCBound [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) :
    ∃ C : ℝ, ∀ y : M, ∀ t ∈ Ioc (0 : ℝ) 1,
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) ∧
    A.IsCBound ℓ (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) C ∧
    ∀ i : A.ι, ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      iteratedFDeriv ℝ m (fun a => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
        (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) a =
      ∫ s in Ioo 0 t, iteratedFDeriv ℝ m (fun a => A.kernelOp (t - s)
        (fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound ℓ hN
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound ℓ
  refine ⟨max (Cop * BC) 0, fun y t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  set f : ℝ → M → ℝ := fun s z => Φ s z y with hf
  have hfm : ∀ s ∈ Ioo 0 t, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (f s) := fun s hs => (hBC s (hs1 s hs) y).1
  have hfc : ∀ s ∈ Ioo 0 t, Continuous (f s) := fun s hs => continuous_of_continuousOn_leviDom' hΦc (hs1 s hs) y
  have hKb : ∀ s ∈ Ioo 0 t, A.IsCBound ℓ (A.kernelOp (t - s) (f s)) (Cop * BC) := fun s hs =>
    hCop (t - s) (hts s hs) (f s) (hfm s hs) BC (hBC s (hs1 s hs) y).2
  have hW : ∀ x, levi_conv μ A.kernel Φ t x y = ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x := fun x => by
    rw [levi_conv, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
    rfl
  have hchart : ∀ i : A.ι,
      ContDiffOn ℝ ℓ (fun a => ∫ s in Ioo 0 t,
        A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a))
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      (∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (fun a => ∫ s in Ioo 0 t,
          A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a)) a‖ ≤ max (Cop * BC) 0) ∧
      ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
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
    have hB0 : 0 ≤ max (Cop * BC) 0 := le_max_right _ _
    have hgs : ∀ s, ContDiffOn ℝ ℓ (fun a => g a s) V := fun s => by
      by_cases hs : s ∈ Ioo 0 t
      · simp only [hg, hs, ite_true]
        exact ((contDiffOn_comp_chart_symm (A.contMDiff_kernelOp (hts s hs).1 (hfc s hs)) (A.z i)).of_le
          (by exact_mod_cast le_top)).mono hVt
      · simp only [hg, hs, ite_false]; exact contDiffOn_const
    have hgd : ∀ s ∈ Ioo 0 t, ∀ m, ∀ a ∈ V, iteratedFDerivWithin ℝ m (fun a => g a s) V a =
        iteratedFDeriv ℝ m (fun a => A.kernelOp (t - s) (f s) (κ.symm a)) a := fun s hs m a ha => by
      simp only [hg, hs, ite_true]
      exact iteratedFDerivWithin_of_isOpen m hVo ha
    have hgb : ∀ m ≤ ℓ, ∀ s, ∀ a ∈ V, ‖iteratedFDerivWithin ℝ m (fun a => g a s) V a‖ ≤ max (Cop * BC) 0 := by
      intro m hm s a ha
      by_cases hs : s ∈ Ioo 0 t
      · rw [hgd s hs m a ha]; exact (hKb s hs i m hm a (ball_subset_closedBall ha)).trans (le_max_left _ _)
      · simp only [hg, hs, ite_false]
        rw [iteratedFDerivWithin_of_isOpen m hVo ha, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        exact hB0
    have hgm : ∀ m ≤ ℓ, ∀ a ∈ V, AEStronglyMeasurable (fun s => iteratedFDerivWithin ℝ m (fun a => g a s) V a)
        (volume.restrict (Ioo (0 : ℝ) t)) := fun m _ a ha =>
      ((A.continuousOn_kernelOp_deriv_time hΦc hΦb ht y (A.z i) m (hVt ha)).aestronglyMeasurable
        measurableSet_Ioo).congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hgd s hs m a ha).symm)
    have hint : Integrable (fun _ : ℝ => max (Cop * BC) 0) (volume.restrict (Ioo (0 : ℝ) t)) :=
      integrableOn_const (by simp)
    have hfeq : (fun a => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) (κ.symm a)) =
        fun a => ∫ s in Ioo 0 t, g a s :=
      funext fun a => setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [hg, hs, ite_true]
    have hgb' : ∀ m ≤ ℓ, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ a ∈ V,
        ‖iteratedFDerivWithin ℝ m (fun a => g a s) V a‖ ≤ max (Cop * BC) 0 := fun m hm =>
      Eventually.of_forall fun s a ha => hgb m hm s a ha
    have hF := contDiffOn_integral_of_dominated (ν := volume.restrict (Ioo (0 : ℝ) t)) hVo
      (Eventually.of_forall hgs) hgm hint hgb'
    refine ⟨hfeq ▸ hF, fun m hm a ha => ?_, fun m hm a ha => ?_⟩
    swap
    · rw [hfeq, ← iteratedFDerivWithin_of_isOpen m hVo ha,
        iteratedFDerivWithin_integral_of_dominated hVo (Eventually.of_forall hgs) hgm hint hgb' hm ha]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => hgd s hs m a ha
    rw [hfeq, ← iteratedFDerivWithin_of_isOpen m hVo ha]
    refine (norm_iteratedFDerivWithin_integral_le hVo (Eventually.of_forall hgs) hgm hint hgb' hm ha).trans ?_
    rw [MeasureTheory.integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le ht0.le, sub_zero]
    calc t * max (Cop * BC) 0 ≤ 1 * max (Cop * BC) 0 := mul_le_mul_of_nonneg_right ht.2 hB0
      _ = _ := one_mul _
  have hWfun : (fun x => levi_conv μ A.kernel Φ t x y) = fun x => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x :=
    funext hW
  obtain ⟨hWs, hWb⟩ := A.contMDiff_isCBound_of_ball (ℓ := ℓ)
    (f := fun x => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) x)
    (C := max (Cop * BC) 0) (fun i => (hchart i).1) (fun i => (hchart i).2.1)
  refine ⟨hWfun ▸ hWs, hWfun ▸ hWb, fun i m hm a ha => ?_⟩
  rw [show (fun a => levi_conv μ A.kernel Φ t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) =
      fun a => ∫ s in Ioo 0 t, A.kernelOp (t - s) (f s) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) from
      funext fun a => hW _]
  exact (hchart i).2.2 m hm a ha

/-- **Levi's correction is `C^ℓ` in `x`** for a parametrix of order `N ≥ n/2 + ℓ`. -/
theorem contMDiff_levi_conv_kernel [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) (y : M) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) := by
  obtain ⟨C, hC⟩ := A.levi_conv_kernel_isCBound ℓ hN
  exact (hC y t ht).1

/-- **The Levi kernel is smooth in the first variable**: for `N ≥ n/2 + 2`, `t ∈ (0, 1)` and `y`,
`x ↦ K(t, x, y)` is smooth. -/
theorem contMDiff_leviKernel_fst [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (y : M) : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A.leviKernel t x y) := by
  rw [contMDiff_infty]
  intro ℓ
  obtain ⟨A'⟩ := exists_parametrixAtlas hR (n + ℓ + 2)
  have hN' : (n : ℝ) / 2 + 2 ≤ ((n + ℓ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hNℓ : (n : ℝ) / 2 + ℓ ≤ ((n + ℓ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfun : (fun x => A.leviKernel t x y) = fun x => A'.leviKernel t x y :=
    funext fun x => A.leviKernel_unique A' hN hN' ht x y
  rw [hfun]
  have hHs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A'.kernel t x y) := by
    show ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => ∑ i, A'.term i t x y)
    exact contMDiff_finsetSum fun i _ => A'.contMDiff_term_left i ht.1 y
  exact (hHs.of_le (by exact_mod_cast le_top)).sub (A'.contMDiff_levi_conv_kernel ℓ hNℓ y ⟨ht.1, ht.2.le⟩)

end ParametrixAtlas

end Lightlike
