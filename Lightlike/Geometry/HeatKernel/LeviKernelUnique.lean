import Mathlib
import Lightlike.Geometry.HeatKernel.SolutionOperator
import Lightlike.Spacetime.LaplaceBeltrami.Green

/-!
# The Levi kernel does not depend on the parametrix

For two parametrix atlases `A`, `A'` of orders `N, N' ≥ n/2 + 2` on the same compact Riemannian manifold, the Levi
kernels agree: `K^A(t, x, y) = K^{A'}(t, x, y)` for `t ∈ (0, 1)` (`Lightlike.ParametrixAtlas.leviKernel_unique`). For
smooth `f` both solution operators `S_t f` solve the heat equation with initial value `f`
(`Lightlike.ParametrixAtlas.solOp_heat`, `Lightlike.ParametrixAtlas.leviKernel_delta`), so their difference vanishes by
uniqueness (`Lightlike.heat_unique`); a continuous function orthogonal to all smooth functions vanishes
(`ae_eq_zero_of_integral_contMDiff_smul_eq_zero`). This is how the heat kernel becomes independent of the order `N` of
the parametrix, hence smooth.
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

omit [T2Space M] in
/-- **A `C^ℓ` function has a `C^ℓ` bound in the atlas charts.** -/
theorem exists_isCBound [CompactSpace M] {ℓ : ℕ} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f) :
    ∃ B : ℝ, A.IsCBound ℓ f B := by
  have hb : ∀ i : A.ι, ∃ B : ℝ, ∀ j ≤ ℓ,
      ∀ p ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ j (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p‖ ≤ B := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    have hBt : closedBall (κ (A.z i)) (A.ρ i) ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
    have hcd := contDiffOn_comp_chart_symm (k := (ℓ : ℕ∞)) hf (A.z i)
    have hc : ContinuousOn (fun p => ∑ j ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ j (f ∘ κ.symm) p‖) κ.target :=
      continuousOn_finsetSum _ fun j hj =>
        ((hcd.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
          (isOpen_extChartAt_target _).uniqueDiffOn).congr
          fun q hq => (iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target _) hq).symm).norm
    obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc.mono hBt)
    refine ⟨B, fun j hj p hp => ?_⟩
    have h := hB p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    exact (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (f ∘ κ.symm) p‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans h
  choose B hB using hb
  exact ⟨∑ i, |B i|, fun i j hj p hp => (hB i j hj p hp).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩

omit [T2Space M] in
/-- **`C^ℓ` bounds add over differences.** -/
theorem isCBound_sub {ℓ : ℕ} {f g : M → ℝ} {B C : ℝ} (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f)
    (hg : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ g) (hfB : A.IsCBound ℓ f B) (hgC : A.IsCBound ℓ g C) :
    A.IsCBound ℓ (fun x => f x - g x) (B + C) := by
  intro i j hj p hp
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  have hpt : p ∈ κ.target := A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hU := (isOpen_extChartAt_target (A.z i)).mem_nhds hpt
  have hfc := ((contDiffOn_comp_chart_symm (k := (ℓ : ℕ∞)) hf (A.z i)).contDiffAt hU).of_le
    (m := (j : WithTop ℕ∞)) (by exact_mod_cast hj)
  have hgc := ((contDiffOn_comp_chart_symm (k := (ℓ : ℕ∞)) hg (A.z i)).contDiffAt hU).of_le
    (m := (j : WithTop ℕ∞)) (by exact_mod_cast hj)
  have heq : (fun x => f x - g x) ∘ κ.symm = (f ∘ κ.symm) - (g ∘ κ.symm) := rfl
  rw [heq, iteratedFDeriv_sub_apply hfc hgc]
  exact (norm_sub_le _ _).trans (add_le_add (hfB i j hj p hp) (hgC i j hj p hp))

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Levi kernel is continuous in the second variable.** -/
theorem continuous_leviKernel_snd [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (x : M) : Continuous (fun y => A.leviKernel t x y) := by
  have hkc : Continuous fun y => A.kernel t x y :=
    continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
      (f := fun y : M => ((t, x, y) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun _ _ => ⟨ht.1, mem_univ _⟩)
  exact hkc.sub (A.continuous_levi_conv_kernel_snd hN ht x)

/-- **Bounds of the solution operator**: `|S_t f(x)| ≤ C` for `t ∈ (0, 1]`, and `S_t f` has a `C²` bound uniform in
`t ∈ (0, 1]` when `f` is `C²`. -/
theorem solOp_bounds [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, (∀ x, |A.solOp t f x| ≤ C) ∧ A.IsCBound 2 (A.solOp t f) C := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hfc : Continuous f := hf.continuous
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨Bf2, hBf2⟩ := A.exists_isCBound hf
  obtain ⟨C0, hC0⟩ := A.integral_abs_kernel_right_le
  obtain ⟨CW, hCW0, hCW⟩ := A.abs_levi_conv_kernel_le hN'
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound 2
  obtain ⟨CV, hCV⟩ := A.corrOp_props hN hfc
  set B := max Bf 0 with hB
  have hfB : ∀ y, |f y| ≤ B := fun y => by
    have := hBf y (mem_univ _); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set C := max (B * (max C0 0 + CW * μ.real univ)) 0 + max (Cop * Bf2 + CV) 0 with hC
  refine ⟨C, by positivity, fun t ht => ⟨fun x => ?_, ?_⟩⟩
  · have hKc := A.continuous_leviKernel_snd hN ht x
    have hkc : Continuous fun y => A.kernel t x y :=
      continuousOn_univ.1 (A.contMDiffOn_kernel.continuousOn.comp
        (f := fun y : M => ((t, x, y) : ℝ × M × M))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ => ⟨ht.1, mem_univ _⟩)
    have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
      hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    have hpt : ∀ y, |A.leviKernel t x y * f y| ≤ (|A.kernel t x y| + CW) * B := fun y => by
      rw [abs_mul]
      refine mul_le_mul ?_ (hfB y) (abs_nonneg _) (by positivity)
      simp only [leviKernel]
      refine (abs_sub _ _).trans (add_le_add le_rfl ((hCW t ht x y).trans ?_))
      calc CW * t ^ ((N : ℝ) - n / 2 + 1) ≤ CW * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one ht.1.le ht.2 (by linarith)) hCW0
        _ = CW := mul_one _
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |A.leviKernel t x y * f y| ∂μ ≤ ∫ y, (|A.kernel t x y| + CW) * B ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
            (((hkc.abs.add continuous_const).mul continuous_const).integrable_of_hasCompactSupport
              (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)))
            (Eventually.of_forall hpt)
      _ = B * ((∫ y, |A.kernel t x y| ∂μ) + CW * μ.real univ) := by
          rw [MeasureTheory.integral_mul_const, integral_add (hcpt hkc.abs) (integrable_const _),
            MeasureTheory.integral_const,
            smul_eq_mul]; ring
      _ ≤ B * (max C0 0 + CW * μ.real univ) := by
          gcongr; exact (hC0 t ht x).trans (le_max_left _ _)
      _ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  · have hKs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (2 : ℕ) (A.kernelOp t f) :=
      (A.contMDiff_kernelOp ht.1 hfc).of_le (by norm_num)
    have hVs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (2 : ℕ) (A.corrOp t f) := (hCV t ht).1
    have h := A.isCBound_sub hKs hVs (hCop t ht f hf Bf2 hBf2) (hCV t ht).2.1
    have hSeq : A.solOp t f = fun x => A.kernelOp t f x - A.corrOp t f x := funext (A.solOp_eq hN hfc ht)
    rw [hSeq]
    intro i j hj p hp
    exact (h i j hj p hp).trans ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))

/-- **The Levi kernel does not depend on the parametrix**: for atlases `A`, `A'` of orders `N, N' ≥ n/2 + 2`,
`K^A(t, x, y) = K^{A'}(t, x, y)` for `t ∈ (0, 1)`. -/
theorem leviKernel_unique [CompactSpace M] {N' : ℕ} (A' : ParametrixAtlas hR N') (hN : (n : ℝ) / 2 + 2 ≤ N)
    (hN' : (n : ℝ) / 2 + 2 ≤ N') {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x y : M) :
    A.leviKernel t x y = A'.leviKernel t x y := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  set g := NondegMetric.ofRiemannian hR with hg
  -- step 1: the solution operators agree on smooth functions
  have hS : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ f → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      A.solOp t f x = A'.solOp t f x := by
    intro f hf
    have hf2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f := hf.of_le (by norm_num)
    have hfc : Continuous f := hf.continuous
    set u : ℝ → M → ℝ := fun t x => if t = 0 then 0 else A.solOp t f x - A'.solOp t f x with hu
    set u' : ℝ → M → ℝ := fun t x => -g.laplaceBeltrami (u t) x with hu'
    have huS : ∀ t, t ≠ 0 → u t = fun x => A.solOp t f x - A'.solOp t f x := fun t ht0 =>
      funext fun x => by simp only [hu, ht0, ↓reduceIte]
    have hC2 : ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (u t) := fun t ht => by
      rw [huS t ht.1.ne']
      exact (A.solOp_heat hN hfc ht).1.sub (A'.solOp_heat hN' hfc ht).1
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t := by
      intro t ht x
      obtain ⟨D, hD, hDeq⟩ := (A.solOp_heat hN hfc ht).2 x
      obtain ⟨D', hD', hDeq'⟩ := (A'.solOp_heat hN' hfc ht).2 x
      have hev : (fun s => u s x) =ᶠ[𝓝 t] fun s => A.solOp s f x - A'.solOp s f x :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht.1) fun s hs => by
          simp only [hu, (show (0 : ℝ) < s from hs).ne', ↓reduceIte]
      have hΔ : u' t x = D - D' := by
        simp only [hu', huS t ht.1.ne']
        rw [laplaceBeltrami_sub_ofRiemannian (A.solOp_heat hN hfc ht).1 (A'.solOp_heat hN' hfc ht).1 x]
        linarith
      rw [hΔ]; exact (hD.sub hD').congr_of_eventuallyEq hev
    obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf2
    obtain ⟨CS', hCS0', hCS'⟩ := A'.solOp_bounds hN' hf2
    obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
    obtain ⟨CL', hCL0', hCL'⟩ := A'.abs_laplaceBeltrami_le
    have hu0 := fun ε (hε : (0 : ℝ) < ε) => A.leviKernel_delta hN hfc ε hε
    have hu0' := fun ε (hε : (0 : ℝ) < ε) => A'.leviKernel_delta hN' hfc ε hε
    have hres := heat_unique hR (u := u) (u' := u') (T := 1)
      (fun t ht => by
        by_cases ht0 : t = 0
        · simp only [hu, ht0, ↓reduceIte]; exact continuous_const
        · rw [huS t ht0]
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
          exact (A.solOp_heat hN hfc ht').1.continuous.sub (A'.solOp_heat hN' hfc ht').1.continuous)
      (fun x t ht => by
        by_cases ht0 : t = 0
        · subst ht0
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨a, ha, haδ⟩ := hu0 (ε / 3) (by linarith)
          obtain ⟨a', ha', haδ'⟩ := hu0' (ε / 3) (by linarith)
          refine ⟨min a a', lt_min ha ha', fun s hs hds => ?_⟩
          rw [Real.dist_eq, sub_zero] at hds
          simp only [hu, ↓reduceIte, Real.dist_eq, sub_zero]
          by_cases hs0 : s = 0
          · simp only [hs0, ↓reduceIte, abs_zero]; exact hε
          · simp only [hs0, ↓reduceIte]
            have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            rw [abs_of_pos hspos] at hds
            have h1 := haδ s ⟨hspos, hds.trans_le (min_le_left _ _)⟩ x
            have h2 := haδ' s ⟨hspos, hds.trans_le (min_le_right _ _)⟩ x
            simp only [solOp]
            calc |(∫ y, A.leviKernel s x y * f y ∂μ) - ∫ y, A'.leviKernel s x y * f y ∂μ|
                ≤ |(∫ y, A.leviKernel s x y * f y ∂μ) - f x| + |(∫ y, A'.leviKernel s x y * f y ∂μ) - f x| := by
                  rw [show (∫ y, A.leviKernel s x y * f y ∂μ) - ∫ y, A'.leviKernel s x y * f y ∂μ =
                    ((∫ y, A.leviKernel s x y * f y ∂μ) - f x) - ((∫ y, A'.leviKernel s x y * f y ∂μ) - f x) by
                      ring]
                  exact abs_sub _ _
              _ < ε := by linarith
        · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
          exact (hd t ht' x).continuousAt.continuousWithinAt)
      (fun t₁ _ => ⟨CS + CS', fun t ht x => by
        by_cases ht0 : t = 0
        · simp only [hu, ht0, ↓reduceIte, abs_zero]; positivity
        · simp only [hu, ht0, ↓reduceIte]
          have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), by linarith [ht.2]⟩
          exact (abs_sub _ _).trans (add_le_add ((hCS t ht1).1 x) ((hCS' t ht1).1 x))⟩)
      (fun t ht => (g.continuous_laplaceBeltrami (hC2 t ht)).neg)
      (fun a b ha hb => ⟨CL * CS + CL' * CS', fun t ht x => by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.le⟩
        simp only [hu', abs_neg]
        rw [huS t ht'.1.ne', laplaceBeltrami_sub_ofRiemannian (A.solOp_heat hN hfc ht').1
          (A'.solOp_heat hN' hfc ht').1 x]
        exact (abs_sub _ _).trans (add_le_add (hCL _ (A.solOp_heat hN hfc ht').1 _ (hCS t ht1).2 x)
          (hCL' _ (A'.solOp_heat hN' hfc ht').1 _ (hCS' t ht1).2 x))⟩)
      (fun x => by simp only [hu, ↓reduceIte])
      hC2 hd (fun t _ x => by simp only [hu']; ring)
    intro t ht x
    have := hres t ⟨ht.1.le, ht.2⟩ x
    simp only [hu, ht.1.ne', ↓reduceIte] at this
    linarith
  -- step 2: a continuous function orthogonal to all smooth functions vanishes
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  set φ : M → ℝ := fun y => A.leviKernel t x y - A'.leviKernel t x y with hφ
  have hKc := A.continuous_leviKernel_snd hN ht1 x
  have hKc' := A'.continuous_leviKernel_snd hN' ht1 x
  have hφc : Continuous φ := hKc.sub hKc'
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, Fin n → ℝ) (μ := μ) (f := φ)
    hφc.locallyIntegrable fun ψ hψ _ => by
      have hψc : Continuous ψ := hψ.continuous
      have h := hS ψ hψ t ht x
      simp only [solOp] at h
      simp only [hφ, smul_eq_mul, mul_sub]
      rw [integral_sub (f := fun y => ψ y * A.leviKernel t x y) (g := fun y => ψ y * A'.leviKernel t x y)
        (hcpt (hψc.mul hKc)) (hcpt (hψc.mul hKc'))]
      rw [sub_eq_zero]
      calc ∫ y, ψ y * A.leviKernel t x y ∂μ = ∫ y, A.leviKernel t x y * ψ y ∂μ :=
            integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
        _ = ∫ y, A'.leviKernel t x y * ψ y ∂μ := h
        _ = _ := integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have heq := (Continuous.ae_eq_iff_eq μ hφc continuous_const).1 hae
  have := congrFun heq y
  simp only [hφ] at this
  linarith

end ParametrixAtlas

end Lightlike
