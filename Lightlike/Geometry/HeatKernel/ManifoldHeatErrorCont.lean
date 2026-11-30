import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorDeriv
import Lightlike.Geometry.HeatKernel.ChartHeatErrorJoint
import Lightlike.Geometry.HeatKernel.LeviVolterra

/-!
# Continuity of the heat error of the manifold parametrix

The heat error `R(t, x, y) = ∂ₜH + Δ_x H` of the manifold parametrix is jointly continuous on `(0, ∞) × M × M`
(`Lightlike.ParametrixAtlas.continuousOn_heatErr`) and `|R(t, x, y)| ≤ C t^{N − n/2}` on `(0, 1]`
(`Lightlike.ParametrixAtlas.abs_heatErr_le`). These are the hypotheses of the Levi construction
(`Lightlike.continuousOn_levi_series`, `Lightlike.levi_series_volterra`) with the remainder `R`.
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

/-- **The bound of the heat error**: `|R(t, x, y)| ≤ C t^{N − n/2}` on `(0, 1] × M × M`. -/
theorem abs_heatErr_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
    |A.heatErr t x y| ≤ C * t ^ ((N : ℝ) - n / 2) := by
  obtain ⟨C, hC⟩ := A.heatError_le
  refine ⟨max C 0, le_max_right _ _, fun t ht x y => ?_⟩
  obtain ⟨D, hD, hle⟩ := hC t ht x y
  rw [heatErr, hD.deriv]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht.1 _).le)

open scoped Classical in
omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- One summand of the heat error is continuous at every point of `(0, ∞) × M × M`. -/
theorem continuousAt_heatErr_term (j : A.ι) {p : ℝ × M × M} (hp : 0 < p.1) :
    ContinuousAt (fun p : ℝ × M × M => A.φ j p.2.2 *
      (if p.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
        A.chartErr j p.1 (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) p.2.2)
          (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) p.2.1) else 0)) p := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκ
  set cj := κ (A.z j) with hcj
  have hj := A.isChartParametrix j
  have hgj := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z j)).coord.toLightlike
  set Kφ := tsupport (A.φ j) with hKφ
  by_cases hy : p.2.2 ∈ Kφ
  swap
  · -- `φ_j` vanishes near `y`
    have hO : IsOpen {p' : ℝ × M × M | p'.2.2 ∈ Kφᶜ} :=
      (isClosed_tsupport _).isOpen_compl.preimage (continuous_snd.comp continuous_snd)
    refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (hO.mem_nhds hy) fun p' hp' => ?_)
    have h0 : A.φ j p'.2.2 = 0 := image_eq_zero_of_notMem_tsupport hp'
    simp only [h0, zero_mul]
  have hyS := A.subordinate j hy
  set Cj := κ.symm '' closedBall cj (A.r j - A.ρ j) with hCj
  have hCjsub : closedBall cj (A.r j - A.ρ j) ⊆ κ.target := fun q hq => A.mem_target_of_lt j (by
    rw [mem_closedBall, dist_eq_norm] at hq; linarith [A.ρ_pos j])
  have hCjc : IsCompact Cj := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z j)).mono hCjsub)
  have hCjs : Cj ⊆ κ.source := by rintro _ ⟨q, hq, rfl⟩; exact κ.map_target (hCjsub hq)
  -- the set of `y` in the chart ball of radius `ρ_j`
  set Bj := κ.source ∩ κ ⁻¹' ball cj (A.ρ j) with hBj
  have hBjo : IsOpen Bj :=
    (continuousOn_extChartAt (A.z j)).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  by_cases hx : p.2.1 ∈ Cj
  swap
  · -- off the support of `H_j` the summand vanishes near the point
    have hO : IsOpen {p' : ℝ × M × M | p'.2.1 ∈ Cjᶜ ∧ p'.2.2 ∈ Bj} :=
      (hCjc.isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_snd)).inter
        (hBjo.preimage (continuous_snd.comp continuous_snd))
    refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (hO.mem_nhds ⟨hx, hyS⟩) fun p' hp' => ?_)
    simp only
    split_ifs with hs
    · have hpρ : ‖κ p'.2.2 - cj‖ < A.ρ j := by
        have := hp'.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
      have hfar : A.r j - A.ρ j < ‖κ p'.2.1 - cj‖ := by
        by_contra hle; push Not at hle
        exact hp'.1 ⟨κ p'.2.1, by rw [mem_closedBall, dist_eq_norm]; exact hle, κ.left_inv hs⟩
      have hns : κ p'.2.1 - κ p'.2.2 ∉ tsupport (A.θ j) := fun hs' => by
        have h1 := A.θ_support j hs'
        rw [mem_closedBall, dist_zero_right] at h1
        have := norm_sub_le_norm_sub_add_norm_sub (κ p'.2.1) (κ p'.2.2) cj
        linarith
      have := hj.heatError_eq_zero (g := (NondegMetric.ofRiemannian hR).coordMetric (A.z j)) p'.1
        (q := (κ p'.2.2, κ p'.2.1)) hns
      simp only [chartErr] at this ⊢
      rw [this, mul_zero]
    · rw [mul_zero]
  -- the main case: a composition of continuous maps
  have hxs := hCjs hx
  have hev : (fun p : ℝ × M × M => A.φ j p.2.2 * (if p.2.1 ∈ κ.source then
      A.chartErr j p.1 (κ p.2.2) (κ p.2.1) else 0)) =ᶠ[𝓝 p]
        fun p => A.φ j p.2.2 * A.chartErr j p.1 (κ p.2.2) (κ p.2.1) := by
    have hO : IsOpen {p' : ℝ × M × M | p'.2.1 ∈ κ.source} :=
      (isOpen_extChartAt_source _).preimage (continuous_fst.comp continuous_snd)
    exact Filter.eventually_of_mem (hO.mem_nhds hxs) fun p' hp' => by
      simp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (show p'.2.1 ∈ κ.source from hp'))]
  refine ContinuousAt.congr ?_ hev.symm
  have hE := hj.contDiffOn_heatError_joint hgj
  have hmem : (p.1, (κ p.2.2, κ p.2.1)) ∈ Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - cj‖ < A.r j} := by
    refine ⟨hp, ?_⟩
    have := hyS.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this
    show ‖κ p.2.2 - cj‖ < A.r j
    linarith [A.ρ_lt_r j]
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - cj‖ < A.r j}) :=
    isOpen_Ioi.prod (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
  have hEc : ContinuousAt (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      deriv (fun s => A.H j s z.2.1 z.2.2) z.1 +
        coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z j)) (A.H j z.1 z.2.1) z.2.2)
      (p.1, (κ p.2.2, κ p.2.1)) :=
    hE.continuousOn.continuousAt (hopen.mem_nhds hmem)
  have hκy : ContinuousAt (fun p : ℝ × M × M => κ p.2.2) p :=
    ContinuousAt.comp (g := κ) (f := fun p : ℝ × M × M => p.2.2) (continuousAt_extChartAt' hyS.1)
      (continuous_snd.comp continuous_snd).continuousAt
  have hκx : ContinuousAt (fun p : ℝ × M × M => κ p.2.1) p :=
    ContinuousAt.comp (g := κ) (f := fun p : ℝ × M × M => p.2.1) (continuousAt_extChartAt' hxs)
      (continuous_fst.comp continuous_snd).continuousAt
  have hin : ContinuousAt (fun p : ℝ × M × M => ((p.1, (κ p.2.2, κ p.2.1)) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)))) p :=
    continuous_fst.continuousAt.prodMk (hκy.prodMk hκx)
  exact ((A.φ j).contMDiff.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt.mul
    (ContinuousAt.comp (g := fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      deriv (fun s => A.H j s z.2.1 z.2.2) z.1 +
        coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z j)) (A.H j z.1 z.2.1) z.2.2)
      (f := fun p : ℝ × M × M => ((p.1, (κ p.2.2, κ p.2.1)) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)))) hEc hin)

/-- **The heat error of the manifold parametrix is jointly continuous** on `(0, ∞) × M × M`. -/
theorem continuousOn_heatErr :
    ContinuousOn (fun p : ℝ × M × M => A.heatErr p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  classical
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hev : (fun p : ℝ × M × M => A.heatErr p.1 p.2.1 p.2.2) =ᶠ[𝓝 p] fun p => ∑ j, A.φ j p.2.2 *
      (if p.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
        A.chartErr j p.1 (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) p.2.2)
          (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) p.2.1) else 0) :=
    Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show p.1 ∈ Ioi 0 from hp.1))
      fun p' hp' => A.heatErr_eq hp' _ _
  refine ContinuousAt.congr ?_ hev.symm
  exact tendsto_finsetSum _ fun j _ => A.continuousAt_heatErr_term j hp.1

/-- **The Levi series of the heat error on a compact manifold**: for `N ≥ n/2` the Volterra series
`Φ = Σ_k (−1)^k R^{(k)}` of the heat error `R` with respect to the Riemannian volume is continuous on
`(0, 1] × M × M`, bounded, and solves the Volterra equation `Φ = R − R # Φ`. -/
theorem levi_heatErr [CompactSpace M] (hN : (n : ℝ) / 2 ≤ N) :
    ContinuousOn (fun p : ℝ × M × M => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr
      p.1 p.2.1 p.2.2) (leviDom M) ∧
    (∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      |levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y| ≤ B) ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y = A.heatErr t x y -
        levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr
          (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  obtain ⟨C, hC0, hC⟩ := A.abs_heatErr_le
  have hα : 0 ≤ (N : ℝ) - n / 2 := by linarith
  have hc : ContinuousOn (fun p : ℝ × M × M => A.heatErr p.1 p.2.1 p.2.2) (leviDom M) :=
    A.continuousOn_heatErr.mono fun p hp => ⟨hp.1.1, mem_univ _⟩
  exact ⟨continuousOn_levi_series hC0 hα hC hc, ⟨_, fun t ht x y => (abs_levi_series_le hC0 hα hC t ht x y).2⟩,
    fun t ht x y => levi_series_volterra hC0 hα hC hc ht x y⟩

end ParametrixAtlas

end Lightlike
