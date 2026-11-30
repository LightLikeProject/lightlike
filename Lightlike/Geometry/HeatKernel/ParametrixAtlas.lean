import Mathlib
import Lightlike.Geometry.HeatKernel.ChartOperatorBoundFinite
import Lightlike.Geometry.HeatKernel.ChartBaseDelta
import Lightlike.Geometry.HeatKernel.ChartParametrixSmooth
import Lightlike.Spacetime.NondegMetric

/-!
# An atlas of chart parametrices on a compact Riemannian manifold

For a smooth Riemannian metric on a compact manifold `M` the coordinate metric of every chart is a Riemannian
coordinate metric on the chart target (`Lightlike.NondegMetric.ofRiemannian_isRiemMetric`). A
`Lightlike.ParametrixAtlas` of order `N` is a finite family of charts centred at points `z i`, each with a chart
parametrix (`Lightlike.IsChartParametrix`) and a radius `ρ i` within which the chart estimates hold (the `C^ℓ` operator
bound, the delta property in both slots), together with a smooth partition of unity subordinate to the chart balls of
radius `ρ i`. Every compact Riemannian manifold has one at every order (`Lightlike.exists_parametrixAtlas`). The
manifold parametrix is glued from it.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]

/-- **The coordinate metric of a Riemannian metric is a Riemannian coordinate metric** on every chart target. -/
theorem NondegMetric.ofRiemannian_isRiemMetric
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (x₀ : M) :
    Upstream.GeodesicExpansion.IsRiemMetric ((NondegMetric.ofRiemannian hR).coordMetric x₀)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target :=
  ⟨⟨isOpen_extChartAt_target x₀, fun y _ => (NondegMetric.ofRiemannian hR).coordMetric_transpose x₀ y,
    fun _ hy => (NondegMetric.ofRiemannian hR).coordMetric_isUnit_det x₀ hy,
    fun i j => (NondegMetric.ofRiemannian hR).coordMetric_smooth x₀ i j⟩,
    fun _ hy => NondegMetric.ofRiemannian_coordMetric_posDef hR x₀ hy⟩

/-- **An atlas of chart parametrices of order `N`** for a smooth Riemannian metric `hR`. -/
structure ParametrixAtlas
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (N : ℕ) where
  /-- The index set of the charts. -/
  ι : Type
  /-- The index set is finite. -/
  [fintype : Fintype ι]
  /-- The chart centres. -/
  z : ι → M
  /-- The cutoff radii of the chart parametrices. -/
  r : ι → ℝ
  /-- The radii of the chart balls of the partition of unity. -/
  ρ : ι → ℝ
  /-- The heat coefficients of the chart parametrices. -/
  u : ι → ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ
  /-- The chart parametrices `H_i(t, p, y)`. -/
  H : ι → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- The domains of the world functions. -/
  Ω : ι → Set ((Fin n → ℝ) × (Fin n → ℝ))
  /-- The cutoffs. -/
  θ : ι → (Fin n → ℝ) → ℝ
  /-- The world functions. -/
  σ : ι → (Fin n → ℝ) × (Fin n → ℝ) → ℝ
  /-- The initial velocities of the short geodesics, `σ = g_p(V, V)`. -/
  V : ι → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)
  /-- Each chart carries a chart parametrix centred at the chart image of its centre. -/
  isChartParametrix : ∀ i, IsChartParametrix ((NondegMetric.ofRiemannian hR).coordMetric (z i))
    (extChartAt 𝓘(ℝ, Fin n → ℝ) (z i)).target (extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)) N (r i) (u i) (H i)
    (Ω i) (θ i) (σ i) (V i)
  /-- The chart-ball radii are positive. -/
  ρ_pos : ∀ i, 0 < ρ i
  /-- The cutoff is supported well inside the cutoff radius. -/
  θ_support : ∀ i, tsupport (θ i) ⊆ closedBall 0 (r i - 2 * ρ i)
  /-- The partition of unity, subordinate to the chart balls of radius `ρ i`. -/
  φ : SmoothPartitionOfUnity ι 𝓘(ℝ, Fin n → ℝ) M univ
  /-- The partition of unity is subordinate to the chart balls of radius `ρ i`. -/
  subordinate : ∀ i, tsupport (φ i) ⊆ (extChartAt 𝓘(ℝ, Fin n → ℝ) (z i)).source ∩
    extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) ⁻¹' ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)) (ρ i)
  /-- The chart parametrix operators are bounded on `C^ℓ` uniformly in `t ∈ (0, 1]`, for `C^ℓ` functions. -/
  operator_bound : ∀ i (ℓ : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ F : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ℓ F → (∀ p, ρ i ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)‖ → F p = 0) → ∀ B : ℝ,
      (∀ j ≤ ℓ, ∀ p, ‖iteratedFDeriv ℝ j F p‖ ≤ B) →
      ContDiff ℝ ℓ (fun w => ∫ p, H i t p w * F p) ∧
        ∀ w, ‖iteratedFDeriv ℝ ℓ (fun w => ∫ p, H i t p w * F p) w‖ ≤ C * B
  /-- The delta property in the base-point slot. -/
  base_delta : ∀ i (F : (Fin n → ℝ) → ℝ), Continuous F →
    (∀ p, ρ i ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)‖ → F p = 0) →
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ y, ‖y - extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)‖ < ρ i →
      |(∫ p, H i t p y * F p) - F y / √((NondegMetric.ofRiemannian hR).coordMetric (z i) y).det| ≤ ε
  /-- The delta property in the second slot. -/
  delta : ∀ i (F : (Fin n → ℝ) → ℝ) (B : ℝ), (∀ y, |F y| ≤ B) → UniformContinuous F →
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ p, ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (z i) (z i)‖ < ρ i →
      |(∫ y, H i t p y * F y) - F p / √((NondegMetric.ofRiemannian hR).coordMetric (z i) p).det| ≤ ε

attribute [instance] ParametrixAtlas.fintype

/-- **Every compact Riemannian manifold has an atlas of chart parametrices of every order.** -/
theorem exists_parametrixAtlas [T2Space M] [CompactSpace M]
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (N : ℕ) : Nonempty (ParametrixAtlas hR N) := by
  have hRm := fun z : M => NondegMetric.ofRiemannian_isRiemMetric hR z
  have hU := fun z : M => exists_chart_parametrix_uniform (hRm z) (mem_extChartAt_target z)
  choose r u Ω θ σ V hH using hU
  have hH' := fun z => hH z N
  choose H hb using hH'
  -- the radius in each chart
  have hrad : ∀ z : M, ∃ ρ : ℝ, 0 < ρ ∧ tsupport (θ z) ⊆ closedBall 0 (r z - 2 * ρ) ∧
      (∀ ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ F : (Fin n → ℝ) → ℝ,
        ContDiff ℝ ℓ F → (∀ p, ρ ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) z z‖ → F p = 0) → ∀ B : ℝ,
          (∀ j ≤ ℓ, ∀ p, ‖iteratedFDeriv ℝ j F p‖ ≤ B) →
          ContDiff ℝ ℓ (fun w => ∫ p, H z t p w * F p) ∧
            ∀ w, ‖iteratedFDeriv ℝ ℓ (fun w => ∫ p, H z t p w * F p) w‖ ≤ C * B) ∧
      (∀ F : (Fin n → ℝ) → ℝ, Continuous F → (∀ p, ρ ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) z z‖ → F p = 0) →
        ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ y, ‖y - extChartAt 𝓘(ℝ, Fin n → ℝ) z z‖ < ρ →
          |(∫ p, H z t p y * F p) - F y / √((NondegMetric.ofRiemannian hR).coordMetric z y).det| ≤ ε) ∧
      (∀ (F : (Fin n → ℝ) → ℝ) (B : ℝ), (∀ y, |F y| ≤ B) → UniformContinuous F →
        ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ p, ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) z z‖ < ρ →
          |(∫ y, H z t p y * F y) - F p / √((NondegMetric.ofRiemannian hR).coordMetric z p).det| ≤ ε) := by
    intro z
    have h := hb z
    have hr := h.r_pos
    obtain ⟨ρo, hρo, -, hop⟩ := h.exists_operator_bound_of_le (hRm z).coord.toLightlike
    obtain ⟨ρb, hρb, -, hbd⟩ := h.base_delta (hRm z)
    obtain ⟨ρd, hρd, -, hd⟩ := h.delta (hRm z)
    have hθc : IsCompact (tsupport (θ z)) := (isCompact_closedBall (0 : Fin n → ℝ) (r z)).of_isClosed_subset
      (isClosed_tsupport _) (h.θ_tsupport.trans ball_subset_closedBall)
    obtain ⟨r₁, hr₁r, hθr₁⟩ : ∃ r₁ : ℝ, r₁ < r z ∧ ∀ w ∈ tsupport (θ z), ‖w‖ ≤ r₁ := by
      by_cases hne : (tsupport (θ z)).Nonempty
      · obtain ⟨z₀, hz₀, hmax⟩ := hθc.exists_isMaxOn hne continuous_norm.continuousOn
        refine ⟨‖z₀‖, ?_, fun w hw => hmax hw⟩
        have := h.θ_tsupport hz₀; rwa [mem_ball, _root_.dist_zero_right] at this
      · exact ⟨0, hr, fun w hw => absurd ⟨w, hw⟩ hne⟩
    set ρ := min (min ρo ρb) (min ρd ((r z - r₁) / 2)) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min hρo hρb) (lt_min hρd (by linarith))
    have hρo' : ρ ≤ ρo := (min_le_left _ _).trans (min_le_left _ _)
    have hρb' : ρ ≤ ρb := (min_le_left _ _).trans (min_le_right _ _)
    have hρd' : ρ ≤ ρd := (min_le_right _ _).trans (min_le_left _ _)
    have hρr : ρ ≤ (r z - r₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, hρ0, fun w hw => ?_, fun ℓ => ?_, fun F hF hF0 ε hε => ?_, fun F B hB hF ε hε => ?_⟩
    · rw [mem_closedBall, _root_.dist_zero_right]; linarith [hθr₁ w hw]
    · obtain ⟨C, hC0, hC⟩ := hop ℓ
      exact ⟨C, hC0, fun t ht F hF hF0 B hB => hC t ht F hF (fun p hp => hF0 p (hρo'.trans hp)) B hB⟩
    · obtain ⟨t₀, ht₀, ht⟩ := hbd F hF (fun p hp => hF0 p (hρb'.trans hp)) ε hε
      exact ⟨t₀, ht₀, fun t htt y hy => ht t htt y (lt_of_lt_of_le hy hρb')⟩
    · obtain ⟨t₀, ht₀, ht⟩ := hd F B hB hF ε hε
      exact ⟨t₀, ht₀, fun t htt p hp => ht t htt p (lt_of_lt_of_le hp hρd')⟩
  choose ρ hρ0 hθsupp hop hbd hd using hrad
  -- the cover by chart balls and a subordinate partition of unity
  set O : M → Set M := fun z => (extChartAt 𝓘(ℝ, Fin n → ℝ) z).source ∩
    extChartAt 𝓘(ℝ, Fin n → ℝ) z ⁻¹' ball (extChartAt 𝓘(ℝ, Fin n → ℝ) z z) (ρ z) with hO
  have hOo : ∀ z, IsOpen (O z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_ball
  have hzO : ∀ z, z ∈ O z := fun z => ⟨mem_extChartAt_source z, mem_ball_self (hρ0 z)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo fun x _ => mem_iUnion.2 ⟨x, hzO x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin n → ℝ) isClosed_univ
    (fun i : t => O i) (fun i => hOo i) (fun x _ => by
      have := ht (mem_univ x)
      simp only [mem_iUnion] at this ⊢
      obtain ⟨i, hi, hx⟩ := this
      exact ⟨⟨i, hi⟩, hx⟩)
  exact ⟨{
    ι := t
    z := fun i => i
    r := fun i => r i
    ρ := fun i => ρ i
    u := fun i => u i
    H := fun i => H i
    Ω := fun i => Ω i
    θ := fun i => θ i
    σ := fun i => σ i
    V := fun i => V i
    isChartParametrix := fun i => hb i
    ρ_pos := fun i => hρ0 i
    θ_support := fun i => hθsupp i
    φ := φ
    subordinate := fun i => hφ i
    operator_bound := fun i => hop i
    base_delta := fun i => hbd i
    delta := fun i => hd i }⟩

end Lightlike
