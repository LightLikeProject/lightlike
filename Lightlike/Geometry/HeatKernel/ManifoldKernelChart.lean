import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorJoint

/-!
# Joint smoothness of the manifold parametrix in pairs of charts

For the chart `κ₀` at any point and every atlas chart `κ_{i'}`, the manifold parametrix
`(t, a, b) ↦ H(t, κ₀⁻¹ a, κ_{i'}⁻¹ b)` is jointly smooth on `(0, ∞) × κ₀(dom κ₀) × κ_{i'}(dom κ_{i'})` (`Lightlike.ParametrixAtlas.contDiffOn_kernel_chart`). Its time
derivative and its chart derivatives in `x` are therefore jointly continuous: what differentiation of the parametrix
operators `K_t f(x) = ∫ H(t, x, y) f(y) dvol(y)` under the integral needs.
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

/-- **One term of the manifold parametrix is jointly smooth in charts** near every point of
`(0, ∞) × κ₀(dom κ₀) × κ_{i'}(dom κ_{i'})`, for the chart `κ₀` at any point `x₀` and an atlas chart `κ_{i'}`. -/
theorem contDiffAt_term_chart (x₀ : M) (i' j : A.ι) {q : ℝ × (Fin n → ℝ) × (Fin n → ℝ)} (hq0 : 0 < q.1)
    (hqa : q.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target)
    (hqb : q.2.2 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      A.term j q.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2)) q := by
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκi
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set κj := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκj
  set cj := κj (A.z j) with hcj
  have hj := A.isChartParametrix j
  have hgj := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z j)).coord.toLightlike
  set Kφ := tsupport (A.φ j) with hKφ
  have hKφc : IsClosed Kφ := isClosed_tsupport _
  by_cases hbK : κi'.symm q.2.2 ∈ Kφ
  swap
  · -- `φ_j` vanishes near the point
    have hO : IsOpen {q' : ℝ × (Fin n → ℝ) × (Fin n → ℝ) | q'.2.2 ∈ κi'.target ∩ κi'.symm ⁻¹' Kφᶜ} :=
      ((continuousOn_extChartAt_symm (A.z i')).isOpen_inter_preimage (isOpen_extChartAt_target _)
        hKφc.isOpen_compl).preimage (continuous_snd.comp continuous_snd)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds ⟨hqb, hbK⟩) fun q' hq' => ?_)
    have h0 : A.φ j (κi'.symm q'.2.2) = 0 := image_eq_zero_of_notMem_tsupport hq'.2
    simp only [term]
    split_ifs <;> simp [h0]
  have hyS := A.subordinate j hbK
  set Cj := κj.symm '' closedBall cj (A.r j - A.ρ j) with hCj
  have hCjsub : closedBall cj (A.r j - A.ρ j) ⊆ κj.target := fun p hp => A.mem_target_of_lt j (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos j])
  have hCjc : IsCompact Cj := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z j)).mono hCjsub)
  have hCjs : Cj ⊆ κj.source := by rintro _ ⟨p, hp, rfl⟩; exact κj.map_target (hCjsub hp)
  set Bj := κi'.target ∩ κi'.symm ⁻¹' (κj.source ∩ κj ⁻¹' ball cj (A.ρ j)) with hBj
  have hBjo : IsOpen Bj := (continuousOn_extChartAt_symm (A.z i')).isOpen_inter_preimage
    (isOpen_extChartAt_target _)
    ((continuousOn_extChartAt (A.z j)).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball)
  have hqB : q.2.2 ∈ Bj := ⟨hqb, hyS⟩
  by_cases haC : κi.symm q.2.1 ∈ Cj
  swap
  · -- off the support of `H_j` the term vanishes nearby
    have hO : IsOpen {q' : ℝ × (Fin n → ℝ) × (Fin n → ℝ) |
        q'.2.1 ∈ κi.target ∩ κi.symm ⁻¹' Cjᶜ ∧ q'.2.2 ∈ Bj} :=
      (((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target _)
        hCjc.isClosed.isOpen_compl).preimage (continuous_fst.comp continuous_snd)).inter
        (hBjo.preimage (continuous_snd.comp continuous_snd))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds ⟨⟨hqa, haC⟩, hqB⟩) fun q' hq' => ?_)
    simp only [term]
    split_ifs with hs
    · have hpρ : ‖κj (κi'.symm q'.2.2) - cj‖ < A.ρ j := by
        have := hq'.2.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
      have hfar : A.r j - A.ρ j < ‖κj (κi.symm q'.2.1) - cj‖ := by
        by_contra hle; push Not at hle
        exact hq'.1.2 ⟨κj (κi.symm q'.2.1), by rw [mem_closedBall, dist_eq_norm]; exact hle, κj.left_inv hs⟩
      have hns : κj (κi.symm q'.2.1) - κj (κi'.symm q'.2.2) ∉ tsupport (A.θ j) := fun hs' => by
        have h1 := A.θ_support j hs'
        rw [mem_closedBall, dist_zero_right] at h1
        have := norm_sub_le_norm_sub_add_norm_sub (κj (κi.symm q'.2.1)) (κj (κi'.symm q'.2.2)) cj
        linarith
      rw [hj.H_eq, image_eq_zero_of_notMem_tsupport hns, zero_mul, mul_zero]
    · rfl
  -- the main case: a composition of smooth maps
  set Oi := κi.target ∩ κi.symm ⁻¹' κj.source with hOi
  have hOio : IsOpen Oi := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
  set Oi' := κi'.target ∩ κi'.symm ⁻¹' κj.source with hOi'
  have hτ : ContDiffOn ℝ ∞ (κj ∘ κi.symm) Oi := by
    have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) x₀
    rwa [PartialEquiv.trans_source] at this
  have hτ' : ContDiffOn ℝ ∞ (κj ∘ κi'.symm) Oi' := by
    have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) (A.z i')
    rwa [PartialEquiv.trans_source] at this
  set S := Ioi (0 : ℝ) ×ˢ (Oi ×ˢ Bj) with hS
  have hSo : IsOpen S := isOpen_Ioi.prod (hOio.prod hBjo)
  have hqS : q ∈ S := ⟨hq0, ⟨hqa, hCjs haC⟩, hqB⟩
  have hBO : Bj ⊆ Oi' := fun b hb => ⟨hb.1, hb.2.1⟩
  set T := Ioi (0 : ℝ) ×ˢ {p : (Fin n → ℝ) × (Fin n → ℝ) | ‖p.1 - cj‖ < A.r j} with hT
  set Φ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
    fun q => (q.1, ((κj ∘ κi'.symm) q.2.2, (κj ∘ κi.symm) q.2.1)) with hΦ
  have q22 : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => q.2.2) := contDiff_snd.comp contDiff_snd
  have q21 : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => q.2.1) := contDiff_fst.comp contDiff_snd
  have hΦs : ContDiffOn ℝ ∞ Φ S :=
    contDiffOn_fst.prodMk ((hτ'.comp q22.contDiffOn fun q hq => hBO hq.2.2).prodMk
      (hτ.comp q21.contDiffOn fun q hq => hq.2.1))
  have hΦT : MapsTo Φ S T := fun q hq => by
    refine ⟨hq.1, ?_⟩
    have := hq.2.2.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this
    show ‖(κj ∘ κi'.symm) q.2.2 - cj‖ < A.r j
    simp only [Function.comp_apply]; linarith [A.ρ_lt_r j]
  have hHΦ : ContDiffOn ℝ ∞ (fun q => (fun z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => A.H j z.1 z.2.1 z.2.2) (Φ q)) S :=
    (hj.contDiffOn_joint hgj).comp hΦs hΦT
  have hAφ : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => A.φ j (κi'.symm q.2.2)) S :=
    (contDiffOn_comp_chart_symm (A.φ j).contMDiff (A.z i')).comp q22.contDiffOn fun q hq => hq.2.2.1
  refine ((hAφ.mul hHΦ).contDiffAt (hSo.mem_nhds hqS)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hSo.mem_nhds hqS) fun q' hq' => ?_)
  simp only [term, hΦ, Function.comp_apply]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show κi.symm q'.2.1 ∈ κj.source from hq'.2.1.2))]

/-- **The manifold parametrix is jointly smooth in charts** on `(0, ∞) × κ₀(dom κ₀) × κ_{i'}(dom κ_{i'})`, for the chart
`κ₀` at any point `x₀` and every atlas chart `κ_{i'}`. -/
theorem contDiffOn_kernel_chart (x₀ : M) (i' : A.ι) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      A.kernel q.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2))
      (Ioi 0 ×ˢ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ×ˢ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).target)) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [kernel]
  exact ContDiffAt.sum fun j _ => A.contDiffAt_term_chart x₀ i' j hq.1 hq.2.1 hq.2.2

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **The time derivative of the parametrix**: `s ↦ H(s, x, z)` is differentiable for `s > 0`, and its derivative is
jointly continuous in `(s, z)` on `(0, ∞) × M`. -/
theorem hasDerivAt_kernel_time (x : M) :
    (∀ s > 0, ∀ z, HasDerivAt (fun s' => A.kernel s' x z) (deriv (fun s' => A.kernel s' x z) s) s) ∧
    ContinuousOn (fun p : ℝ × M => deriv (fun s' => A.kernel s' x p.2) p.1) (Ioi 0 ×ˢ univ) := by
  obtain ⟨i, hxi⟩ := A.exists_mem_source x
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set a := κi x with ha
  have hat : a ∈ κi.target := κi.map_source hxi
  have hloc : ∀ i' : A.ι, ∀ s > 0, ∀ z ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).source,
      HasDerivAt (fun s' => A.kernel s' x z)
        (fderiv ℝ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
          A.kernel q.1 (κi.symm q.2.1) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2))
          (s, a, extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') z) (1, 0, 0)) s := by
    intro i' s hs z hz
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    set J := fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => A.kernel q.1 (κi.symm q.2.1) (κi'.symm q.2.2) with hJ
    have hmem : (s, a, κi' z) ∈ Ioi (0 : ℝ) ×ˢ (κi.target ×ˢ κi'.target) := ⟨hs, hat, κi'.map_source hz⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (κi.target ×ˢ κi'.target)) :=
      isOpen_Ioi.prod ((isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _))
    have hJd : HasFDerivAt J (fderiv ℝ J (s, a, κi' z)) (s, a, κi' z) :=
      (((A.contDiffOn_kernel_chart (A.z i) i').contDiffAt (hopen.mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s' : ℝ => ((s', a, κi' z) : ℝ × (Fin n → ℝ) × (Fin n → ℝ))) (1, 0, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
    have h := hJd.comp_hasDerivAt s hline
    have hfun : (J ∘ fun s' : ℝ => ((s', a, κi' z) : ℝ × (Fin n → ℝ) × (Fin n → ℝ))) = fun s' => A.kernel s' x z := by
      funext s'; simp only [Function.comp_apply, hJ, ha, κi.left_inv hxi, κi'.left_inv hz]
    rwa [hfun] at h
  refine ⟨fun s hs z => ?_, fun p hp => ?_⟩
  · obtain ⟨i', hzi'⟩ := A.exists_mem_source z
    exact (hloc i' s hs z hzi').differentiableAt.hasDerivAt
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨i', hzi'⟩ := A.exists_mem_source p.2
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    set J := fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => A.kernel q.1 (κi.symm q.2.1) (κi'.symm q.2.2) with hJ
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (κi.target ×ˢ κi'.target)) :=
      isOpen_Ioi.prod ((isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _))
    have hfc : ContinuousOn (fun q => fderiv ℝ J q (1, 0, 0)) (Ioi (0 : ℝ) ×ˢ (κi.target ×ˢ κi'.target)) :=
      ((A.contDiffOn_kernel_chart (A.z i) i').continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply
        continuousOn_const
    set e : ℝ × M → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun p => (p.1, a, κi' p.2) with he
    have hpe : e p ∈ Ioi (0 : ℝ) ×ˢ (κi.target ×ˢ κi'.target) := ⟨hp.1, hat, κi'.map_source hzi'⟩
    have hec : ContinuousAt e p :=
      continuous_fst.continuousAt.prodMk (continuousAt_const.prodMk
        (ContinuousAt.comp (g := κi') (f := Prod.snd) (continuousAt_extChartAt' hzi') continuous_snd.continuousAt))
    have hO : IsOpen {p' : ℝ × M | 0 < p'.1 ∧ p'.2 ∈ κi'.source} :=
      (isOpen_lt continuous_const continuous_fst).inter ((isOpen_extChartAt_source _).preimage continuous_snd)
    refine ContinuousAt.congr ((hfc.continuousAt (hopen.mem_nhds hpe)).comp hec) ?_
    refine Filter.eventually_of_mem (hO.mem_nhds ⟨hp.1, hzi'⟩) fun p' hp' => ?_
    exact ((hloc i' p'.1 hp'.1 p'.2 hp'.2).deriv).symm

/-- **The time derivative of the parametrix operators**: for `f` continuous and `τ > 0`,
`d/dτ ∫ H(τ, x, z) f(z) dvol(z) = ∫ ∂_τ H(τ, x, z) f(z) dvol(z)`. -/
theorem hasDerivAt_kernelOp [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) {f : M → ℝ} (hf : Continuous f) (x : M) :
    HasDerivAt (fun s => A.kernelOp s f x)
      (∫ z, deriv (fun s' => A.kernel s' x z) τ * f z ∂(NondegMetric.ofRiemannian hR).volumeMeasure) τ := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  obtain ⟨hd, hdc⟩ := A.hasDerivAt_kernel_time x
  -- a bound of the time derivative on `[τ/2, 3τ/2] × M`
  have hK : IsCompact (Icc (τ / 2) (3 * τ / 2) ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hKsub : Icc (τ / 2) (3 * τ / 2) ×ˢ (univ : Set M) ⊆ Ioi 0 ×ˢ univ := fun p hp =>
    ⟨show 0 < p.1 by linarith [hp.1.1], mem_univ _⟩
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hdc.mono hKsub)
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hkc : ∀ s > 0, Continuous fun z => A.kernel s x z := fun s hs => by
    have h := A.contMDiffOn_kernel.continuousOn
    refine continuousOn_univ.1 (h.comp (f := fun z : M => ((s, x, z) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun z _ => ⟨hs, mem_univ _⟩)
  have hball : ∀ s ∈ ball τ (τ / 2), s ∈ Icc (τ / 2) (3 * τ / 2) := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hcd : Continuous fun z => deriv (fun s' => A.kernel s' x z) τ :=
    continuousOn_univ.1 (hdc.comp (f := fun z : M => ((τ, z) : ℝ × M))
      (continuous_const.prodMk continuous_id).continuousOn fun z _ => ⟨hτ, mem_univ _⟩)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := τ) (s := ball τ (τ / 2))
    (F := fun s z => A.kernel s x z * f z) (F' := fun s z => deriv (fun s' => A.kernel s' x z) s * f z)
    (bound := fun _ => D * Bf) (ball_mem_nhds τ (by linarith))
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ) fun s hs =>
      ((hkc s hs).mul hf).aestronglyMeasurable)
    (((hkc τ hτ).mul hf).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)))
    ((hcd.mul hf).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs => by
      rw [norm_mul]
      exact mul_le_mul (hD (s, z) ⟨hball s hs, mem_univ _⟩) (hBf z (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hD (s, z) ⟨hball s hs, mem_univ _⟩)))
    (integrable_const _)
    (Eventually.of_forall fun z s hs => by
      have hs0 : 0 < s := by linarith [(hball s hs).1]
      exact (hd s hs0 z).mul_const (f z))
  exact h.2

end ParametrixAtlas

end Lightlike
