import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorCont

/-!
# Joint smoothness of the heat error of the manifold parametrix

In every pair of atlas charts `(κ_i, κ_{i'})` the heat error `(t, a, b) ↦ R(t, κ_i⁻¹ a, κ_{i'}⁻¹ b)` of the manifold
parametrix is jointly smooth on `(0, ∞) × κ_i(dom κ_i) × κ_{i'}(dom κ_{i'})`
(`Lightlike.ParametrixAtlas.contDiffOn_heatErr_chart`). So the heat error is smooth on `(0, ∞) × M × M`, and all its
chart derivatives in `x` are jointly continuous in `(t, x, y)`: the measurability that differentiation under the Levi
integrals needs.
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

open scoped Classical in
omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **One summand of the heat error is jointly smooth in charts** near every point of
`(0, ∞) × κ_i(dom κ_i) × κ_{i'}(dom κ_{i'})`. -/
theorem contDiffAt_heatErr_term_chart (i i' j : A.ι) {q : ℝ × (Fin n → ℝ) × (Fin n → ℝ)} (hq0 : 0 < q.1)
    (hqa : q.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target)
    (hqb : q.2.2 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      A.φ j ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2) *
        (if (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
          A.chartErr j q.1 (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2))
            (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1)) else 0)) q := by
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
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
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds ⟨hqb, hbK⟩) fun q' hq' => ?_)
    have h0 : A.φ j (κi'.symm q'.2.2) = 0 := image_eq_zero_of_notMem_tsupport hq'.2
    simp only [h0, zero_mul]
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
  · -- off the support of `H_j` the summand vanishes nearby
    have hO : IsOpen {q' : ℝ × (Fin n → ℝ) × (Fin n → ℝ) |
        q'.2.1 ∈ κi.target ∩ κi.symm ⁻¹' Cjᶜ ∧ q'.2.2 ∈ Bj} :=
      (((continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage (isOpen_extChartAt_target _)
        hCjc.isClosed.isOpen_compl).preimage (continuous_fst.comp continuous_snd)).inter
        (hBjo.preimage (continuous_snd.comp continuous_snd))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds ⟨⟨hqa, haC⟩, hqB⟩) fun q' hq' => ?_)
    simp only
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
      have := hj.heatError_eq_zero (g := (NondegMetric.ofRiemannian hR).coordMetric (A.z j)) q'.1
        (q := (κj (κi'.symm q'.2.2), κj (κi.symm q'.2.1))) hns
      simp only [chartErr] at this ⊢
      rw [this, mul_zero]
    · rw [mul_zero]
  -- the main case: a composition of smooth maps
  set Oi := κi.target ∩ κi.symm ⁻¹' κj.source with hOi
  have hOio : IsOpen Oi := (continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage
    (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
  set Oi' := κi'.target ∩ κi'.symm ⁻¹' κj.source with hOi'
  have hτ : ContDiffOn ℝ ∞ (κj ∘ κi.symm) Oi := by
    have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) (A.z i)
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
  have hΦs : ContDiffOn ℝ ∞ Φ S :=
    contDiffOn_fst.prodMk ((hτ'.comp (contDiff_snd.comp contDiff_snd : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => q.2.2)).contDiffOn
      fun q hq => hBO hq.2.2).prodMk
      (hτ.comp (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => q.2.1)).contDiffOn
      fun q hq => hq.2.1))
  have hΦT : MapsTo Φ S T := fun q hq => by
    refine ⟨hq.1, ?_⟩
    have := hq.2.2.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this
    show ‖(κj ∘ κi'.symm) q.2.2 - cj‖ < A.r j
    simp only [Function.comp_apply]; linarith [A.ρ_lt_r j]
  have hE := hj.contDiffOn_heatError_joint hgj
  have hEΦ : ContDiffOn ℝ ∞ (fun q => (fun z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      deriv (fun s => A.H j s z.2.1 z.2.2) z.1 +
        coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z j)) (A.H j z.1 z.2.1) z.2.2) (Φ q)) S :=
    hE.comp hΦs hΦT
  have hAφ : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => A.φ j (κi'.symm q.2.2)) S :=
    (contDiffOn_comp_chart_symm (A.φ j).contMDiff (A.z i')).comp
      (contDiff_snd.comp contDiff_snd : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => q.2.2)).contDiffOn
      fun q hq => hq.2.2.1
  refine ((hAφ.mul hEΦ).contDiffAt (hSo.mem_nhds hqS)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hSo.mem_nhds hqS) fun q' hq' => ?_)
  simp only [hΦ, Function.comp_apply]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show κi.symm q'.2.1 ∈ κj.source from hq'.2.1.2))]
  rfl

/-- **The heat error is jointly smooth in every pair of charts** on `(0, ∞) × κ_i(dom κ_i) × κ_{i'}(dom κ_{i'})`. -/
theorem contDiffOn_heatErr_chart (i i' : A.ι) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      A.heatErr q.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2))
      (Ioi 0 ×ˢ ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target ×ˢ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).target)) := by
  classical
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hev : (fun q : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      A.heatErr q.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2)) =ᶠ[𝓝 q] fun q => ∑ j,
      A.φ j ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2) *
        (if (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
          A.chartErr j q.1 (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm q.2.2))
            (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm q.2.1)) else 0) :=
    Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show q.1 ∈ Ioi 0 from hq.1))
      fun q' hq' => A.heatErr_eq hq' _ _
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ContDiffAt.sum fun j _ => A.contDiffAt_heatErr_term_chart i i' j hq.1 hq.2.1 hq.2.2

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- Every point lies in the source of some atlas chart. -/
theorem exists_mem_source (y : M) : ∃ i, y ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source := by
  have hsum : ∑ i, A.φ i y = 1 := by
    have := A.φ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, A.φ i y ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero fun i hi => h i hi] at hsum
    exact zero_ne_one hsum
  exact ⟨i, (A.subordinate i (subset_tsupport _ hi)).1⟩

/-- **The heat error is smooth in the first variable** on `M`, for every `t > 0` and every `y`. -/
theorem contMDiff_heatErr_fst {t : ℝ} (ht : 0 < t) (y : M) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A.heatErr t x y) := by
  intro x
  obtain ⟨i, hxi⟩ := A.exists_mem_source x
  obtain ⟨i', hyi'⟩ := A.exists_mem_source y
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  have hJ := A.contDiffOn_heatErr_chart i i'
  have hg : ContDiffOn ℝ ∞ (fun a => A.heatErr t (κi.symm a) y) κi.target := by
    have h := hJ.comp (f := fun a : Fin n → ℝ => ((t, (a, κi' y)) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
      (fun a ha => ⟨ht, ha, κi'.map_source hyi'⟩)
    refine h.congr fun a _ => ?_
    simp only [Function.comp_apply]
    rw [κi'.left_inv hyi']
  have hxs : x ∈ (chartAt (Fin n → ℝ) (A.z i)).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]
  rw [contMDiffAt_iff_source_of_mem_source hxs]
  have hmem : κi x ∈ κi.target := κi.map_source hxi
  exact contMDiffWithinAt_iff_contDiffWithinAt.2
    ((hg.contDiffAt ((isOpen_extChartAt_target (A.z i)).mem_nhds hmem)).contDiffWithinAt)

end ParametrixAtlas

end Lightlike
