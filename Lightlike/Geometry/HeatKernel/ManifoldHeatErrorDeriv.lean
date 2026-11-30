import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldOperatorBound
import Lightlike.Geometry.HeatKernel.ChartHeatErrorSmooth

/-!
# Derivative bounds of the heat error of the manifold parametrix

The heat error `R(t, x, y) = ∂ₜH + Δ_x H` of the manifold parametrix (`Lightlike.ParametrixAtlas.heatErr`) is
`Σ_j φ_j(y) E_j(t, κ_j y, κ_j x)` with the chart heat errors `E_j` (`Lightlike.ParametrixAtlas.heatErr_eq`). In every
pair of atlas charts its joint derivatives of order `≤ ℓ` are `O(t^{N − n/2 − ℓ})` on the closed chart balls, uniformly
for `t ∈ (0, 1]` (`Lightlike.ParametrixAtlas.heatErr_deriv_le`): the chart bound `IsChartParametrix.heatError_deriv_le`
through the chart changes (Faà di Bruno) and the Leibniz rule with `φ_j`.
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

/-- **The heat error of the manifold parametrix** `R(t, x, y) = ∂ₜH(t, x, y) + Δ_x H(t, x, y)`. -/
def heatErr (t : ℝ) (x y : M) : ℝ :=
  deriv (fun s => A.kernel s x y) t + (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel t x' y) x

/-- The heat error of the `j`-th chart parametrix. -/
def chartErr (j : A.ι) (t : ℝ) (p w : Fin n → ℝ) : ℝ :=
  deriv (fun s => A.H j s p w) t + coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z j)) (A.H j t p) w

open scoped Classical in
/-- **The heat error as a sum of chart heat errors**: `R(t, x, y) = Σ_j φ_j(y) [x ∈ dom κ_j] E_j(t, κ_j y, κ_j x)`. -/
theorem heatErr_eq {t : ℝ} (ht : 0 < t) (x y : M) :
    A.heatErr t x y = ∑ j, A.φ j y * (if x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
      A.chartErr j t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) y) (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) x) else 0) := by
  have hterm : ∀ j, deriv (fun s => A.term j s x y) t +
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.term j t x' y) x =
        A.φ j y * (if x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
          A.chartErr j t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) y) (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) x) else 0) ∧
      DifferentiableAt ℝ (fun s => A.term j s x y) t := by
    intro j
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκ
    by_cases hxy : x ∈ κ.source ∧ y ∈ tsupport (A.φ j)
    · obtain ⟨hx, hy⟩ := hxy
      have hyρ : ‖κ y - κ (A.z j)‖ < A.r j := by
        have := (A.subordinate j hy).2
        rw [mem_preimage, mem_ball, dist_eq_norm] at this
        exact lt_trans this (A.ρ_lt_r j)
      have hfun : (fun s => A.term j s x y) = fun s => A.φ j y * A.H j s (κ y) (κ x) := by
        funext s; simp only [term]; exact ite_eq_left_of_eq_true _ _ (eq_true hx)
      have hJ := (A.isChartParametrix j).contDiffOn_joint (NondegMetric.ofRiemannian_isRiemMetric hR (A.z j)).coord.toLightlike
      have hTo : IsOpen (Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - κ (A.z j)‖ < A.r j}) :=
        isOpen_Ioi.prod (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
      have hd : DifferentiableAt ℝ (fun s => A.H j s (κ y) (κ x)) t := by
        have h1 := ((hJ.contDiffAt (hTo.mem_nhds (show (t, (κ y, κ x)) ∈ _ from
          ⟨show t ∈ Ioi 0 from ht, hyρ⟩))).differentiableAt (by simp))
        exact DifferentiableAt.comp (g := fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => A.H j z.1 z.2.1 z.2.2) t h1
          (f := fun s : ℝ => ((s, (κ y, κ x)) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))))
          (DifferentiableAt.prodMk (𝕜 := ℝ) differentiableAt_id (differentiableAt_const _))
      refine ⟨?_, by rw [hfun]; exact hd.const_mul _⟩
      rw [hfun, deriv_const_mul _ hd, A.laplaceBeltrami_term j ht hx hy, ite_eq_left_of_eq_true _ _ (eq_true hx),
        chartErr]
      ring
    · have hor : x ∉ κ.source ∨ y ∉ tsupport (A.φ j) := by
        by_contra hc; push Not at hc; exact hxy hc
      have hfun : (fun s => A.term j s x y) = fun _ => 0 := by
        funext s
        rcases hor with hx | hy
        · simp only [term]; exact ite_eq_right_of_eq_false _ _ (eq_false hx)
        · exact A.term_eq_zero_of_notMem j hy s x
      refine ⟨?_, by rw [hfun]; exact differentiableAt_const _⟩
      rw [hfun, deriv_const, A.laplaceBeltrami_term_eq_zero j t hor, add_zero]
      rcases hor with hx | hy
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hsum : (fun s => A.kernel s x y) = fun s => ∑ j, A.term j s x y := rfl
  rw [heatErr, hsum, deriv_fun_sum fun j _ => (hterm j).2,
    show (fun x' => A.kernel t x' y) = fun x' => ∑ j, A.term j t x' y from rfl,
    (NondegMetric.ofRiemannian hR).laplaceBeltrami_sum Finset.univ (fun j => A.contMDiff_term_left j ht y) x,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (hterm j).1

open scoped Classical in
/-- The `j`-th summand of the heat error in a pair of charts `(i, i')`. -/
def errTerm (i i' j : A.ι) (t : ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  A.φ j ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm z.2) *
    (if (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm z.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
      A.chartErr j t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm z.2))
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm z.1)) else 0)

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **Local bound of one summand**: near every point of the product of closed chart balls, the summand is smooth on an
open set and its derivatives of order `m ≤ ℓ` are `≤ C t^{N − n/2 − ℓ}`. -/
theorem exists_errTerm_bound [CompactSpace M] (i i' j : A.ι) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ a ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      ∀ b ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') (A.z i')) (A.ρ i'),
        ∃ V : Set ((Fin n → ℝ) × (Fin n → ℝ)), IsOpen V ∧ (a, b) ∈ V ∧ ContDiffOn ℝ ∞ (A.errTerm i i' j t) V ∧
          ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (A.errTerm i i' j t) (a, b)‖ ≤ C * t ^ ((N : ℝ) - n / 2 - ℓ) := by
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set κj := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκj
  set cj := κj (A.z j) with hcj
  have hj := A.isChartParametrix j
  have hgj := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z j)).coord.toLightlike
  have hρr := A.ρ_lt_r j
  have hBi : closedBall (κi (A.z i)) (A.ρ i) ⊆ κi.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hBi' : closedBall (κi' (A.z i')) (A.ρ i') ⊆ κi'.target := fun p hp => A.mem_target_of_lt i' (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i'])
  -- the support set of `H_j` in the variable
  set Cj := κj.symm '' closedBall cj (A.r j - A.ρ j) with hCj
  have hCjsub : closedBall cj (A.r j - A.ρ j) ⊆ κj.target := fun p hp => A.mem_target_of_lt j (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos j])
  have hCjc : IsCompact Cj := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z j)).mono hCjsub)
  have hCjs : Cj ⊆ κj.source := by rintro _ ⟨q, hq, rfl⟩; exact κj.map_target (hCjsub hq)
  set Kφ := tsupport (A.φ j) with hKφ
  have hKφc : IsClosed Kφ := isClosed_tsupport _
  -- the open sets and maps of the chart changes
  set Oi := κi.target ∩ κi.symm ⁻¹' κj.source with hOi
  have hOio : IsOpen Oi := (continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage
    (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
  set Oi' := κi'.target ∩ κi'.symm ⁻¹' κj.source with hOi'
  have hOi'o : IsOpen Oi' := (continuousOn_extChartAt_symm (A.z i')).isOpen_inter_preimage
    (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
  have hτ : ContDiffOn ℝ ∞ (κj ∘ κi.symm) Oi := by
    have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) (A.z i)
    rwa [PartialEquiv.trans_source] at this
  have hτ' : ContDiffOn ℝ ∞ (κj ∘ κi'.symm) Oi' := by
    have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) (A.z i')
    rwa [PartialEquiv.trans_source] at this
  set O2 := Oi' ∩ (κj ∘ κi'.symm) ⁻¹' ball cj (A.r j) with hO2
  have hO2o : IsOpen O2 := hτ'.continuousOn.isOpen_inter_preimage hOi'o isOpen_ball
  set S := Oi ×ˢ O2 with hS
  have hSo : IsOpen S := hOio.prod hO2o
  set Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => ((κj ∘ κi'.symm) z.2, (κj ∘ κi.symm) z.1) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ S :=
    (hτ'.comp contDiffOn_snd fun z hz => hz.2.1).prodMk (hτ.comp contDiffOn_fst fun z hz => hz.1)
  set T := {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - cj‖ < A.r j} with hT
  have hTo : IsOpen T := isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const
  have hΦT : MapsTo Φ S T := fun z hz => by
    have := hz.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
  set Aφ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z => A.φ j (κi'.symm z.2) with hAφ
  have hAφs : ContDiffOn ℝ ∞ Aφ S :=
    (contDiffOn_comp_chart_symm (A.φ j).contMDiff (A.z i')).comp contDiffOn_snd fun z hz => hz.2.1.1
  -- the compact set of the estimates
  set Q := (closedBall (κi (A.z i)) (A.ρ i) ∩ κi.symm ⁻¹' Cj) ×ˢ
    (closedBall (κi' (A.z i')) (A.ρ i') ∩ κi'.symm ⁻¹' Kφ) with hQ
  have hQc : IsCompact Q := by
    refine IsCompact.prod ?_ ?_
    · exact (isCompact_closedBall _ _).of_isClosed_subset
        (((continuousOn_extChartAt_symm (A.z i)).mono hBi).preimage_isClosed_of_isClosed isClosed_closedBall
          hCjc.isClosed) inter_subset_left
    · exact (isCompact_closedBall _ _).of_isClosed_subset
        (((continuousOn_extChartAt_symm (A.z i')).mono hBi').preimage_isClosed_of_isClosed isClosed_closedBall
          hKφc) inter_subset_left
  have hQS : Q ⊆ S := by
    rintro z ⟨⟨hz1, hz1C⟩, ⟨hz2, hz2K⟩⟩
    have hyS := A.subordinate j hz2K
    refine ⟨⟨hBi hz1, hCjs hz1C⟩, ⟨⟨hBi' hz2, hyS.1⟩, ?_⟩⟩
    have := hyS.2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this
    show ‖(κj ∘ κi'.symm) z.2 - cj‖ < A.r j
    simp only [Function.comp_apply]; linarith
  obtain ⟨MA, hMA0, hMA⟩ := exists_bound_iteratedFDerivWithin hSo.uniqueDiffOn hAφs hQc hQS ℓ
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := exists_bound_iteratedFDerivWithin_vec hSo.uniqueDiffOn hΦs hQc hQS ℓ
  set D := max 1 MΦ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE := fun k => hj.heatError_deriv_le hgj (le_refl (A.ρ j) |>.trans_lt hρr) k
  choose CE hCE0 hCE using hE
  set CEs := ∑ k ∈ Finset.range (ℓ + 1), CE k with hCEs
  have hCEs0 : 0 ≤ CEs := Finset.sum_nonneg fun k _ => hCE0 k
  refine ⟨2 ^ ℓ * MA * (ℓ.factorial * CEs * D ^ ℓ), by positivity, fun t ht a ha b hb => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow0 : 0 ≤ t ^ ((N : ℝ) - n / 2 - ℓ) := (Real.rpow_pos_of_pos ht0 _).le
  have hRHS0 : 0 ≤ 2 ^ ℓ * MA * (ℓ.factorial * CEs * D ^ ℓ) * t ^ ((N : ℝ) - n / 2 - ℓ) := by positivity
  have hEs : ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => A.chartErr j t q.1 q.2) T :=
    hj.contDiffOn_heatError hgj ht0
  by_cases hbK : κi'.symm b ∈ Kφ
  swap
  · -- `φ_j` vanishes near the point
    set V := (univ : Set (Fin n → ℝ)) ×ˢ (κi'.target ∩ κi'.symm ⁻¹' Kφᶜ) with hV
    have hVo : IsOpen V := isOpen_univ.prod ((continuousOn_extChartAt_symm (A.z i')).isOpen_inter_preimage
      (isOpen_extChartAt_target _) hKφc.isOpen_compl)
    have hmem : (a, b) ∈ V := ⟨mem_univ _, hBi' hb, hbK⟩
    have h0 : ∀ z ∈ V, A.errTerm i i' j t z = 0 := fun z hz => by
      have hφ0 : A.φ j (κi'.symm z.2) = 0 := image_eq_zero_of_notMem_tsupport hz.2.2
      simp only [errTerm]; rw [hφ0, zero_mul]
    refine ⟨V, hVo, hmem, contDiffOn_const.congr h0, fun m _ => ?_⟩
    have hev : A.errTerm i i' j t =ᶠ[𝓝 (a, b)] fun _ => 0 := Filter.eventually_of_mem (hVo.mem_nhds hmem) h0
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hRHS0
  have hyS := A.subordinate j hbK
  by_cases haC : κi.symm a ∈ Cj
  swap
  · -- off the support of `H_j` in the variable the summand vanishes nearby
    set V := (κi.target ∩ κi.symm ⁻¹' Cjᶜ) ×ˢ (κi'.target ∩ κi'.symm ⁻¹' (κj.source ∩ κj ⁻¹' ball cj (A.ρ j)))
      with hV
    have hVo : IsOpen V := ((continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) hCjc.isClosed.isOpen_compl).prod
      ((continuousOn_extChartAt_symm (A.z i')).isOpen_inter_preimage (isOpen_extChartAt_target _)
        ((continuousOn_extChartAt (A.z j)).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball))
    have hmem : (a, b) ∈ V := ⟨⟨hBi ha, haC⟩, ⟨hBi' hb, hyS⟩⟩
    have h0 : ∀ z ∈ V, A.errTerm i i' j t z = 0 := by
      intro z hz
      simp only [errTerm]
      split_ifs with hzs
      · have hpρ : ‖κj (κi'.symm z.2) - cj‖ < A.ρ j := by
          have := hz.2.2.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
        have hfar : A.r j - A.ρ j < ‖κj (κi.symm z.1) - cj‖ := by
          by_contra hle; push Not at hle
          exact hz.1.2 ⟨κj (κi.symm z.1), by rw [mem_closedBall, dist_eq_norm]; exact hle, κj.left_inv hzs⟩
        have hns : κj (κi.symm z.1) - κj (κi'.symm z.2) ∉ tsupport (A.θ j) := fun hs => by
          have h1 := A.θ_support j hs
          rw [mem_closedBall, dist_zero_right] at h1
          have := norm_sub_le_norm_sub_add_norm_sub (κj (κi.symm z.1)) (κj (κi'.symm z.2)) cj
          linarith
        have := (hj.heatError_eventuallyEq_zero (g := (NondegMetric.ofRiemannian hR).coordMetric (A.z j)) t
          (q := (κj (κi'.symm z.2), κj (κi.symm z.1))) hns).self_of_nhds
        simp only [chartErr] at this ⊢
        rw [this, mul_zero]
      · rw [mul_zero]
    refine ⟨V, hVo, hmem, contDiffOn_const.congr h0, fun m _ => ?_⟩
    have hev : A.errTerm i i' j t =ᶠ[𝓝 (a, b)] fun _ => 0 := Filter.eventually_of_mem (hVo.mem_nhds hmem) h0
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hRHS0
  -- the main case: a composition of smooth maps on `S`
  have habQ : (a, b) ∈ Q := ⟨⟨ha, haC⟩, ⟨hb, hbK⟩⟩
  have habS := hQS habQ
  have hSeq : ∀ z ∈ S, A.errTerm i i' j t z = Aφ z * (fun q => A.chartErr j t q.1 q.2) (Φ z) := by
    intro z hz
    simp only [errTerm, hAφ, hΦ, Function.comp_apply]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show κi.symm z.1 ∈ κj.source from hz.1.2))]
  have hBs : ContDiffOn ℝ ∞ (fun z => (fun q : (Fin n → ℝ) × (Fin n → ℝ) => A.chartErr j t q.1 q.2) (Φ z)) S :=
    hEs.comp hΦs hΦT
  refine ⟨S, hSo, habS, (hAφs.mul hBs).congr hSeq, fun m hm => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hSo habS,
    Filter.EventuallyEq.iteratedFDerivWithin_eq (Filter.eventually_of_mem self_mem_nhdsWithin hSeq)
      (hSeq _ habS) m]
  -- the derivatives of the chart heat error at `Φ(a, b)`
  have hΦab : ‖(Φ (a, b)).1 - cj‖ ≤ A.ρ j := by
    have := hyS.2; rw [mem_preimage, mem_ball, dist_eq_norm] at this
    simp only [hΦ, Function.comp_apply]; exact this.le
  have hCk : ∀ k ≤ ℓ, ‖iteratedFDerivWithin ℝ k (fun q : (Fin n → ℝ) × (Fin n → ℝ) => A.chartErr j t q.1 q.2) T
      (Φ (a, b))‖ ≤ CEs * t ^ ((N : ℝ) - n / 2 - ℓ) := by
    intro k hk
    rw [iteratedFDerivWithin_of_isOpen k hTo (hΦT habS)]
    have h1 := hCE k t ht (Φ (a, b)) hΦab
    have h2 : t ^ ((N : ℝ) - n / 2 - k) ≤ t ^ ((N : ℝ) - n / 2 - ℓ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by
        have h' : (k : ℝ) ≤ ℓ := (by exact_mod_cast hk)
        linarith)
    have h3 : CE k ≤ CEs := Finset.single_le_sum (f := CE) (fun k _ => hCE0 k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    calc _ ≤ CE k * t ^ ((N : ℝ) - n / 2 - k) := h1
      _ ≤ CEs * t ^ ((N : ℝ) - n / 2 - ℓ) := mul_le_mul h3 h2 (Real.rpow_nonneg ht0.le _) hCEs0
  have hBb : ∀ m' ≤ ℓ, ‖iteratedFDerivWithin ℝ m'
      (fun z => (fun q : (Fin n → ℝ) × (Fin n → ℝ) => A.chartErr j t q.1 q.2) (Φ z)) S (a, b)‖ ≤
        ℓ.factorial * (CEs * t ^ ((N : ℝ) - n / 2 - ℓ)) * D ^ ℓ := by
    intro m' hm'
    have hFaa := norm_iteratedFDerivWithin_comp_le (N := ∞) hEs hΦs (n := m') (by exact_mod_cast le_top)
      hTo.uniqueDiffOn hSo.uniqueDiffOn hΦT habS (C := CEs * t ^ ((N : ℝ) - n / 2 - ℓ)) (D := D)
      (fun k hk => by
        have := hCk k (hk.trans hm')
        exact this)
      (fun k hk1 hk => ((hMΦ k (hk.trans hm') _ habQ).trans (le_max_right _ _)).trans (le_self_pow₀ hD1 (by omega)))
    refine hFaa.trans ?_
    have h1 : (m'.factorial : ℝ) ≤ ℓ.factorial := by exact_mod_cast Nat.factorial_le hm'
    have h2 : D ^ m' ≤ D ^ ℓ := pow_le_pow_right₀ hD1 hm'
    have h3 : 0 ≤ CEs * t ^ ((N : ℝ) - n / 2 - ℓ) := mul_nonneg hCEs0 hpow0
    calc (m'.factorial : ℝ) * (CEs * t ^ ((N : ℝ) - n / 2 - ℓ)) * D ^ m'
        ≤ ℓ.factorial * (CEs * t ^ ((N : ℝ) - n / 2 - ℓ)) * D ^ ℓ := by gcongr
      _ = _ := rfl
  have := norm_iteratedFDerivWithin_mul_le_of_bounds hSo.uniqueDiffOn hAφs hBs habS ℓ
    (A := MA) (fun m' hm' => hMA m' hm' _ habQ) hBb m hm
  calc _ ≤ 2 ^ ℓ * MA * (ℓ.factorial * (CEs * t ^ ((N : ℝ) - n / 2 - ℓ)) * D ^ ℓ) := this
    _ = _ := by ring

/-- **The heat error of the manifold parametrix is `O(t^{N − n/2 − ℓ})` with all its derivatives of order `≤ ℓ`**,
jointly in `(x, y)` in every pair of atlas charts, on the closed chart balls, uniformly for `t ∈ (0, 1]`. -/
theorem heatErr_deriv_le [CompactSpace M] (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i i' : A.ι, ∀ m ≤ ℓ,
      ∀ a ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      ∀ b ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') (A.z i')) (A.ρ i'),
        ‖iteratedFDeriv ℝ m (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          A.heatErr t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm z.1)
            ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm z.2)) (a, b)‖ ≤ C * t ^ ((N : ℝ) - n / 2 - ℓ) := by
  have hb := fun ijk : A.ι × A.ι × A.ι => A.exists_errTerm_bound ijk.1 ijk.2.1 ijk.2.2 ℓ
  choose Cb hCb0 hCb using hb
  refine ⟨∑ i, ∑ i', ∑ j, Cb (i, i', j), Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hCb0 _, fun t ht i i' m hm a ha b hb => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow0 : 0 ≤ t ^ ((N : ℝ) - n / 2 - ℓ) := (Real.rpow_pos_of_pos ht0 _).le
  have hloc := fun j => hCb (i, i', j) t ht a ha b hb
  choose V hVo hmV hVs hVb using hloc
  have hfun : (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      A.heatErr t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm z.1) ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i')).symm z.2)) =
        ∑ j, A.errTerm i i' j t := funext fun z => by
    rw [Finset.sum_apply, A.heatErr_eq ht0]; rfl
  set W := ⋂ j, V j with hW
  have hWo : IsOpen W := isOpen_iInter_of_finite hVo
  have hmW : (a, b) ∈ W := mem_iInter.2 hmV
  have hWs : ∀ j, ContDiffOn ℝ ∞ (A.errTerm i i' j t) W := fun j => (hVs j).mono (iInter_subset _ j)
  rw [hfun, ← iteratedFDerivWithin_of_isOpen m hWo hmW,
    iteratedFDerivWithin_sum_apply (f := fun j => A.errTerm i i' j t) hWo.uniqueDiffOn hmW
      (fun j _ => ((hWs j).of_le (by exact_mod_cast le_top)) _ hmW)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖iteratedFDerivWithin ℝ m (A.errTerm i i' j t) W (a, b)‖
      = ∑ j, ‖iteratedFDeriv ℝ m (A.errTerm i i' j t) (a, b)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedFDerivWithin_of_isOpen m hWo hmW]
    _ ≤ ∑ j, Cb (i, i', j) * t ^ ((N : ℝ) - n / 2 - ℓ) := Finset.sum_le_sum fun j _ => hVb j m hm
    _ = (∑ j, Cb (i, i', j)) * t ^ ((N : ℝ) - n / 2 - ℓ) := by rw [Finset.sum_mul]
    _ ≤ (∑ i₁, ∑ i₂, ∑ j, Cb (i₁, i₂, j)) * t ^ ((N : ℝ) - n / 2 - ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have h1 : ∑ j, Cb (i, i', j) ≤ ∑ i₂, ∑ j, Cb (i, i₂, j) :=
          Finset.single_le_sum (f := fun i₂ => ∑ j, Cb (i, i₂, j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hCb0 _) (Finset.mem_univ i')
        have h2 : ∑ i₂, ∑ j, Cb (i, i₂, j) ≤ ∑ i₁, ∑ i₂, ∑ j, Cb (i₁, i₂, j) :=
          Finset.single_le_sum (f := fun i₁ => ∑ i₂, ∑ j, Cb (i₁, i₂, j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCb0 _) (Finset.mem_univ i)
        linarith

end ParametrixAtlas

end Lightlike
