import Mathlib
import Lightlike.Geometry.HeatKernel.ParametrixAtlas

/-!
# The parametrix on a compact Riemannian manifold

From an atlas of chart parametrices (`Lightlike.ParametrixAtlas`) with partition of unity `φ_i` the manifold parametrix
is `H(t, x, y) = Σ_i φ_i(y) H_i(t, κ_i y, κ_i x)` (`Lightlike.ParametrixAtlas.kernel`), where `κ_i` is the chart at
the `i`-th centre and the `i`-th term is `0` off the chart source. The chart base point is the second slot `y` (the
integration variable of the heat operator), the chart variable is the first slot `x` (where the Laplacian acts).

The parametrix is jointly smooth on `(0, ∞) × M × M` (`Lightlike.ParametrixAtlas.contMDiffOn_kernel`): near a point
where `φ_i(y) ≠ 0` and `x` is in the chart source every factor is smooth; where `x` is off the source the term vanishes
nearby, because the support of `H_i` in its second chart variable stays in a compact part of the chart target.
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

open scoped Classical in
/-- The `i`-th term of the manifold parametrix: `φ_i(y) H_i(t, κ_i y, κ_i x)` for `x` in the chart source, else `0`. -/
def term (i : A.ι) (t : ℝ) (x y : M) : ℝ :=
  if x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source then
    A.φ i y * A.H i t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) y) (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x)
  else 0

/-- **The manifold parametrix** `H(t, x, y) = Σ_i φ_i(y) H_i(t, κ_i y, κ_i x)`. -/
def kernel (t : ℝ) (x y : M) : ℝ := ∑ i, A.term i t x y

omit [T2Space M] in
/-- The radius of the partition of unity is less than the cutoff radius. -/
theorem ρ_lt_r (i : A.ι) : A.ρ i < A.r i := by
  have h := A.isChartParametrix i
  have h0 : (0 : Fin n → ℝ) ∈ tsupport (A.θ i) := subset_tsupport _ (by
    rw [Function.mem_support, h.θ_one 0 (by simpa using half_pos h.r_pos)]; exact one_ne_zero)
  have := A.θ_support i h0
  rw [mem_closedBall, dist_self] at this
  linarith [A.ρ_pos i]

omit [T2Space M] in
/-- Points of the chart ball of radius `r` are in the chart target. -/
theorem mem_target_of_lt (i : A.ι) {p : Fin n → ℝ}
    (hp : ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ < A.r i) :
    p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target :=
  (A.isChartParametrix i).snd_mem (p, p) ((A.isChartParametrix i).mem_of_lt p p hp (by simpa using
    (A.isChartParametrix i).r_pos))

/-- **Each term of the parametrix is jointly smooth** at points with `t > 0`. -/
theorem contMDiffAt_term (i : A.ι) {t : ℝ} (ht : 0 < t) (x y : M) :
    ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × M × M => A.term i P.1 P.2.1 P.2.2) (t, x, y) := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  have h := A.isChartParametrix i
  by_cases hy : y ∈ tsupport (A.φ i)
  swap
  · -- `φ_i` vanishes near `y`
    have h0 : ∀ᶠ y' in 𝓝 y, A.φ i y' = 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have h1 : (fun P : ℝ × M × M => A.term i P.1 P.2.1 P.2.2) =ᶠ[𝓝 (t, x, y)] fun _ => 0 :=
      ((continuous_snd.comp continuous_snd).continuousAt (x := (t, x, y))).eventually h0 |>.mono
        fun P hP => by simp only [term, Function.comp_apply] at hP ⊢; split_ifs <;> simp [hP]
    exact contMDiffAt_const.congr_of_eventuallyEq h1
  have hyS := A.subordinate i hy
  have hyρ : ‖κ y - c‖ < A.ρ i := by rw [← dist_eq_norm]; exact hyS.2
  by_cases hx : x ∈ κ.source
  · -- inside the chart: a composition of smooth maps
    have hxs : x ∈ (chartAt (Fin n → ℝ) (A.z i)).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]
    have hys : y ∈ (chartAt (Fin n → ℝ) (A.z i)).source := by
      rw [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]; exact hyS.1
    have hev : (fun P : ℝ × M × M => A.term i P.1 P.2.1 P.2.2) =ᶠ[𝓝 (t, x, y)]
        fun P => A.φ i P.2.2 * A.H i P.1 (κ P.2.2) (κ P.2.1) :=
      ((continuous_fst.comp continuous_snd).continuousAt (x := (t, x, y))).eventually
        ((isOpen_extChartAt_source (A.z i)).mem_nhds hx) |>.mono fun P hP => by
          simp only [term]; exact ite_cond_eq_true _ _ (eq_true (show P.2.1 ∈ κ.source from hP))
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hφ : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
        (fun P : ℝ × M × M => A.φ i P.2.2) (t, x, y) :=
      ((A.φ i).contMDiff.contMDiffAt).comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd)
    -- the chart parametrix as a function on the model space
    set Hf : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z => A.H i z.1 z.2.1 z.2.2 with hHf
    have hHo : IsOpen (Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - c‖ < A.r i}) :=
      isOpen_Ioi.prod (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
    have hmem : (t, (κ y, κ x)) ∈ Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - c‖ < A.r i} :=
      ⟨ht, lt_trans hyρ (A.ρ_lt_r i)⟩
    have hHd : ContDiffAt ℝ ∞ Hf (t, (κ y, κ x)) :=
      (h.contDiffOn_joint (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike).contDiffAt
        (hHo.mem_nhds hmem)
    have hHm : ContMDiffAt 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) 𝓘(ℝ) ∞ Hf (t, (κ y, κ x)) :=
      contMDiffAt_iff_contDiffAt.2 hHd
    have hQ : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)))
        𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) ∞
        (fun P : ℝ × M × M => (P.1, (κ P.2.2, κ P.2.1))) (t, x, y) := by
      refine contMDiffAt_fst.prodMk_space (ContMDiffAt.prodMk_space ?_ ?_)
      · exact (contMDiffAt_extChartAt' hys).comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd)
      · exact (contMDiffAt_extChartAt' hxs).comp _ (contMDiffAt_fst.comp _ contMDiffAt_snd)
    exact hφ.mul (ContMDiffAt.comp (x := (t, x, y)) hHm hQ)
  · -- off the chart source: the term vanishes nearby
    have hρr := A.ρ_lt_r i
    set C := κ.symm '' closedBall c (A.r i - A.ρ i) with hC
    have hCsub : closedBall c (A.r i - A.ρ i) ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos i])
    have hCc : IsCompact C := (isCompact_closedBall c _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (A.z i)).mono hCsub)
    have hCs : C ⊆ κ.source := by
      rintro _ ⟨p, hp, rfl⟩; exact κ.map_target (hCsub hp)
    have hxC : x ∉ C := fun hxC => hx (hCs hxC)
    have hO : IsOpen ({P : ℝ × M × M | P.2.1 ∉ C} ∩ {P | P.2.2 ∈ κ.source ∩ κ ⁻¹' ball c (A.ρ i)}) := by
      refine (hCc.isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_snd)).inter ?_
      exact ((continuousOn_extChartAt (A.z i)).isOpen_inter_preimage (isOpen_extChartAt_source _)
        isOpen_ball).preimage (continuous_snd.comp continuous_snd)
    have hmem : (t, x, y) ∈ {P : ℝ × M × M | P.2.1 ∉ C} ∩ {P | P.2.2 ∈ κ.source ∩ κ ⁻¹' ball c (A.ρ i)} :=
      ⟨hxC, hyS⟩
    have hev : (fun P : ℝ × M × M => A.term i P.1 P.2.1 P.2.2) =ᶠ[𝓝 (t, x, y)] fun _ => 0 := by
      filter_upwards [hO.mem_nhds hmem] with P hP
      obtain ⟨hPC, hPy⟩ := hP
      simp only [term]
      split_ifs with hPx
      · rw [h.H_eq]
        have hθ0 : A.θ i (κ P.2.1 - κ P.2.2) = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
          have h1 := A.θ_support i hs
          rw [mem_closedBall, dist_zero_right] at h1
          have h2 : ‖κ P.2.2 - c‖ < A.ρ i := by rw [← dist_eq_norm]; exact hPy.2
          have h3 : ‖κ P.2.1 - c‖ ≤ A.r i - A.ρ i := by
            have := norm_sub_le_norm_sub_add_norm_sub (κ P.2.1) (κ P.2.2) c
            linarith
          exact hPC ⟨κ P.2.1, by rw [mem_closedBall, dist_eq_norm]; exact h3, κ.left_inv hPx⟩
        rw [hθ0]; ring
      · rfl
    exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- **The manifold parametrix is jointly smooth** on `(0, ∞) × M × M`. -/
theorem contMDiffOn_kernel :
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × M × M => A.kernel P.1 P.2.1 P.2.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x, y⟩ ⟨ht, -⟩
  exact (ContMDiffAt.sum fun i _ => A.contMDiffAt_term i ht x y).contMDiffWithinAt

end ParametrixAtlas

end Lightlike
