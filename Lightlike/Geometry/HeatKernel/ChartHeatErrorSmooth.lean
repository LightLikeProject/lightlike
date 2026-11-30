import Mathlib
import Lightlike.Geometry.HeatKernel.ChartParametrixSmooth
import Lightlike.Geometry.HeatKernel.ChartHeatErrorDeriv
import Lightlike.Geometry.HeatKernel.HeatCoeffOneDiag

/-!
# Smoothness of the heat error of the chart parametrix

For `t > 0` the heat error `E(t, p, w) = ∂ₜH(t, p, w) + Δ_w H(t, p, w)` of the chart parametrix
(`Lightlike.IsChartParametrix`) is jointly smooth in `(p, w)` for `p` in the ball of radius `r` around the centre
(`Lightlike.IsChartParametrix.contDiffOn_heatError`), and it vanishes near `(p, w)` when `w − p` is off the support of
the cutoff (`Lightlike.IsChartParametrix.heatError_eventuallyEq_zero`).
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
  {x : Fin n → ℝ} {N : ℕ} {r : ℝ} {u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
  {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} {θ : (Fin n → ℝ) → ℝ}
  {σ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {V : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}

/-- **Off the support of the cutoff the heat error vanishes nearby.** -/
theorem IsChartParametrix.heatError_eventuallyEq_zero (h : IsChartParametrix g U x N r u H Ω θ σ V) (t : ℝ)
    {q : (Fin n → ℝ) × (Fin n → ℝ)} (hq : q.2 - q.1 ∉ tsupport θ) :
    (fun q : (Fin n → ℝ) × (Fin n → ℝ) => deriv (fun s => H s q.1 q.2) t + coordLaplacian g (H t q.1) q.2)
      =ᶠ[𝓝 q] fun _ => 0 := by
  have hO : IsOpen {q' : (Fin n → ℝ) × (Fin n → ℝ) | q'.2 - q'.1 ∉ tsupport θ} :=
    (isClosed_tsupport θ).isOpen_compl.preimage (continuous_snd.sub continuous_fst)
  filter_upwards [hO.mem_nhds hq] with q' hq'
  have hθy : θ (q'.2 - q'.1) = 0 := image_eq_zero_of_notMem_tsupport hq'
  have hz : ∀ᶠ z in 𝓝 q'.2, θ (z - q'.1) = 0 := by
    have h0 : ∀ᶠ w in 𝓝 (q'.2 - q'.1), θ w = 0 := notMem_tsupport_iff_eventuallyEq.mp hq'
    exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds h0
  have hHz : H t q'.1 =ᶠ[𝓝 q'.2] fun _ => 0 := by
    filter_upwards [hz] with z hz
    rw [h.H_eq, hz, zero_mul]
  have hd : (fun s => H s q'.1 q'.2) = fun _ => 0 := funext fun s => by rw [h.H_eq, hθy, zero_mul]
  have hL : coordLaplacian g (H t q'.1) q'.2 = 0 := by
    rw [coordLaplacian_congr_of_eventuallyEq hHz]
    have hfl : ∀ i, coordFlux g (fun _ : Fin n → ℝ => (0 : ℝ)) i = fun _ => 0 := by
      intro i; funext z; simp [coordFlux, pd_const]
    simp [coordLaplacian, hfl, pd_const]
  simp only [hd, hL, deriv_const, add_zero]

/-- **The heat error of the chart parametrix is jointly smooth** in `(p, w)` for `t > 0`, `‖p − x‖ < r`. -/
theorem IsChartParametrix.contDiffOn_heatError (h : IsChartParametrix g U x N r u H Ω θ σ V)
    (hg : IsCoordMetric g U) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      deriv (fun s => H s q.1 q.2) t + coordLaplacian g (H t q.1) q.2) {q | ‖q.1 - x‖ < r} := by
  have hr := h.r_pos
  set W := {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - x‖ < r ∧ ‖q.2 - q.1‖ < r} with hWdef
  have hWo : IsOpen W := (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_fst).norm continuous_const)
  have hWΩ : W ⊆ Ω := fun q hq => h.mem_of_lt q.1 q.2 hq.1 hq.2
  have hW2U : ∀ q ∈ W, q.2 ∈ U := fun q hq => h.snd_mem q (hWΩ hq)
  set T := Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - x‖ < r} with hT
  have hTo : IsOpen T := isOpen_Ioi.prod (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
  have hJ := h.contDiffOn_joint hg
  set J : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z => H z.1 z.2.1 z.2.2 with hJdef
  -- the time derivative is the derivative of `J` along `(1, 0)`
  have hdt : ∀ q : (Fin n → ℝ) × (Fin n → ℝ), ‖q.1 - x‖ < r →
      deriv (fun s => H s q.1 q.2) t = fderiv ℝ J (t, q) (1, 0) := by
    intro q hq
    have hJd : HasFDerivAt J (fderiv ℝ J (t, q)) (t, q) :=
      ((hJ.contDiffAt (hTo.mem_nhds (show (t, q) ∈ T from ⟨show t ∈ Ioi 0 from ht, hq⟩))).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => ((s, q) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
    exact (hJd.comp_hasDerivAt t hline).deriv
  have hdts : ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ J (t, q) (1, 0))
      {q | ‖q.1 - x‖ < r} := by
    have h1 := (hJ.fderiv_of_isOpen (m := ∞) hTo (le_of_eq (by rfl))).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun q hq => (⟨show t ∈ Ioi 0 from ht, hq⟩ : (t, q) ∈ T))
    exact h1.clm_apply contDiffOn_const
  -- the Laplacian part is smooth on `W`
  have hHW : ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => H t q.1 q.2) W :=
    hJ.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => (⟨show t ∈ Ioi 0 from ht, hq.1⟩ : (t, q) ∈ T)
  have hLW : ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => coordLaplacian g (H t q.1) q.2) W :=
    hg.contDiffOn_coordLaplacian_param (F := fun q => H t q.1 q.2) hWo hW2U hHW
  intro q hq
  have hqo : {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - x‖ < r} ∈ 𝓝 q :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds hq
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hsupp : q.2 - q.1 ∈ tsupport θ
  · have hyp : ‖q.2 - q.1‖ < r := by
      have := h.θ_tsupport hsupp; rwa [mem_ball, _root_.dist_zero_right] at this
    have hqW : q ∈ W := ⟨hq, hyp⟩
    have hev : (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        deriv (fun s => H s q.1 q.2) t + coordLaplacian g (H t q.1) q.2) =ᶠ[𝓝 q]
          fun q => fderiv ℝ J (t, q) (1, 0) + coordLaplacian g (H t q.1) q.2 :=
      Filter.eventually_of_mem (Filter.inter_mem hqo (hWo.mem_nhds hqW)) fun q' hq' => by
        simp only; rw [hdt q' hq'.1]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ((hdts.contDiffAt hqo).add (hLW.contDiffAt (hWo.mem_nhds hqW)))
  · exact contDiffAt_const.congr_of_eventuallyEq (h.heatError_eventuallyEq_zero t hsupp)

end Lightlike
