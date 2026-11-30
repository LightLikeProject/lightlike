import Mathlib
import Lightlike.Geometry.HeatKernel.ChartHeatErrorSmooth
import Lightlike.Geometry.HeatKernel.ParamLaplacian

/-!
# Joint smoothness of the chart heat error in time and space

The heat error `E(t, p, w) = ∂ₜH(t, p, w) + Δ_w H(t, p, w)` of the chart parametrix (`Lightlike.IsChartParametrix`)
is jointly smooth in `(t, p, w)` on `(0, ∞) × {‖p − x‖ < r}` (`Lightlike.IsChartParametrix.contDiffOn_heatError_joint`).
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
  {x : Fin n → ℝ} {N : ℕ} {r : ℝ} {u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
  {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} {θ : (Fin n → ℝ) → ℝ}
  {σ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {V : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}

/-- **Off the support of the cutoff the heat error vanishes**, at every time. -/
theorem IsChartParametrix.heatError_eq_zero (h : IsChartParametrix g U x N r u H Ω θ σ V) (t : ℝ)
    {q : (Fin n → ℝ) × (Fin n → ℝ)} (hq : q.2 - q.1 ∉ tsupport θ) :
    deriv (fun s => H s q.1 q.2) t + coordLaplacian g (H t q.1) q.2 = 0 :=
  (h.heatError_eventuallyEq_zero t hq).self_of_nhds

/-- **The heat error of the chart parametrix is jointly smooth in `(t, p, w)`** on `(0, ∞) × {‖p − x‖ < r}`. -/
theorem IsChartParametrix.contDiffOn_heatError_joint (h : IsChartParametrix g U x N r u H Ω θ σ V)
    (hg : IsCoordMetric g U) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      deriv (fun s => H s z.2.1 z.2.2) z.1 + coordLaplacian g (H z.1 z.2.1) z.2.2)
      (Ioi 0 ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - x‖ < r}) := by
  set T := Ioi (0 : ℝ) ×ˢ {q : (Fin n → ℝ) × (Fin n → ℝ) | ‖q.1 - x‖ < r} with hT
  have hTo : IsOpen T := isOpen_Ioi.prod (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
  have hJ := h.contDiffOn_joint hg
  set J : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z => H z.1 z.2.1 z.2.2 with hJdef
  -- the time derivative
  have hdt : ∀ z ∈ T, deriv (fun s => H s z.2.1 z.2.2) z.1 = fderiv ℝ J z (1, 0) := by
    intro z hz
    have hJd : HasFDerivAt J (fderiv ℝ J z) z :=
      ((hJ.contDiffAt (hTo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => ((s, z.2) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)))) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hJd.comp_hasDerivAt z.1 hline).deriv
  have hdts : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J z (1, 0)) T :=
    (hJ.fderiv_of_isOpen (m := ∞) hTo (le_of_eq (by rfl))).clm_apply contDiffOn_const
  -- the Laplacian part, with parameter `(t, p)`
  set Ω' := {q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) | 0 < q.1.1 ∧ ‖q.1.2 - x‖ < r ∧ ‖q.2 - q.1.2‖ < r} with hΩ'
  have hΩ'o : IsOpen Ω' := by
    refine (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt ((continuous_snd.comp continuous_fst).sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_snd.sub (continuous_snd.comp continuous_fst)).norm continuous_const))
  have hΩ'U : ∀ q ∈ Ω', q.2 ∈ U := fun q hq => h.snd_mem (q.1.2, q.2) (h.mem_of_lt _ _ hq.2.1 hq.2.2)
  set e : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) := fun q => (q.1.1, (q.1.2, q.2)) with he
  have hFs : ContDiffOn ℝ ∞ (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => H q.1.1 q.1.2 q.2) Ω' :=
    hJ.comp (f := e) (by fun_prop : ContDiff ℝ ∞ _).contDiffOn fun q hq => ⟨hq.1, hq.2.1⟩
  have hL := hg.contDiffOn_coordLaplacian_param hΩ'o hΩ'U hFs
  set W := {z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < z.1 ∧ ‖z.2.1 - x‖ < r ∧ ‖z.2.2 - z.2.1‖ < r} with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).norm
        continuous_const))
  have hLW : ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => coordLaplacian g (H z.1 z.2.1) z.2.2) W :=
    hL.comp (f := fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => ((z.1, z.2.1), z.2.2))
      (by fun_prop : ContDiff ℝ ∞ _).contDiffOn fun z hz => hz
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hsupp : z.2.2 - z.2.1 ∈ tsupport θ
  · have hyp : ‖z.2.2 - z.2.1‖ < r := by
      have := h.θ_tsupport hsupp; rwa [mem_ball, _root_.dist_zero_right] at this
    have hzW : z ∈ W := ⟨hz.1, hz.2, hyp⟩
    have hev : (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        deriv (fun s => H s z.2.1 z.2.2) z.1 + coordLaplacian g (H z.1 z.2.1) z.2.2) =ᶠ[𝓝 z]
          fun z => fderiv ℝ J z (1, 0) + coordLaplacian g (H z.1 z.2.1) z.2.2 :=
      Filter.eventually_of_mem (hTo.mem_nhds hz) fun z' hz' => by simp only; rw [hdt z' hz']
    exact ContDiffAt.congr_of_eventuallyEq ((hdts.contDiffAt (hTo.mem_nhds hz)).add
      (hLW.contDiffAt (hWo.mem_nhds hzW))) hev
  · have hO : IsOpen {z' : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | z'.2.2 - z'.2.1 ∉ tsupport θ} :=
      (isClosed_tsupport θ).isOpen_compl.preimage
        ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd))
    exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hsupp) fun z' hz' => h.heatError_eq_zero z'.1 hz')

end Lightlike
