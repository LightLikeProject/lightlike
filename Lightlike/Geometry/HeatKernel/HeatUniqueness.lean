import Mathlib
import Lightlike.Spacetime.LaplaceBeltrami.Riemannian
import Lightlike.Spacetime.VolumeMeasureFinite

/-!
# Uniqueness for the heat equation on a compact Riemannian manifold

A solution `u` of the heat equation `∂ₜu + Δu = 0` on `(0, T) × M`, continuous on `[0, T) × M`, `C²` in space, with a
continuous time derivative and `u(0) = 0`, vanishes identically (`Lightlike.heat_unique`). The energy
`E(t) = ∫_M u(t)² dvol` is continuous on `[0, T)`, and `E'(t) = 2∫ u ∂ₜu = −2 ∫ u Δu ≤ 0` by the energy identity
`∫ u Δu = ∫ |du|² ≥ 0` (`NondegMetric.ofRiemannian_integral_mul_laplaceBeltrami_self_nonneg`). So `E` is antitone with
`E(0) = 0` and `E ≥ 0`, hence `E = 0` and `u = 0`. This is the uniqueness that makes the heat kernel independent of the
parametrix used to build it.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [SecondCountableTopology M] [T2Space M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x))

/-- **Uniqueness for the heat equation**: a solution of `∂ₜu + Δu = 0` on `(0, T) × M` with `u(0) = 0`, continuous on
`[0, T) × M`, `C²` in space and with a continuous time derivative, vanishes on `[0, T) × M`. -/
theorem heat_unique {u u' : ℝ → M → ℝ} {T : ℝ}
    (hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (hc' : ContinuousOn (fun p : ℝ × M => u' p.1 p.2) (Ioo 0 T ×ˢ univ))
    (h0 : ∀ x, u 0 x = 0) (hC2 : ∀ t ∈ Ioo 0 T, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (u t))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x, u' t x + (NondegMetric.ofRiemannian hR).laplaceBeltrami (u t) x = 0) :
    ∀ t ∈ Ico 0 T, ∀ x, u t x = 0 := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have hux : ∀ t ∈ Ico 0 T, Continuous (u t) := fun t ht =>
    continuousOn_univ.1 (hc.comp (f := fun x : M => ((t, x) : ℝ × M))
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨ht, mem_univ _⟩)
  set E : ℝ → ℝ := fun t => ∫ x, u t x ^ 2 ∂μ with hE
  intro t ht x
  set t₁ := (t + T) / 2 with ht₁
  have htT : t < T := ht.2
  have ht₁T : t₁ < T := by linarith
  have htt₁ : t ≤ t₁ := by linarith
  have ht₁0 : 0 ≤ t₁ := by linarith [ht.1]
  -- bounds of `u` on `[0, t₁] × M`
  have hK : IsCompact (Icc 0 t₁ ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hKs : Icc 0 t₁ ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ := fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨Bu, hBu⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
  -- continuity of the energy on `[0, t₁]`
  have hEc : ContinuousOn E (Icc 0 t₁) := by
    refine continuousOn_of_dominated (bound := fun _ => Bu ^ 2) (fun s hs => ?_) (fun s hs => ?_)
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    · exact ((hux s ⟨hs.1, by linarith [hs.2]⟩).pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBu (s, x) ⟨hs, mem_univ _⟩) 2
    · exact (hc.comp (f := fun s : ℝ => ((s, x) : ℝ × M)) (Continuous.continuousOn (by fun_prop))
        fun s hs => ⟨⟨hs.1, by linarith [hs.2]⟩, mem_univ _⟩).pow 2
  -- the derivative of the energy on `(0, t₁)`
  have hEd : ∀ s ∈ Ioo 0 t₁, HasDerivAt E (∫ x, 2 * u s x * u' s x ∂μ) s := by
    intro s hs
    set δ := min (s / 2) ((t₁ - s) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hKb : IsCompact (Icc (s - δ) (s + δ) ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
    have hKb' : Icc (s - δ) (s + δ) ×ˢ (univ : Set M) ⊆ Ioo 0 T ×ˢ univ := fun p hp =>
      ⟨⟨by linarith [hp.1.1, min_le_left (s / 2) ((t₁ - s) / 2)], by
        linarith [hp.1.2, min_le_right (s / 2) ((t₁ - s) / 2)]⟩, mem_univ _⟩
    obtain ⟨Bu', hBu'⟩ := hKb.exists_bound_of_continuousOn (hc'.mono hKb')
    obtain ⟨Bu2, hBu2⟩ := hKb.exists_bound_of_continuousOn
      (hc.mono (hKb'.trans fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩))
    have hball : ∀ τ ∈ ball s δ, τ ∈ Icc (s - δ) (s + δ) := fun τ hτ => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    have hpos : ∀ τ ∈ ball s δ, τ ∈ Ioo 0 T := fun τ hτ =>
      ⟨by linarith [(hball τ hτ).1, min_le_left (s / 2) ((t₁ - s) / 2)],
        by linarith [(hball τ hτ).2, min_le_right (s / 2) ((t₁ - s) / 2)]⟩
    have hu'x : ∀ τ ∈ Ioo 0 T, Continuous (u' τ) := fun τ hτ =>
      continuousOn_univ.1 (hc'.comp (f := fun x : M => ((τ, x) : ℝ × M))
        (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hτ, mem_univ _⟩)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s) (s := ball s δ)
      (F := fun τ x => u τ x ^ 2) (F' := fun τ x => 2 * u τ x * u' τ x) (bound := fun _ => 2 * Bu2 * Bu')
      (ball_mem_nhds s hδ0)
      (Filter.eventually_of_mem (ball_mem_nhds s hδ0) fun τ hτ =>
        ((hux τ ⟨(hpos τ hτ).1.le, (hpos τ hτ).2⟩).pow 2).aestronglyMeasurable)
      (((hux s ⟨hs.1.le, by linarith [hs.2]⟩).pow 2).integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)))
      (((continuous_const.mul (hux s ⟨hs.1.le, by linarith [hs.2]⟩)).mul
        (hu'x s ⟨hs.1, by linarith [hs.2]⟩)).aestronglyMeasurable)
      (Eventually.of_forall fun x τ hτ => by
        rw [norm_mul, norm_mul, Real.norm_two]
        have h1 := hBu2 (τ, x) ⟨hball τ hτ, mem_univ _⟩
        have h2 := hBu' (τ, x) ⟨hball τ hτ, mem_univ _⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (norm_nonneg _)
          (mul_nonneg zero_le_two ((norm_nonneg _).trans h1)))
      (integrable_const _)
      (Eventually.of_forall fun x τ hτ => by
        have := (hd τ (hpos τ hτ) x).mul (hd τ (hpos τ hτ) x)
        convert this using 1
        · funext s'; simp only [Pi.mul_apply]; ring
        · ring)
    exact h.2
  -- the energy is antitone
  have hEanti : AntitoneOn E (Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hEc ?_ ?_
    · rw [interior_Icc]; exact fun s hs => (hEd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1, by linarith [hs.2]⟩
      rw [(hEd s hs).deriv]
      have hrw : ∫ x, 2 * u s x * u' s x ∂μ =
          -(2 * ∫ x, u s x * (NondegMetric.ofRiemannian hR).laplaceBeltrami (u s) x ∂μ) := by
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have := hheat s hs' x
        simp only
        rw [show u' s x = -(NondegMetric.ofRiemannian hR).laplaceBeltrami (u s) x by linarith]
        ring
      rw [hrw]
      have := NondegMetric.ofRiemannian_integral_mul_laplaceBeltrami_self_nonneg hR (hC2 s hs')
      linarith
  have hE0 : E 0 = 0 := by simp [hE, h0]
  have hEt : E t ≤ 0 := hE0 ▸ hEanti ⟨le_rfl, ht₁0⟩ ⟨ht.1, htt₁⟩ ht.1
  have hEt0 : E t = 0 := le_antisymm hEt (integral_nonneg fun x => sq_nonneg _)
  -- `∫ u(t)² = 0` forces `u(t) = 0`
  have hut := hux t ht
  have hint : Integrable (fun x => u t x ^ 2) μ := (hut.pow 2).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u t x)) hint).1 hEt0
  have heq := (Continuous.ae_eq_iff_eq μ (hut.pow 2) continuous_const).1 hae
  have h2 : u t x ^ 2 = 0 := congrFun heq x
  exact (pow_eq_zero_iff two_ne_zero).1 h2

end Lightlike
