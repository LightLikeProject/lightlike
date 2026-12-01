import Mathlib
import Lightlike.Spacetime.LaplaceBeltrami.Riemannian
import Lightlike.Spacetime.VolumeMeasureFinite

/-!
# Uniqueness for the heat equation on a compact Riemannian manifold

A solution `u` of the heat equation `∂ₜu + Δu = 0` on `(0, T) × M` with `u(0) = 0`, `C²` in space, continuous in
`t ∈ [0, T)` at every point and in `x` at every time, bounded on `[0, t₁] × M` for `t₁ < T`, with a time derivative
continuous in `x` and bounded on `[a, b] × M` for `0 < a ≤ b < T`, vanishes identically (`Lightlike.heat_unique`). The energy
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

/-- **Uniqueness for the heat equation**: a solution of `∂ₜu + Δu = 0` on `(0, T) × M` with `u(0) = 0`, continuous in
`t ∈ [0, T)` and in `x`, locally bounded, `C²` in space, with a time derivative continuous in `x` and locally bounded,
vanishes on `[0, T) × M`. -/
theorem heat_unique {u u' : ℝ → M → ℝ} {T : ℝ}
    (hcx : ∀ t ∈ Ico 0 T, Continuous (u t)) (hct : ∀ x, ContinuousOn (fun t => u t x) (Ico 0 T))
    (hbd : ∀ t₁ < T, ∃ B, ∀ t ∈ Icc 0 t₁, ∀ x, |u t x| ≤ B)
    (hcx' : ∀ t ∈ Ioo 0 T, Continuous (u' t))
    (hbd' : ∀ a b, 0 < a → b < T → ∃ B, ∀ t ∈ Icc a b, ∀ x, |u' t x| ≤ B)
    (h0 : ∀ x, u 0 x = 0) (hC2 : ∀ t ∈ Ioo 0 T, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (u t))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x, u' t x + (NondegMetric.ofRiemannian hR).laplaceBeltrami (u t) x = 0) :
    ∀ t ∈ Ico 0 T, ∀ x, u t x = 0 := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have hux : ∀ t ∈ Ico 0 T, Continuous (u t) := hcx
  set E : ℝ → ℝ := fun t => ∫ x, u t x ^ 2 ∂μ with hE
  intro t ht x
  set t₁ := (t + T) / 2 with ht₁
  have htT : t < T := ht.2
  have ht₁T : t₁ < T := by linarith
  have htt₁ : t ≤ t₁ := by linarith
  have ht₁0 : 0 ≤ t₁ := by linarith [ht.1]
  -- bounds of `u` on `[0, t₁] × M`
  obtain ⟨Bu, hBu⟩ := hbd t₁ ht₁T
  -- continuity of the energy on `[0, t₁]`
  have hEc : ContinuousOn E (Icc 0 t₁) := by
    refine continuousOn_of_dominated (bound := fun _ => Bu ^ 2) (fun s hs => ?_) (fun s hs => ?_)
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    · exact ((hux s ⟨hs.1, by linarith [hs.2]⟩).pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBu s hs x) 2
    · exact ((hct x).mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩).pow 2
  -- the derivative of the energy on `(0, t₁)`
  have hEd : ∀ s ∈ Ioo 0 t₁, HasDerivAt E (∫ x, 2 * u s x * u' s x ∂μ) s := by
    intro s hs
    set δ := min (s / 2) ((t₁ - s) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have ha0 : 0 < s - δ := by linarith [min_le_left (s / 2) ((t₁ - s) / 2)]
    have hbT : s + δ < T := by linarith [min_le_right (s / 2) ((t₁ - s) / 2)]
    obtain ⟨Bu', hBu'⟩ := hbd' (s - δ) (s + δ) ha0 hbT
    obtain ⟨Bu2, hBu2'⟩ := hbd (s + δ) hbT
    have hBu2 : ∀ τ ∈ Icc (s - δ) (s + δ), ∀ x, |u τ x| ≤ Bu2 := fun τ hτ x =>
      hBu2' τ ⟨by linarith [hτ.1], hτ.2⟩ x
    have hball : ∀ τ ∈ ball s δ, τ ∈ Icc (s - δ) (s + δ) := fun τ hτ => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    have hpos : ∀ τ ∈ ball s δ, τ ∈ Ioo 0 T := fun τ hτ =>
      ⟨by linarith [(hball τ hτ).1, min_le_left (s / 2) ((t₁ - s) / 2)],
        by linarith [(hball τ hτ).2, min_le_right (s / 2) ((t₁ - s) / 2)]⟩
    have hu'x : ∀ τ ∈ Ioo 0 T, Continuous (u' τ) := hcx'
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
        rw [norm_mul, norm_mul, Real.norm_two, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := hBu2 τ (hball τ hτ) x
        have h2 := hBu' τ (hball τ hτ) x
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (abs_nonneg _)
          (mul_nonneg zero_le_two ((abs_nonneg _).trans h1)))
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
