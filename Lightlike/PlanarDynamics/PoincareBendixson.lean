import Lightlike.PlanarDynamics.OmegaPeriodic
import Lightlike.PlanarDynamics.OmegaApproach

/-!
# The Poincaré–Bendixson theorem

For a C¹ vector field `f` on the plane and a forward solution `γ` of `ẋ = f(x)` with bounded range on `[0, ∞)` (the
bounded forward orbit of `p = γ 0`), if the ω-limit set `ω(γ)` contains no zero of `f`, then `ω(γ)` is the orbit of a
non-constant periodic solution, and `γ` approaches it: `dist (γ t, ω(γ)) → 0` (`poincare_bendixson`). The ω-limit set
is `omegaSet γ`, which equals Mathlib's `omegaLimit atTop` of the curve (`omegaSet_eq_omegaLimit`).

The proof assembles: the solution through a point of `ω(γ)` is periodic (`exists_periodic_through`), its orbit is all
of `ω(γ)` (`omegaSet_eq_range`), and a bounded forward orbit approaches its ω-limit set (`tendsto_infDist_omegaSet`).
These rest on the monotone order of the crossings of an orbit with a transversal (`crossings_monotone`, by the Jordan
curve theorem) and its consequence that a transversal meets `ω(γ)` in at most one point
(`omegaSet_inter_transversal_subsingleton`).

The example `poincare_bendixson_rotation` applies the theorem to the rotation field `(x, y) ↦ (−y, x)` and the solution
`(cos t, sin t)`.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

/-- **The Poincaré–Bendixson theorem.** For a C¹ field `f : ℝ × ℝ → ℝ × ℝ` and a forward solution `γ` of `ẋ = f(x)`
with bounded range on `[0, ∞)`, if `f` has no zero on the ω-limit set `ω(γ)`, then there is a non-constant periodic
solution `η` on the whole line whose orbit is `ω(γ)`, and `dist (γ t, ω(γ)) → 0` as `t → ∞`. -/
theorem poincare_bendixson {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ}
    (hγ : IsForwardSolution f γ) (hb : Bornology.IsBounded (γ '' Ici 0)) (hreg : ∀ x ∈ omegaSet γ, f x ≠ 0) :
    ∃ η : ℝ → ℝ × ℝ, (∀ t, HasDerivAt η (f (η t)) t) ∧ (∃ P > 0, Function.Periodic η P) ∧
      (∀ c, ∃ t, η t ≠ c) ∧ range η = omegaSet γ ∧
      Tendsto (fun t => infDist (γ t) (omegaSet γ)) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := omegaSet_nonempty hb
  obtain ⟨η, hη0, hη, P, hP, hper⟩ := exists_periodic_through hf hγ hb hreg hq
  refine ⟨η, fun t => (hη t).1, ⟨P, hP, hper⟩, fun c => ?_, omegaSet_eq_range hf hγ hb hreg hη hP hper,
    tendsto_infDist_omegaSet hb⟩
  by_contra hc
  push Not at hc
  have hconst : η = fun _ => c := funext hc
  have h0 := (hη 0).1
  rw [hconst] at h0
  exact hreg q hq (by rw [← hη0, hc 0]; exact ((hasDerivAt_const 0 c).unique h0).symm)

/-- **Non-vacuity**: the rotation field `(x, y) ↦ (−y, x)` and its solution `(cos t, sin t)` satisfy the hypotheses
of `poincare_bendixson` (the field is C¹, the orbit is bounded, and the field vanishes only at the origin, which is
not in the ω-limit set, a subset of the unit circle). -/
theorem poincare_bendixson_rotation :
    ∃ η : ℝ → ℝ × ℝ, (∀ t, HasDerivAt η ((fun x : ℝ × ℝ => (-x.2, x.1)) (η t)) t) ∧
      (∃ P > 0, Function.Periodic η P) ∧ (∀ c, ∃ t, η t ≠ c) ∧
      range η = omegaSet (fun t => (Real.cos t, Real.sin t)) ∧
      Tendsto (fun t => infDist (Real.cos t, Real.sin t) (omegaSet (fun t => (Real.cos t, Real.sin t)))) atTop
        (𝓝 0) := by
  set f : ℝ × ℝ → ℝ × ℝ := fun x => (-x.2, x.1)
  set γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
  have hf : ContDiff ℝ 1 f := by
    simp only [f]; exact (contDiff_snd.neg).prodMk contDiff_fst
  have hder : ∀ t, HasDerivAt γ (f (γ t)) t := fun t =>
    (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  have hγ : IsForwardSolution f γ :=
    ⟨fun t _ => (hder t).continuousAt.continuousWithinAt, fun t _ => hder t⟩
  -- the orbit lies on the closed unit sphere `{x | x.1 ^ 2 + x.2 ^ 2 = 1}`
  set C : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 = 1}
  have hC : IsClosed C := isClosed_eq (by fun_prop) continuous_const
  have hγC : γ '' Ici 0 ⊆ C := by
    rintro _ ⟨t, -, rfl⟩; exact Real.cos_sq_add_sin_sq t
  have hb : Bornology.IsBounded (γ '' Ici 0) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
    rintro _ ⟨t, -, rfl⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by simpa using Real.abs_cos_le_one t) (by simpa using Real.abs_sin_le_one t)
  have hreg : ∀ x ∈ omegaSet γ, f x ≠ 0 := by
    intro x hx h0
    have hxC : x ∈ C := hC.closure_subset_iff.2 hγC (omegaSet_subset_closure hx)
    simp only [f, Prod.mk_eq_zero, neg_eq_zero] at h0
    simp only [C, mem_ofPred_eq, h0.1, h0.2] at hxC
    norm_num at hxC
  exact poincare_bendixson hf hγ hb hreg

end Lightlike.PlanarDynamics
