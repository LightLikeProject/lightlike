import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Transversal sections of a planar vector field

For a continuous field `f : ℝ × ℝ → ℝ × ℝ` and a regular point `x₀` (`f x₀ ≠ 0`), let `n = (f₂ x₀, −f₁ x₀)` be
`f x₀` turned by a right angle, `det (u, v) = u₁ v₂ − u₂ v₁`, and `φ x = det (n, x − x₀)` the signed distance
(times `|f x₀|`) from the line `ℓ = x₀ + ℝ n` through `x₀` perpendicular to `f x₀`.

## Main results

* `exists_transversal`: there is `δ > 0` with `det (n, f x) > 0` for all `x` in the ball `B(x₀, δ)`; the segment
  `Σ = {x₀ + s n : |s| < δ / ‖n‖}` of `ℓ` lies in that ball, so `f` is transverse to `Σ`, always pointing to the
  side `φ > 0`.
* `strictMonoOn_phi_comp`: along a solution of `ẋ = f(x)` that stays in `B(x₀, δ)` on an interval, `φ` is strictly
  increasing, so the solution meets the line `ℓ` (and the transversal `Σ`) at most once there
  (`eq_of_phi_eq_zero`), crossing it from `φ < 0` to `φ > 0`.

This is the existence half of the transversal step of the Poincaré–Bendixson theorem. The other half, that
successive crossings of one orbit with a transversal are monotone along it, needs the Jordan curve theorem and is
not proven here.
-/

open Set Metric

namespace Lightlike.PlanarDynamics

/-- `det (u, v) = u₁ v₂ − u₂ v₁`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `f x₀` turned by a right angle, `(f₂ x₀, −f₁ x₀)`: the direction of the transversal. -/
def transDir (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) : ℝ × ℝ := ((f x₀).2, -(f x₀).1)

/-- The side function `φ x = det (n, x − x₀)`: zero on the line `x₀ + ℝ n`. -/
def phi (f : ℝ × ℝ → ℝ × ℝ) (x₀ x : ℝ × ℝ) : ℝ := det2 (transDir f x₀) (x - x₀)

lemma det2_transDir_self (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) :
    det2 (transDir f x₀) (f x₀) = (f x₀).1 ^ 2 + (f x₀).2 ^ 2 := by
  simp [det2, transDir]; ring

lemma phi_line (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) (s : ℝ) : phi f x₀ (x₀ + s • transDir f x₀) = 0 := by
  simp [phi, det2, transDir]; ring

/-- **Transversal at a regular point**: `det (n, f x) > 0` on a ball about `x₀`. -/
theorem exists_transversal {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) {x₀ : ℝ × ℝ} (hx₀ : f x₀ ≠ 0) :
    ∃ δ > 0, ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x) := by
  have hpos : 0 < det2 (transDir f x₀) (f x₀) := by
    rw [det2_transDir_self]
    by_contra h
    push Not at h
    apply hx₀
    have h1 : (f x₀).1 = 0 := by nlinarith [sq_nonneg (f x₀).1, sq_nonneg (f x₀).2]
    have h2 : (f x₀).2 = 0 := by nlinarith [sq_nonneg (f x₀).1, sq_nonneg (f x₀).2]
    exact Prod.ext h1 h2
  have hc : Continuous fun x => det2 (transDir f x₀) (f x) := by
    unfold det2; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc) x₀ hpos
  exact ⟨δ, hδ, fun x hx => h hx⟩

/-- The transversal segment `{x₀ + s n : |s| < δ / ‖n‖}` lies in the ball `B(x₀, δ)`. -/
lemma segment_mem_ball {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx₀ : f x₀ ≠ 0) {δ s : ℝ}
    (hs : |s| < δ / ‖transDir f x₀‖) : x₀ + s • transDir f x₀ ∈ ball x₀ δ := by
  have hn : transDir f x₀ ≠ 0 := by
    intro h; apply hx₀
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp [transDir] at h1 h2; exact Prod.ext h2 h1
  have hn' : 0 < ‖transDir f x₀‖ := norm_pos_iff.2 hn
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rwa [lt_div_iff₀ hn'] at hs

/-- **Along a solution in the ball, `φ` increases strictly**: its derivative is `det (n, f (γ t)) > 0`. -/
theorem strictMonoOn_phi_comp {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ}
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (f (γ t)) t) (hball : ∀ t ∈ I, γ t ∈ ball x₀ δ) :
    StrictMonoOn (fun t => phi f x₀ (γ t)) I := by
  have hd : ∀ t ∈ I, HasDerivAt (fun t => phi f x₀ (γ t)) (det2 (transDir f x₀) (f (γ t))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => (γ t).1) (f (γ t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have h2 : HasDerivAt (fun t => (γ t).2) (f (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have := ((h2.sub_const x₀.2).const_mul (transDir f x₀).1).sub ((h1.sub_const x₀.1).const_mul (transDir f x₀).2)
    convert this using 1 <;> rfl
  exact strictMonoOn_of_deriv_pos hI (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hδ _ (hball t (interior_subset ht)))

/-- **At most one crossing**: a solution that stays in `B(x₀, δ)` on an interval meets the line `φ = 0` at most once
there, and it crosses from `φ < 0` (before) to `φ > 0` (after). -/
theorem eq_of_phi_eq_zero {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ}
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (f (γ t)) t) (hball : ∀ t ∈ I, γ t ∈ ball x₀ δ) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (e₁ : phi f x₀ (γ t₁) = 0) (e₂ : phi f x₀ (γ t₂) = 0) :
    t₁ = t₂ ∧ (∀ s ∈ I, s < t₁ → phi f x₀ (γ s) < 0) ∧ ∀ s ∈ I, t₁ < s → 0 < phi f x₀ (γ s) := by
  have hm := strictMonoOn_phi_comp hδ hI hγ hball
  refine ⟨hm.injOn h₁ h₂ (e₁.trans e₂.symm), fun s hs hlt => ?_, fun s hs hlt => ?_⟩
  · have := hm hs h₁ hlt; simp only at this; linarith
  · have := hm h₁ hs hlt; simp only at this; linarith

end Lightlike.PlanarDynamics
