import Mathlib
import Lightlike.Geometry.FlatTorusMetric

/-!
# The flat torus as a Riemannian manifold

The flat metric of the torus `(ℝ/ℤ)ⁿ` (`Lightlike.FlatTorus.flatMetric`, the pullback of the Euclidean form of `ℂⁿ`) is a smooth
Riemannian metric in the sense of Mathlib (`Bundle.ContMDiffRiemannianMetric`): in every chart it is `Σ vᵢ wᵢ`
(`Lightlike.FlatTorus.flatMetric_g_self`), positive on nonzero vectors, with bounded unit ball (`Lightlike.FlatTorus.flatRiemannian`).
Its nondegenerate metric is `flatMetric` itself (`Lightlike.FlatTorus.ofRiemannian_flatRiemannian`). This is the standard compact
example on which the heat-kernel constructions are tested.
-/

open Set Manifold Topology Filter Complex
open scoped ContDiff Real

noncomputable section

namespace Lightlike

namespace FlatTorus

variable {n : ℕ}

/-- **The flat metric in coordinates**: `g_x(v, v) = Σ vᵢ²`. -/
theorem flatMetric_g_self (x : FlatTorus n) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (flatMetric n).g x v v = ∑ i, v i * v i := by
  show pullbackForm (I := 𝓘(ℝ, Fin n → ℝ)) euclidForm torusEmb x v v = _
  rw [pullbackForm_apply, dι_torusEmb]
  exact euclidForm_torusEmbDeriv _ v v

/-- **The flat torus is a Riemannian manifold.** -/
def flatRiemannian (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : FlatTorus n => TangentSpace 𝓘(ℝ, Fin n → ℝ) x) where
  inner x := (flatMetric n).g x
  symm x v w := (flatMetric n).symm x v w
  pos x v hv := by
    rw [flatMetric_g_self]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    exact lt_of_lt_of_le (mul_self_pos.2 hi)
      (Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  isVonNBounded x := by
    refine (NormedSpace.isVonNBounded_iff (𝕜 := ℝ) (E := Fin n → ℝ)).2 ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun v hv => ?_
    have hv' : ∑ i, v i * v i < 1 := by
      have h := flatMetric_g_self x v
      have hv2 : (flatMetric n).g x v v < 1 := hv
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : v i * v i ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    nlinarith
  contMDiff := (flatMetric n).contMDiff

/-- The nondegenerate metric of `flatRiemannian` is the flat metric. -/
theorem ofRiemannian_flatRiemannian : NondegMetric.ofRiemannian (flatRiemannian n) = flatMetric n := rfl

end FlatTorus

end Lightlike
