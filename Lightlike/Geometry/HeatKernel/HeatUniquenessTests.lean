import Mathlib
import Lightlike.Geometry.HeatKernel.HeatUniqueness
import Lightlike.Geometry.FlatTorusRiemannian
import Lightlike.Geometry.HeatKernel.ManifoldHeatError

/-!
# Tests: uniqueness for the heat equation

Non-vacuity of `Lightlike.heat_unique` on the flat torus `(ℝ/ℤ)²`: the hypotheses hold for the zero solution, whose
conclusion is then checked; the theorem is applied with all hypotheses discharged.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.HeatUniquenessTests

open Lightlike.FlatTorus

example : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : FlatTorus 2, (fun (_ : ℝ) (_ : FlatTorus 2) => (0 : ℝ)) t x = 0 := by
  refine heat_unique (flatRiemannian 2) (u' := fun _ _ => 0) (fun _ _ => continuous_const)
    (fun _ => continuousOn_const) (fun _ _ => ⟨0, fun _ _ _ => by simp⟩) (fun _ _ => continuous_const)
    (fun _ _ _ _ => ⟨0, fun _ _ _ => by simp⟩)
    (fun _ => rfl) (fun _ _ => contMDiff_const) (fun _ _ _ => hasDerivAt_const _ _) (fun t _ x => ?_)
  have h : (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun _ : FlatTorus 2 => (0 : ℝ)) x = 0 :=
    (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami_zero x
  rw [h, add_zero]

end Lightlike.HeatUniquenessTests
