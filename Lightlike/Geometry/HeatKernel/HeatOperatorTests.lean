import Mathlib
import Lightlike.Geometry.HeatKernel.HeatOperator
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the heat operator on `L²` of the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.heatOp_props` and `Lightlike.ParametrixAtlas.heatOp_comp` on the flat
torus `(ℝ/ℤ)²` with an atlas of order `N = 3 ≥ n/2 + 2`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.HeatOperatorTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3,
    A.heatOp (1 / 4) ∘L A.heatOp (1 / 4) = A.heatOp (1 / 2) ∧
    IsCompactOperator (A.heatOp (1 / 2)) ∧ IsSelfAdjoint (A.heatOp (1 / 2)) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  obtain ⟨-, hc, hs, -, -⟩ := A.heatOp_props (by norm_num) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨A, ?_, hc, hs⟩
  rw [A.heatOp_comp (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Lightlike.HeatOperatorTests
