import Mathlib
import Lightlike.Geometry.HeatKernel.DiagCoeffOne
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: `u₁ = R/6` on the flat torus

`Lightlike.ParametrixAtlas.diagCoeff_one` on the flat torus `(ℝ/ℤ)²` with an atlas of order `N = 3`: the first diagonal
heat coefficient is a sixth of the Levi-Civita scalar curvature.
-/

open Set Manifold
noncomputable section
namespace Lightlike.DiagCoeffOneTests

open Lightlike.FlatTorus

example : ∃ A : ParametrixAtlas (flatRiemannian 2) 3, ∀ x, A.diagCoeff 1 x =
    (leviCivita (NondegMetric.ofRiemannian (flatRiemannian 2))).scalarCurvatureAt
      (NondegMetric.ofRiemannian (flatRiemannian 2)) x / 6 := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) 3
  exact ⟨A, A.diagCoeff_one⟩

end Lightlike.DiagCoeffOneTests
