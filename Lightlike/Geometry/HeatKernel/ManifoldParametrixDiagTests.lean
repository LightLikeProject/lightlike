import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrixDiag
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the diagonal of the manifold parametrix

On the flat torus `(ℝ/ℤ)²`, for every atlas of every order: `u₀ = 1` (`diagCoeff_zero`), the coefficients are
continuous, and at order `0` the diagonal is `(4πt)^{-1} u₀ = (4πt)^{-1}` (`kernel_diag`).
-/

open Set Manifold
noncomputable section
namespace Lightlike.ManifoldParametrixDiagTests

open Lightlike.FlatTorus

example (A : ParametrixAtlas (flatRiemannian 2) 0) {t : ℝ} (ht : 0 < t) (x : FlatTorus 2) :
    A.kernel t x x = (4 * Real.pi * t) ^ (-((2 : ℕ) : ℝ) / 2) := by
  rw [A.kernel_diag ht x]; simp [A.diagCoeff_zero]

example (N k : ℕ) (A : ParametrixAtlas (flatRiemannian 2) N) : Continuous (A.diagCoeff k) :=
  A.continuous_diagCoeff k

end Lightlike.ManifoldParametrixDiagTests
