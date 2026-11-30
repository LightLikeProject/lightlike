import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatError
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the heat error of the manifold parametrix

Non-vacuity of `Lightlike.ParametrixAtlas.heatError_le` on the flat torus `(ℝ/ℤ)²` at every order: the heat error of the
glued parametrix is `O(t^{N − 1})`. Trust check: the Laplace–Beltrami operator of the zero function vanishes.
-/

open Set Manifold
noncomputable section
namespace Lightlike.ManifoldHeatErrorTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : FlatTorus 2,
    ∃ D, HasDerivAt (fun s => A.kernel s x y) D t ∧
      |D + (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x' => A.kernel t x' y) x| ≤
        C * t ^ ((N : ℝ) - (2 : ℕ) / 2) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.heatError_le⟩

example (x : FlatTorus 2) : (flatMetric 2).laplaceBeltrami (fun _ => (0 : ℝ)) x = 0 :=
  NondegMetric.laplaceBeltrami_zero _ x

end Lightlike.ManifoldHeatErrorTests
