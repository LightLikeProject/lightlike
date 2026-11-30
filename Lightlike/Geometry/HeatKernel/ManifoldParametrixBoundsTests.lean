import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrixBounds
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: bounds of the manifold parametrix

Non-vacuity of `Lightlike.ParametrixAtlas.abs_kernel_le`, `integral_abs_kernel_left_le` and
`integral_abs_kernel_right_le` on the flat torus `(ℝ/ℤ)²` at every order. Trust check of `rpow_mul_pi_div` at `n = 0`.
-/

open Set Manifold MeasureTheory
noncomputable section
namespace Lightlike.ManifoldParametrixBoundsTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, |A.kernel t x y| ≤ C * t ^ (-((2 : ℕ) : ℝ) / 2)) ∧
    (∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y,
      ∫ x, |A.kernel t x y| ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure ≤ C) ∧
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      ∫ y, |A.kernel t x y| ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure ≤ C := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.abs_kernel_le, A.integral_abs_kernel_left_le, A.integral_abs_kernel_right_le⟩

example : (1 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) * (Real.pi / (1 / 1)) ^ (((0 : ℕ) : ℝ) / 2) =
    (Real.pi / 1) ^ (((0 : ℕ) : ℝ) / 2) :=
  ParametrixAtlas.rpow_mul_pi_div (n := 0) one_pos one_pos

end Lightlike.ManifoldParametrixBoundsTests
