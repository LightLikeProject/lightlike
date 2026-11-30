import Mathlib
import Lightlike.Geometry.HeatKernel.KernelOpLaplacian
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the Laplacian and the heat error of the parametrix operators

Non-vacuity of `Lightlike.ParametrixAtlas.laplaceBeltrami_kernelOp` and `kernelOp_heat` on the flat torus `(ℝ/ℤ)²` at
every order `N`, for the constant function `1`; and a check of `Lightlike.pd_eq_iteratedFDeriv_one` on a coordinate.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.KernelOpLaplacianTests

open Lightlike.FlatTorus

example (N : ℕ) (x : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (A.kernelOp 1 fun _ => 1) x =
      ∫ z, (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x' => A.kernel 1 x' z) x * 1
        ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.laplaceBeltrami_kernelOp one_pos continuous_const x⟩

example (N : ℕ) (x : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∃ D,
    HasDerivAt (fun s => A.kernelOp s (fun _ => 1) x) D 1 ∧
      D + (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (A.kernelOp 1 fun _ => 1) x =
        ∫ z, A.heatErr 1 x z * 1 ∂(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.kernelOp_heat one_pos continuous_const x⟩

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (A.kernelOp 1 fun _ => 1) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.contMDiff_kernelOp one_pos continuous_const⟩

example (y : Fin 2 → ℝ) : pd 0 (fun w : Fin 2 → ℝ => w 0) y =
    iteratedFDeriv ℝ 1 (fun w : Fin 2 → ℝ => w 0) y (fun _ => Pi.single 0 1) :=
  pd_eq_iteratedFDeriv_one 0 y

end Lightlike.KernelOpLaplacianTests
