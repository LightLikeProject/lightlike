import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldOperatorBound
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the parametrix operators on `C^ℓ(M)`

Non-vacuity of `Lightlike.ParametrixAtlas.kernelOp_isCBound` on the flat torus `(ℝ/ℤ)²` at every order and every `ℓ`:
the bound applies to the zero function (which has `C^ℓ` bound `0`). Trust check: the base density of the zero function
vanishes.
-/

open Set Manifold MeasureTheory
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldOperatorBoundTests

open Lightlike.FlatTorus

example (N ℓ : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    A.IsCBound ℓ (A.kernelOp t fun _ => 0) (C * 0) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  obtain ⟨C, hC0, hC⟩ := A.kernelOp_isCBound ℓ
  refine ⟨A, C, hC0, fun t ht => hC t ht _ contMDiff_const 0 fun i j hj p hp => ?_⟩
  have : ((fun _ : FlatTorus 2 => (0 : ℝ)) ∘ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm) = fun _ => 0 := rfl
  rw [this, iteratedFDeriv_fun_zero]; simp

example (N : ℕ) (A : ParametrixAtlas (flatRiemannian 2) N) (i : A.ι) (p : Fin 2 → ℝ) :
    A.baseDensity i (fun _ => 0) p = 0 := by
  simp only [ParametrixAtlas.baseDensity, mul_zero, ite_self]

end Lightlike.ManifoldOperatorBoundTests
