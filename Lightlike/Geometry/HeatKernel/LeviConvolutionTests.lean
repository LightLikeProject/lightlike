import Mathlib
import Lightlike.Geometry.HeatKernel.LeviConvolution

/-!
# Tests: Levi's convolution

Non-vacuity of `abs_levi_iter_le` for the constant remainder `R = 1` on a one-point space with the Dirac measure
(`a = 1`, `α = 0`): `|r^{(k)}(t)| ≤ t^k / k!`. Trust check: the convolution of the constant kernel `1` with itself is
`t`, within the bound `t^{1}` of `abs_levi_conv_le`.
-/

open Set MeasureTheory Nat
noncomputable section
namespace Lightlike.LeviConvolutionTests

example (k : ℕ) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : Unit,
    |levi_iter (Measure.dirac ()) (fun _ _ _ => (1 : ℝ)) k t x y| ≤
      1 ^ (k + 1) * ((Measure.dirac ()) univ).toReal ^ k / k ! * t ^ ((k + 1 : ℕ) * (0 : ℝ) + k) :=
  abs_levi_iter_le (Measure.dirac ()) zero_le_one le_rfl (fun τ _ _ _ => by simp) k

example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |levi_conv (Measure.dirac ()) (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => (1 : ℝ)) t () ()| ≤
      1 * 1 * ((Measure.dirac ()) univ).toReal * t ^ ((0 : ℝ) + 0 + 1) / (0 + 1) :=
  abs_levi_conv_le (Measure.dirac ()) zero_le_one zero_le_one le_rfl le_rfl (fun _ _ _ _ => by simp)
    (fun _ _ _ _ => by simp) t ht () ()

end Lightlike.LeviConvolutionTests
