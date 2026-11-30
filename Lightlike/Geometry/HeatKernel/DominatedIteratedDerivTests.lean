import Mathlib
import Lightlike.Geometry.HeatKernel.DominatedIteratedDeriv

/-!
# Tests: iterated derivatives under a dominated integral

Non-vacuity of `Lightlike.contDiffOn_integral_of_dominated` for the identity of `ℝ` on the unit ball, integrated
against the Dirac measure of a point, at order `ℓ = 0`.
-/

open Set MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Lightlike.DominatedIteratedDerivTests

example : ContDiffOn ℝ (0 : ℕ) (fun a : ℝ => ∫ _q : Unit, a ∂(Measure.dirac ())) (ball 0 1) :=
  contDiffOn_integral_of_dominated (F := fun a (_ : Unit) => a) (g := fun _ => 1) isOpen_ball
    (Filter.Eventually.of_forall fun _ => contDiffOn_id) (fun _ _ _ _ => aestronglyMeasurable_const)
    (integrable_const _) (fun m hm => Filter.Eventually.of_forall fun _ a ha => by
      obtain rfl : m = 0 := by omega
      rw [norm_iteratedFDerivWithin_zero]
      have : |a| < 1 := by simpa [mem_ball, Real.dist_eq] using ha
      simpa using this.le)

end Lightlike.DominatedIteratedDerivTests
