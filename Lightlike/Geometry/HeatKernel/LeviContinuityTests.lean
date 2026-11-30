import Mathlib
import Lightlike.Geometry.HeatKernel.LeviContinuity

/-!
# Tests: continuity of the Volterra series

Non-vacuity of `continuousOn_levi_series` and `abs_levi_series_le` for the constant remainder `R = 1` on the
one-point space with the Dirac measure: the series is continuous on `(0, 1] × X × X` and bounded by `e`.
-/

open Set MeasureTheory
noncomputable section
namespace Lightlike.LeviContinuityTests

example : ContinuousOn (fun p : ℝ × Unit × Unit => levi_series (Measure.dirac ()) (fun _ _ _ => (1 : ℝ))
    p.1 p.2.1 p.2.2) (leviDom Unit) :=
  continuousOn_levi_series (α := 0) zero_le_one le_rfl (fun _ _ _ _ => by simp) continuousOn_const

example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |levi_series (Measure.dirac ()) (fun _ _ _ => (1 : ℝ)) t () ()| ≤ Real.exp 1 := by
  have := (abs_levi_series_le (μ := Measure.dirac ()) (R := fun _ _ _ => (1 : ℝ)) (α := 0) zero_le_one le_rfl
    (fun _ _ _ _ => by simp) t ht () ()).2
  simpa using this

end Lightlike.LeviContinuityTests
