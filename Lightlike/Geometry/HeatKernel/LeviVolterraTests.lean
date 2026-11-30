import Mathlib
import Lightlike.Geometry.HeatKernel.LeviVolterra

/-!
# Tests: the Volterra equation

Non-vacuity of `levi_series_volterra` for the constant remainder `R = 1` on the one-point space with the Dirac measure,
where the equation reads `Φ(t) = 1 − ∫₀ᵗ Φ(s) ds` (whose solution is `e^{−t}`).
-/

open Set MeasureTheory
noncomputable section
namespace Lightlike.LeviVolterraTests

example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    levi_series (Measure.dirac ()) (fun _ _ _ => (1 : ℝ)) t () () =
      1 - levi_conv (Measure.dirac ()) (fun _ _ _ => (1 : ℝ))
        (levi_series (Measure.dirac ()) (fun _ _ _ => (1 : ℝ))) t () () :=
  levi_series_volterra (α := 0) zero_le_one le_rfl (fun _ _ _ _ => by simp) continuousOn_const ht () ()

end Lightlike.LeviVolterraTests
