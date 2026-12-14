import Lightlike.Asymptotics.RacahSaddles.Cancellation
import Lightlike.Asymptotics.SaddleAssemblyTests

/-!
# The cancellation in Racah's sum grows without bound

For the regular tetrahedron with spins `n`, the absolute values of the terms of Racah's alternating sum add up to
more than any fixed multiple of the absolute value of the sum, for all large `n`
(`racah_cancellation_regular_unbounded`). A real-variable estimate that controls the terms in absolute value (a
Riemann sum, Euler–Maclaurin) therefore cannot give the sum, at any precision, for large spins; the instances at
spins `10`, `20`, `40` are `racah_cancellation_regular_ten`, `_twenty`, `_forty`.

The statement is multiplied out (`C · |sum| ≤ Σ |terms|`) rather than a ratio, so that it holds without a junk value
where the sum vanishes.
-/

open Finset Filter

namespace Lightlike.Asymptotics

/-- **The real-variable estimate fails for all large spins**: for the regular tetrahedron with spins `n`, for every
constant `C`, the absolute values of the terms of Racah's sum add up to more than `C` times the absolute value of the
sum, for all large `n`. -/
theorem racah_cancellation_regular_unbounded (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      C * |racahSum (fun _ => n)| ≤ ∑ t ∈ range (quadN (fun _ => n) 0 + 1), |racahSummand (fun _ => n) t| := by
  sorry

end Lightlike.Asymptotics
