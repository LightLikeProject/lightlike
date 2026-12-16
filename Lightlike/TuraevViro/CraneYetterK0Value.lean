import Lightlike.TuraevViro.CraneYetterGaussK0
import Lightlike.TuraevViro.GaussSumQuadratic

/-!
# The `+1`-framed Kirby-coloured unknot is `√N κ` at every level

With `A = e^{iπ/(2r)}` and `θ_n = (-1)^n A^{n(n+2)}`, `Σ_{n ≤ r-2} Δ_n² θ_n = √N · κ` for every `r ≥ 2`,
with `N = cyN r` and Crane–Kauffman–Yetter's `κ = ckyKappa r` (`sum_tlDelta_sq_twist_eq`). The sum is reduced to
the quadratic Gauss sum `H(r) = Σ_{m < 2r} e^{iπm²/(2r)}` in `CraneYetterGaussK0`, and `H(r) = (1 + i)√r` is
`GaussSum.sum_range_exp_sq_eq`.
-/

open Finset

namespace Lightlike.TV

/-- `H(r) = Σ_{m < 2r} A^{m²} = (1 + i)√r` for every `r ≥ 1`. -/
theorem gaussH_eq {r : ℕ} (hr : 1 ≤ r) : gaussH r = (1 + Complex.I) * (Real.sqrt r : ℂ) := by
  rw [← GaussSum.sum_range_exp_sq_eq hr, gaussH]
  refine sum_congr rfl fun m _ => ?_
  rw [qHalf, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The `+1`-framed unknot coloured by the Kirby colour is `√N κ`.** For every `r ≥ 2`,
`Σ_{n ≤ r-2} Δ_n² (-1)^n A^{n(n+2)} = √N · κ` with `N = cyN r` and `κ = ckyKappa r`. -/
theorem sum_tlDelta_sq_twist_eq {r : ℕ} (hr : 2 ≤ r) :
    ∑ n ∈ range (r - 1), (tlDelta r n : ℂ) ^ 2 * ((-1) ^ n * qHalf r ^ (n * (n + 2))) =
      (Real.sqrt (cyN r) : ℂ) * ckyKappa r :=
  sum_tlDelta_sq_twist_of_gaussH hr (gaussH_eq (by omega))

end Lightlike.TV
