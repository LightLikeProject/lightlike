import Mathlib
import Lightlike.Geometry.HeatKernel.SmoothSeriesOn

/-!
# Tests: smooth series on an open preconnected set

`Lightlike.contDiffOn_infty_tsum_of_isPreconnected` on the series of constants `∑ 2^{-i}` on the unit ball of `ℝ`: the
bounds are `2^{-i}` at order `0` and `0` at every higher order.
-/

open Set Metric
open scoped ContDiff
namespace Lightlike.SmoothSeriesOnTests

example : ContDiffOn ℝ ∞ (fun x : ℝ => ∑' i : ℕ, (fun _ : ℝ => ((1 : ℝ) / 2) ^ i) x) (ball 0 1) :=
  contDiffOn_infty_tsum_of_isPreconnected isOpen_ball (convex_ball 0 1).isPreconnected
    (fun _ => contDiffOn_const) (v := fun k i => if k = 0 then ((1 : ℝ) / 2) ^ i else 0)
    (fun k => by
      by_cases hk : k = 0
      · simp only [hk, if_true]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      · simp only [hk, if_false]; exact summable_zero)
    fun k i x _ => by
      by_cases hk : k = 0
      · subst hk; simp
      · rw [iteratedFDeriv_const_of_ne hk]; simp [hk]

end Lightlike.SmoothSeriesOnTests
