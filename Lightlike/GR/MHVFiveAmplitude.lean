import Lightlike.GR.TestsMHVFive

/-!
# The Parke-Taylor formula for five gluons from the Feynman rules

`trueAmp_eq_ptN` holds on any class of kinematics closed under the reductions of the induction. For five gluons the
class `Gen5` (generic five-gluon kinematics with the three-particle propagators, distinct poles and pole spinors of
the channel `[1, 3]`) is closed (`Gen5_closed`), so on it the colour-ordered Berends-Giele amplitude is the
Parke-Taylor amplitude (`trueAmp_five`). The class is nonempty: the explicit rational point `l5, lt5` lies in it for
every position of the second negative gluon (`gen5_point`), where the formula holds (`trueAmp_five_point`).
-/

namespace Lightlike.SpinorHelicity

open Lightlike.SpinorHelicity.Tests

/-- **The Parke-Taylor formula for five gluons from the Feynman rules**: on the five-gluon kinematics of the closed
class `Gen5`, with references whose brackets with the relevant spinors are nonzero, the colour-ordered
Berends-Giele amplitude is `⟨0j⟩⁴/(⟨01⟩ ⋯ ⟨40⟩)`. -/
theorem trueAmp_five (j : ℕ) (l lt : ℕ → Fin 2 → ℂ) (qs qa : Fin 2 → ℂ) (hG : Gen5 2 j l lt)
    (hqs : ∀ t ≤ 4, (t = 0 ∨ t = j) → squareBr qs (l t) ≠ 0)
    (hqa : ∀ t ≤ 4, ¬ (t = 0 ∨ t = j) → angleBr qa (lt t) ≠ 0) :
    trueAmp 2 j l lt qs qa = ptN 2 j lt :=
  trueAmp_eq_ptN Gen5 Gen5_closed 2 j l lt qs qa hG hqs hqa

/-- **Non-vacuity at five gluons**: at the explicit rational point `l5, lt5` of `Gen5` the Berends-Giele amplitude
is the Parke-Taylor amplitude, for every position `1 ≤ j ≤ 4` of the second negative gluon. -/
theorem trueAmp_five_point (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    trueAmp 2 j l5 lt5 ![-6, -5] ![-6, -6] = ptN 2 j lt5 := by
  refine trueAmp_five j l5 lt5 _ _ (gen5_point j hj hj4) ?_ ?_
  · intro t ht hneg
    interval_cases t <;> simp [squareBr_eq, l5] <;> norm_num
  · intro t ht hneg
    interval_cases t <;> simp_all [angleBr_eq, lt5] <;> norm_num

end Lightlike.SpinorHelicity
