import Lightlike.Diagram.WalkRelabel
import Lightlike.TuraevViro.Star24AfterWords

/-!
# Walk certificates of the joins: the labels

The walks of the join steps are checked with each face set coded by a natural number, its bits (`labDec`), which
the kernel compares fast; `closedVal_mapLab_eq_of_stepPath` carries a checked walk back to the face sets.
-/

namespace Lightlike.TV.JoinWalk

open Lightlike.TemperleyLieb

/-- The face set coded by the bits of `n`: the face `i` is in the set when the bit `i` of `n` is set. -/
def labDec (n : ℕ) : Lab := Finset.univ.filter fun i : Fin 6 => n.testBit i

/-- The code `0` is the empty face set, the default label. -/
theorem labDec_zero : labDec 0 = default := by decide

/-- Trust check: the code `0b111000` is the face set `345`. -/
example : labDec 56 = {3, 4, 5} := by decide

end Lightlike.TV.JoinWalk
