import Lightlike.Diagram.Chain01235Pilot.X1.Words

/-! Part 0 of the chain of the 0-1-2-3-5 chain, pilot at 1 x the default budget: its first 5 moves: the moves of part 0, checked by computation, and the check of the word after them. -/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

namespace Chain01235PilotX1

/-- Part 0: the moves take the word 0 to the word 1. -/
theorem x1_c0 : chainCheckP x1_m0 x1_w0 (BWord.tagX x1_w1) x1_cs0 = true := by
  decide +kernel

/-- The word 1 passes the check of the word 0. -/
theorem x1_o0 : okW (BWord.triPerm x1_w0) (BWord.labelList x1_w0) x1_w1 = true := by
  decide +kernel

/-- The bands of the word 0. -/
theorem x1_b0 : (BWord.bandsFrom [] x1_w0).isSome = true := by
  decide +kernel

end Chain01235PilotX1

end Lightlike.TemperleyLieb
