import Lightlike.Diagram.Chain01235Pilot.X4.Words

/-! Part 0 of the chain of the 0-1-2-3-5 chain, pilot at 4 x the default budget: its first 23 moves: the moves of part 0, checked by computation, and the check of the word after them. -/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

namespace Chain01235PilotX4

/-- Part 0: the moves take the word 0 to the word 1. -/
theorem x4_c0 : chainCheckP x4_m0 x4_w0 (BWord.tagX x4_w1) x4_cs0 = true := by
  decide +kernel

/-- The word 1 passes the check of the word 0. -/
theorem x4_o0 : okW (BWord.triPerm x4_w0) (BWord.labelList x4_w0) x4_w1 = true := by
  decide +kernel

/-- The bands of the word 0. -/
theorem x4_b0 : (BWord.bandsFrom [] x4_w0).isSome = true := by
  decide +kernel

end Chain01235PilotX4

end Lightlike.TemperleyLieb
