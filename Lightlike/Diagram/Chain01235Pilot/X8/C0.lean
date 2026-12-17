import Lightlike.Diagram.Chain01235Pilot.X8.Words

/-! Part 0 of the chain of the 0-1-2-3-5 chain, pilot at 8 x the default budget: its first 47 moves: the moves of part 0, checked by computation, and the check of the word after them. -/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

namespace Chain01235PilotX8

/-- Part 0: the moves take the word 0 to the word 1. -/
theorem x8_c0 : chainCheckP x8_m0 x8_w0 (BWord.tagX x8_w1) x8_cs0 = true := by
  decide +kernel

/-- The word 1 passes the check of the word 0. -/
theorem x8_o0 : okW (BWord.triPerm x8_w0) (BWord.labelList x8_w0) x8_w1 = true := by
  decide +kernel

/-- The bands of the word 0. -/
theorem x8_b0 : (BWord.bandsFrom [] x8_w0).isSome = true := by
  decide +kernel

end Chain01235PilotX8

end Lightlike.TemperleyLieb
