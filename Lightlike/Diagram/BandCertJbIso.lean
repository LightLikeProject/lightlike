import Mathlib
import Lightlike.Diagram.BandCertJb1
import Lightlike.Diagram.BandCertJb2
import Lightlike.TemperleyLieb.BandMap

/-!
# The two reduced drawings have isomorphic labelled maps

The ends `jbWordEnd` and `jbWordEnd'` of the two certified chains (`BandCertJb1.lean`, `BandCertJb2.lean`) have isomorphic labelled
dart maps (`BWord.map`, every dart labelled by its generator, port and band): the dart bijection `jbIsoPi` carries
rotation, involution and labels (`isoCheck_sound`). With `eval_jbWord` and `eval_jbWord'` this reduces the two
drawings `jbWord`, `jbWord'` to one labelled map.
-/

namespace Lightlike.TemperleyLieb

/-- The dart bijection between the maps of the two ends. -/
def jbIsoPi : List ℕ := [34, 35, 36, 18, 19, 20, 31, 32, 33, 44, 45, 46, 15, 16, 17, 12, 13, 14, 3, 4, 5, 41, 42, 43, 61, 62, 63, 55, 56, 57, 67, 68, 69, 64, 65, 66, 6, 7, 8, 0, 1, 2, 58, 59, 60, 47, 48, 49, 50, 51, 52, 53, 54, 9, 10, 11, 37, 38, 39, 40, 24, 25, 26, 27, 21, 22, 23, 28, 29, 30]

theorem jbWordEnd_iso : isoCheck (BWord.map id jbWordEnd) (BWord.map id jbWordEnd') jbIsoPi = true := by
  decide +kernel

end Lightlike.TemperleyLieb
