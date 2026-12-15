import Lightlike.TuraevViro.CraneYetterGlueBand
import Lightlike.Diagram.LongCompleteness

/-!
# The glued word of an edge star is label-consistent

`BWord.bandsFrom` and `BWord.eval` do not read labels where two band ends are identified: a cap closes any two bands.
The long completeness walk reasons about labels, so it needs the word to be consistent as a diagram: every cap closes
two bands of one label (`BWord.bandsStrictFrom`). This holds for the glued band word of every edge-star tree.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- **The glued word of an edge star is label-consistent**: with the faces and tetrahedra of the complex as labels,
every cap of `glueBand` closes two bands of one face, and the word is closed. -/
theorem StarTree.bandsStrict_glueBand_toGlue (d : ℕ) (root : Fin #S) :
    BWord.bandsStrictFrom []
      ((T.toGlue hS col o).glueBand (StarTree.faceLabs hS) (StarTree.tetLabs hS) d root) = some [] := by
  sorry

end Lightlike.TV
