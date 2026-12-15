import Lightlike.TuraevViro.Star24AfterUnfold
import Lightlike.TuraevViro.Star24AfterWords

/-!
# The colouring of the star of `45`, the channels of a join and the admissibility of a word

The definitions shared by the joins of the 2-4 move at `0123` (`Star24AfterJoins`) and the admissibility lemmas of the glued
word (`Star24AfterQAdm`): the colouring `sc45` of the star of `45` with the tree tetrahedra at `0`, the channels `joinChans`
of two legs, and `ChanOK`, a word admissible and within the level at a colouring.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The colouring of the star of `45` with the tree tetrahedra at `0`: the boundary `c`, the inner triangles
`045, 145, 245, 345` at `a, b, d, e` and the cotree tetrahedra `0145, 0245, 0345` at `t₁, t₂, t₃`. -/
def sc45 (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ) : Finset (Fin 6) → ℕ :=
  star24Col c a b d e t₁ t₂ t₃ 0 0 0

/-- The channels of two legs of colours `x, y` at level `r`: the numbers `i` of arcs with `x + y - i ≤ r - 2`; the channel
colour is `x + y - 2 i`. -/
def joinChans (r x y : ℕ) : Finset ℕ := (range (min x y + 1)).filter (fun i => x + y - i ≤ r - 2)

/-- **A word is admissible and within the level at the colouring `ν`** (the hypothesis of the walk
`BWord.closedVal_longCompleteness_walk` on its input word). -/
def ChanOK (r : ℕ) (ν : Lab → ℕ) (w : BWord Lab) : Prop :=
  BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w

end Lightlike.TV
