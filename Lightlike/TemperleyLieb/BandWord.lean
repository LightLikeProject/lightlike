import Mathlib
import Lightlike.TemperleyLieb.StrandExpansion

/-!
# Band words: network words with labelled bands

A band word places generators on bands, not on strands: a cup of a band labelled `ℓ`, a cap of two bands, a
projector on a band, a vertex splitting a band into two labelled bands, a dual vertex joining two bands into one,
and a crossing of two bands (`BGenB`). Positions count bands, so the word, its band labels and its map do not
depend on the colours. The colours `ν : L → ℕ` enter only in the evaluation (`BWord.eval`): a band labelled `ℓ` is
`ν ℓ` parallel strands, and each generator is the library's operator translated by the strands to its left.

Beyond QU2: a colour-independent syntax for any spin or Temperley–Lieb network word.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*}

/-- A generator of a band word, at band position `i`. -/
inductive BGenB (L : Type*)
  /-- a cup of two bands labelled `ℓ` -/
  | cup (i : ℕ) (ℓ : L)
  /-- a cap of the bands `i`, `i + 1` -/
  | cap (i : ℕ)
  /-- the projector on the band `i` -/
  | jw (i : ℕ)
  /-- the vertex splitting the band `i` into bands labelled `x`, `y` -/
  | V (i : ℕ) (x y : L)
  /-- the dual vertex joining the bands `i`, `i + 1` into a band labelled `e` -/
  | W (i : ℕ) (e : L)
  /-- the crossing of the bands `i`, `i + 1` (`true`: the direct crossing, `false`: the inverse) -/
  | X (i : ℕ) (direct : Bool)

/-- The bands after a generator, from the bands before (`none` when it does not fit). -/
def BGenB.bands [Inhabited L] : BGenB L → List L → Option (List L)
  | .cup i ℓ, bs => if i ≤ bs.length then some (bs.take i ++ [ℓ, ℓ] ++ bs.drop i) else none
  | .cap i, bs => if i + 1 < bs.length then some (bs.take i ++ bs.drop (i + 2)) else none
  | .jw i, bs => if i < bs.length then some bs else none
  | .V i x y, bs => if i < bs.length then some (bs.take i ++ [x, y] ++ bs.drop (i + 1)) else none
  | .W i e, bs => if i + 1 < bs.length then some (bs.take i ++ [e] ++ bs.drop (i + 2)) else none
  | .X i _, bs => if i + 1 < bs.length then
      some (bs.take i ++ [bs.getD (i + 1) (bs.getD i default), bs.getD i default] ++ bs.drop (i + 2)) else none

/-- A band word, the head acting last. -/
abbrev BWord (L : Type*) := List (BGenB L)

/-- The bands after a word applied to no bands. -/
def BWord.bands [Inhabited L] : BWord L → Option (List L)
  | [] => some []
  | g :: w => (BWord.bands w).bind g.bands

/-- The number of strands in the first `i` bands. -/
def strandsBelow (ν : L → ℕ) (bs : List L) (i : ℕ) : ℕ := ((bs.take i).map ν).sum

/-- The operator of a generator on the bands `bs`, at `q = a²`. -/
noncomputable def BGenB.op [Inhabited L] (a : kˣ) (ν : L → ℕ) (bs : List L) :
    BGenB L → Module.End k (ModelSpace k)
  | .cup i ℓ => nestCup (a ^ 2) (strandsBelow ν bs i) (ν ℓ)
  | .cap i => nestCap (a ^ 2) (strandsBelow ν bs i) (ν (bs.getD i default))
  | .jw i => jwAt (a ^ 2) (strandsBelow ν bs i) (ν (bs.getD i default))
  | .V i x y => sh (strandsBelow ν bs i)
      (Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν (bs.getD i default)) / 2))
  | .W i e => sh (strandsBelow ν bs i)
      (Wop (a ^ 2) (ν (bs.getD i default)) (ν (bs.getD (i + 1) default))
        ((ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2))
  | .X i d => bundleX (if d then (a : k) else ((a : k)⁻¹)) (eA a) (strandsBelow ν bs i)
      (ν (bs.getD i default)) (ν (bs.getD (i + 1) default))

/-- The operator of a band word applied to no bands: each generator on the bands below it. -/
noncomputable def BWord.eval [Inhabited L] (a : kˣ) (ν : L → ℕ) : BWord L → Module.End k (ModelSpace k)
  | [] => 1
  | g :: w => ((BWord.bands w).map fun bs => g.op a ν bs).getD 0 * BWord.eval a ν w

/-- Non-vacuity: a cup of a band closed by its cap leaves no band. -/
example : BWord.bands ([.cap 0, .cup 0 (0 : ℕ)] : BWord ℕ) = some [] := by decide

end Lightlike.TemperleyLieb
