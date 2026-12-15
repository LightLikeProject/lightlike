import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.TuraevViro.MidBandRoot

/-!
# Long completeness: joining two vertices along a band of a closed band word

Two trivalent vertices joined by a band `e`, summed over the colour of `e` with the inverse bubble coefficient, are
replaced by a 2-cable along the path of `e`. The proof walks one vertex along the band to the other, by local
rewrites of band words that keep the value (`BWord.WalkStep`), and closes with mid-band completeness at the stop
(`BWord.closedVal_stop_completeness`).

The walk passes a generator on other bands (an interchange), a turn of the band (a cup or a cap: the vertex changes
type), and puts an end vertex into stem form (a box move). It passes a crossing of the band only where the crossing is
marked as passable (`allowed`): the long completeness here is stated for walks that pass crossings only at the leg
crossings of one glued slot, the use made of it for the edge stars of the 2-4 moves.

STATEMENT DRAFT: the declarations below carry `sorry` and were not compiled. They are proposals for review.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- The labels a generator mentions. -/
def BGenB.labels : BGenB L → List L
  | .cup _ ℓ => [ℓ]
  | .cap _ => []
  | .jw _ => []
  | .V _ x y => [x, y]
  | .W _ e => [e]
  | .X _ _ => []

/-- **The label `e₀` lives only on the band between a dual vertex and the vertex above it** in the word
`T ++ [V p x y, W p e₀] ++ B`: no generator of `T` or `B` names it and no band below `W` carries it. -/
def BWord.FreshRun (e₀ : L) (T B : BWord L) : Prop :=
  (∀ g ∈ T, e₀ ∉ g.labels) ∧ (∀ g ∈ B, e₀ ∉ g.labels) ∧ ∀ bs, BWord.bands B = some bs → e₀ ∉ bs

/-- **Mid-band completeness at the stop of a walk, for band words at a root of unity**: the dual vertex joining the
bands `p`, `p + 1` (labels `x`, `y`) into `e₀`, followed by the vertex splitting `e₀` back into `x`, `y`, summed over
the channels with the inverse bubble coefficient, is the projector pair on the two bands. -/
theorem BWord.closedVal_stop_completeness {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {e₀ x y : L} {p : ℕ} (T B : BWord L) (hfresh : BWord.FreshRun e₀ T B) (hx : 1 ≤ ν x) (hy : 1 ≤ ν y)
    (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L} (hB : BWord.bands B = some bs)
    (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some []) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i))
            (T ++ [.V p x y, .W p e₀] ++ B)) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B)) := by
  sorry

/-- The kinds of steps of the walk of a vertex along its stem. -/
inductive WalkKind
  /-- past a generator on other bands -/
  | interchange
  /-- past a turn of the stem; the vertex changes type -/
  | turn
  /-- an end vertex put into stem form by a box move -/
  | endBox
  /-- past a crossing of the stem; only at a crossing marked passable -/
  | cross

/-- **One step of the walk**: the word `w` with the walking vertex at list position `k` and the passable crossings at
the positions `allowed` becomes `w'`, `k'`, `allowed'`, by a step of kind `κ`; the value is kept for every colouring
under which both words are admissible. A `cross` step needs the crossing it passes to be in `allowed`; the two
crossings it leaves are in `allowed'` (their provenance is the crossing passed). -/
def BWord.WalkStep (a : ℂˣ) (κ : WalkKind) (w : BWord L) (k : ℕ) (allowed : Finset ℕ) (w' : BWord L) (k' : ℕ)
    (allowed' : Finset ℕ) : Prop :=
  (κ = .cross → ∃ j ∈ allowed, j = k - 1 ∨ j = k + 1) ∧
    ∀ ν : L → ℕ, BWord.bands w = some [] →
      closedVal (BWord.eval a ν w) = closedVal (BWord.eval a ν w')

/-- **Long completeness, the core**: if the walk takes the word `w` to `T ++ [V p x y, W p e₀] ++ B` (each colour of
the run kept), then the channel sum of `w` is the joined word. -/
theorem BWord.closedVal_longCompleteness_core {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} (w T B : BWord L) (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some [])
    (hwalk : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
      closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
        closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i))
          (T ++ [.V p x y, .W p e₀] ++ B))) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B)) := by
  rw [← BWord.closedVal_stop_completeness hθ₀ hr ν T B hfresh hx hy hx' hy' hB hpx hpy hclosed]
  exact Finset.sum_congr rfl fun i hi => by rw [hwalk i hi]

end Lightlike.TemperleyLieb
