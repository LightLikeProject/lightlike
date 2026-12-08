import Mathlib
import Lightlike.TemperleyLieb.BandWord
import Lightlike.TemperleyLieb.DartMap

/-!
# The map of a band word

Every generator of a band word is a node with darts, numbered `4 j + p` for the `p`-th port of the `j`-th generator
in the order of application (`portCount`); ports are listed counterclockwise from the lower left. A run over the word
(`BWord.raw`) keeps, for each open band, the dart at its lower end, and pairs darts when a generator takes bands in.
Cups and caps of bands are bends: following the pairing through bends (`follow`) joins the ports of the boxes, and
cycles made of bends only are the free loops (`BWord.map`, `BWord.freeLoops`). The result is a `DartMap` on the
ports of the boxes, independent of the colours, which `isoCheck` compares in the kernel.
-/

namespace Lightlike.TemperleyLieb

variable {L : Type*} [Inhabited L]

/-- The number of ports of a generator. -/
def BGenB.portCount : BGenB L → ℕ
  | .cup _ _ => 2 | .cap _ => 2 | .jw _ => 2 | .V _ _ _ => 3 | .W _ _ => 3 | .X _ _ => 4

/-- Whether a generator is a bend (a cup or a cap of bands). -/
def BGenB.isBend : BGenB L → Bool
  | .cup _ _ => true | .cap _ => true | _ => false

/-- The ports a generator takes in (counterclockwise order) and the ports it gives out, left to right, with the
number of bands it takes in at its position. -/
def BGenB.ins : BGenB L → List ℕ
  | .cup _ _ => [] | .cap _ => [0, 1] | .jw _ => [0] | .V _ _ _ => [0] | .W _ _ => [0, 1] | .X _ _ => [0, 1]

/-- The ports a generator gives out, left to right. -/
def BGenB.outs : BGenB L → List ℕ
  | .cup _ _ => [0, 1] | .cap _ => [] | .jw _ => [1] | .V _ _ _ => [2, 1] | .W _ _ => [2] | .X _ _ => [3, 2]

/-- The band position of a generator. -/
def BGenB.pos : BGenB L → ℕ
  | .cup i _ => i | .cap i => i | .jw i => i | .V i _ _ => i | .W i _ => i | .X i _ => i

/-- The raw run: the darts at the lower ends of the open bands, and the pairs of darts joined so far. -/
def BWord.raw : BWord L → List ℕ × List (ℕ × ℕ)
  | [] => ([], [])
  | g :: w =>
    let (open_, pairs) := BWord.raw w
    let j := w.length
    let i := g.pos
    let taken := (open_.drop i).take g.ins.length
    let newPairs := (taken.zip g.ins).map fun x => (x.1, 4 * j + x.2)
    (open_.take i ++ g.outs.map (fun p => 4 * j + p) ++ open_.drop (i + g.ins.length), newPairs ++ pairs)

/-- The partner of a dart in a list of pairs (the dart itself if unpaired). -/
def partnerIn (pairs : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  match pairs.find? (fun x => x.1 == d || x.2 == d) with
  | some x => if x.1 == d then x.2 else x.1
  | none => d

/-- The generator of a dart. -/
def dartGen (w : BWord L) (d : ℕ) : Option (BGenB L) := (w.reverse)[d / 4]?

/-- Whether a dart belongs to a bend. -/
def isBendDart (w : BWord L) (d : ℕ) : Bool := ((dartGen w d).map BGenB.isBend).getD false

/-- Through a bend: the other dart of a bend node. -/
def throughBend (d : ℕ) : ℕ := if d % 4 == 0 then d + 1 else d - 1

/-- Follow the pairing from a dart through bends to the next box dart, with fuel. -/
def follow (w : BWord L) (pairs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d =>
    let e := partnerIn pairs d
    if isBendDart w e then follow w pairs fuel (throughBend e) else e

/-- The box darts of a band word, in increasing order. -/
def BWord.boxDarts (w : BWord L) : List ℕ :=
  (List.range (4 * w.length)).filter fun d =>
    match dartGen w d with
    | some g => !g.isBend && d % 4 < g.portCount
    | none => false

/-- The label of a dart: its generator's kind, crossing sense, port, and the code of its band label. -/
def dartLabel (code : L → ℕ) (w : BWord L) (d : ℕ) : ℕ :=
  match dartGen w d with
  | some (.jw _) => 8 * (d % 4) + 1
  | some (.V _ x y) => 8 * (d % 4) + 2 + 64 * (code x + 1) + 4096 * (code y + 1)
  | some (.W _ e) => 8 * (d % 4) + 3 + 64 * (code e + 1)
  | some (.X _ b) => 8 * (d % 4) + (if b then 4 else 5)
  | _ => 0

/-- **The map of a band word** on its box darts: rotation within each box, the pairing through bends, labels. -/
def BWord.map (code : L → ℕ) (w : BWord L) : DartMap :=
  let ds := w.boxDarts
  let pairs := (BWord.raw w).2
  let idx := fun d => ds.idxOf d
  let fuel := 4 * w.length + 1
  ⟨ds.map (fun d => idx (match dartGen w d with
      | some g => 4 * (d / 4) + (d % 4 + 1) % g.portCount
      | none => d)),
   ds.map (fun d => idx (follow w pairs fuel d)),
   ds.map (dartLabel code w)⟩

/-- Non-vacuity: a projector on a closed band, drawn without and with a zigzag bend, has the same map. -/
example : BWord.map id ([.cap 0, .jw 0, .cup 0 0] : BWord ℕ) =
    BWord.map id ([.cap 0, .jw 0, .cap 1, .cup 2 0, .cup 0 0] : BWord ℕ) := by decide

/-- Control: two projectors on one loop are not two projectors on two loops. -/
example : isoCheck (BWord.map id ([.cap 0, .jw 0, .jw 0, .cup 0 0] : BWord ℕ))
    (BWord.map id ([.cap 0, .jw 0, .cup 0 0, .cap 0, .jw 0, .cup 0 0] : BWord ℕ)) [0, 1, 2, 3] = false := by
  decide

/-- Walk a cycle of bends from the dart `d`: `some m` with `m` the least left bend dart met when the walk returns to
`d` through bends only, `none` when it meets a box dart or runs out of fuel. -/
def bendCycleMin (w : BWord L) (pairs : List (ℕ × ℕ)) (d : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, cur, m =>
    let e := partnerIn pairs cur
    if isBendDart w e then
      let f := throughBend e
      let m' := min m (min e f)
      if f == d then some m' else bendCycleMin w pairs d fuel f m'
    else none

/-- **The free loops of a band word**: cycles made of bends only, counted once each (at their least dart). -/
def BWord.freeLoops (w : BWord L) : ℕ :=
  let pairs := (BWord.raw w).2
  ((List.range (4 * w.length)).filter fun d =>
    isBendDart w d && d % 4 == 0 && bendCycleMin w pairs d (4 * w.length + 1) d d == some d).length

/-- Non-vacuity: a closed band with nothing on it is one free loop; with a projector it is none. -/
example : BWord.freeLoops ([.cap 0, .cup 0 0] : BWord ℕ) = 1 ∧
    BWord.freeLoops ([.cap 0, .jw 0, .cup 0 0] : BWord ℕ) = 0 := by decide

end Lightlike.TemperleyLieb
