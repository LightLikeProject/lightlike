import Lightlike.TuraevViro.CraneYetterGlueTree
import Lightlike.TuraevViro.BentVertexSlide

/-!
# The glued word of a tree of 15j networks as a band word

The glued word `GlueTree.glueWord` is an operator, built from the strand-level factors of each node (`net15jShape`)
with the slot words put in at their strand positions. Here the same word is written as a band word (`BWord ℕ`, the
label of a band is its colour, `ν = id`), by the same recursion:

* `NodeKind.bword κ J S`: the network of a node as a band word, with the band word `S m` (on the two bands of the
  start legs of the slot `m̂`, from band `0`) moved to the band of the slot (`slotBand m`); the reflected kinds are the
  plain word read from the top, every cup a cap and every cap a cup;
* `NodeKind.openB κ J S m`: the network opened at the slot `m̂`, as `midBandOpRect` builds it (`openB`): the bands left
  of the slot taken around by nested cups (`cupsB`), crossed under the legs of the slot (`crossOut`), the bands right of
  it closed by nested cups, the network with its slot removed, the caps (`capsB`) and the crossings back (`crossIn`);
* `GlueTree.glueB`, `GlueTree.glueWordB`: the slot words (the dumbbell, or the projectors, the leg crossings and the
  opened child) and the glued word.

The node, opened and glued words are the band words of `CraneYetterGlueNode.lean` and `CraneYetterGlueTree.lean`:
checked in value against the strand-level transcription of `glueWord` on all 16 trees and 4 roots of the edge star
`{0, 1}` of the boundary of the 5-simplex, at a generic `q`.

For: band-word rewrites of the glued word (the vertex walk and the six-leg join of the Crane–Yetter vertex-ordering
argument act on band words).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The band of the slot `m̂` in the band word of a node (the number of bands to its left), the same for all kinds. -/
def slotBand : Fin 5 → ℕ := ![4, 6, 1, 1, 5]

/-- A part of the band word of a node: a fixed band word, or a slot. -/
abbrev NodePart := BWord ℕ ⊕ Fin 5

/-- The part is the slot `m̂`. -/
def NodePart.isSlot (m : Fin 5) : NodePart → Bool
  | .inl _ => false
  | .inr m' => decide (m' = m)

/-- The band word of a list of parts, with the band word `S m` moved to the band of the slot `m̂`. -/
def flatParts (S : Fin 5 → BWord ℕ) : List NodePart → BWord ℕ
  | [] => []
  | .inl w :: L => w ++ flatParts S L
  | .inr m :: L => (S m).shiftIdx (slotBand m) ++ flatParts S L

/-- `l` nested cups from band `i` (Lean list order, head acting last): the first label outermost, so that the bands
`l ++ l.reverse` appear at `i`. -/
def cupsB (i : ℕ) : List ℕ → BWord ℕ
  | [] => []
  | b :: l => cupsB (i + 1) l ++ [.cup i b]

/-- `k` nested caps of the bands `i, …, i + 2k - 1` (innermost first). -/
def capsB (i : ℕ) : ℕ → BWord ℕ
  | 0 => []
  | k + 1 => .cap i :: capsB (i + 1) k

/-- The two bands at `0, 1` crossed over the next `k` bands, one band at a time. -/
def crossOut (d : Bool) : ℕ → BWord ℕ
  | 0 => []
  | j + 1 => [.X j d, .X (j + 1) d] ++ crossOut d j

/-- The `k` bands at `0, …, k - 1` crossed over the next two bands, the last band first. -/
def crossIn (d : Bool) : ℕ → BWord ℕ
  | 0 => []
  | j + 1 => crossIn d j ++ [.X (j + 1) d, .X j d]

/-- **The band word opened at a slot** (`midBandOpRect` on bands): `T` closes the bands `l₁ ++ [u₁, u₂] ++ l₂` at the
top of the slot, `B` makes the bands `l₁ ++ [d₁, d₂] ++ l₂` at its bottom, `p = |l₁|`. From the bands `[u₁, u₂]` to
`[d₁, d₂]`: the bands `l₁` come round by cups and cross under the legs (`a⁻¹`), the bands `l₂` by cups, then `T`, `B`,
the caps of `l₂`, the bands `l₁` cross back (`a`) and close. -/
def openB (T B : BWord ℕ) (p : ℕ) : BWord ℕ :=
  let bs := (BWord.bands B).getD []
  let l₁ := bs.take p
  let l₂ := bs.drop (p + 2)
  capsB 2 l₁.length ++ crossIn true l₁.length ++ capsB (l₁.length + 2) l₂.length ++ B ++ T ++
    cupsB (l₁.length + 2) l₂ ++ crossOut false l₁.length ++ cupsB 2 l₁

namespace NodeKind

variable (κ : NodeKind) (J : Finset (Fin 5) → ℕ)

/-- **The parts of the band word of a node**: the 15j word `net15jShape` with its five slots, crossings `a` (`!inv`)
or `a⁻¹`; reflected, the same parts from the top, cups and caps exchanged. -/
def parts : List NodePart :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let d := !κ.inv
  if κ.refl then
    [.inl [.cap 0, .cap 1, .cap 3, .cap 2], .inr 3, .inr 0, .inr 1,
      .inl [.cup 0 (j 0 2 4), .X 2 d, .X 3 d, .cap 4], .inr 2, .inr 4,
      .inl [.cup 2 (j 0 3 4), .cup 1 (j 0 1 3), .cup 2 (j 0 2 3), .cup 0 (j 0 1 2)]]
  else
    [.inl [.cap 0, .cap 2, .cap 1, .cap 2], .inr 4, .inr 2,
      .inl [.cup 4 (j 0 1 3), .X 3 d, .X 2 d, .cap 0], .inr 1, .inr 0, .inr 3,
      .inl [.cup 2 (j 0 1 4), .cup 3 (j 2 3 4), .cup 1 (j 1 2 4), .cup 0 (j 0 2 4)]]

/-- **The network of a node as a band word**, with the band word `S m` in the slot `m̂`. -/
def bword (S : Fin 5 → BWord ℕ) : BWord ℕ := flatParts S (κ.parts J)

/-- The parts after the slot `m̂` (they act after it: the top of the network). -/
def partsTop (m : Fin 5) : List NodePart := (κ.parts J).takeWhile fun x => !x.isSlot m

/-- The parts before the slot `m̂` (the bottom of the network). -/
def partsBot (m : Fin 5) : List NodePart := ((κ.parts J).dropWhile fun x => !x.isSlot m).tail

/-- **The network of a node opened at the slot `m̂`** as a band word, from the end legs of the slot to its start
legs. -/
def openB (S : Fin 5 → BWord ℕ) (m : Fin 5) : BWord ℕ :=
  Lightlike.TV.openB (flatParts S (κ.partsTop J m)) (flatParts S (κ.partsBot J m)) (slotBand m)

end NodeKind

namespace GlueTree

variable {N : ℕ} (G : GlueTree N)

/-- The dumbbell of the slot `m̂` of the node `n` as a band word: the dual vertex of the start legs into the band of
the tetrahedron colour, then the vertex into the end legs. -/
def dumbB (n : Fin N) (m : Fin 5) : BWord ℕ := [.V 0 (G.tgt n m).1 (G.tgt n m).2, .W 0 (G.I n m)]

/-- **The slot words of the glued tree as band words**, by the recursion of `glueD`. -/
def glueB : ℕ → Fin N → Fin 5 → BWord ℕ
  | 0, n, m => G.dumbB n m
  | d + 1, n, m =>
    match G.kid n m with
    | none => G.dumbB n m
    | some (c, m', xl, xu) =>
      [.jw 0, .jw 1] ++ (if xu then [.X 0 false] else []) ++ (G.kind c).openB (G.J c) (glueB d c) m' ++
        (if xl then [.X 0 true] else []) ++ [.jw 0, .jw 1]

/-- **The glued word of the tree as a band word**, closed at the network `root`. -/
def glueWordB (d : ℕ) (root : Fin N) : BWord ℕ := (G.kind root).bword (G.J root) (G.glueB d root)

/-- **The glued slots match leg by leg**: the end legs of the child are the start legs of the slot, crossed when `xl`
says so, and the end legs of the slot are the start legs of the child, crossed when `xu` says so. (`Fits` asks for the
widths only.) -/
def FitsLegs : Prop :=
  ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) →
    G.tgt c m' = (if xl then (G.src n m).swap else G.src n m) ∧
      G.tgt n m = (if xu then (G.src c m').swap else G.src c m')

end GlueTree

end Lightlike.TV
