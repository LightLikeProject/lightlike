import Mathlib
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandRelabel
import Lightlike.Diagram.BandFarComm
import Lightlike.TuraevViro.CraneYetterStarProd

/-!
# The glued word of an edge star as a band word

`GlueTree.glueWord` (`CraneYetterGlueTree.lean`) is an operator: the slotted 15j word of the root with, in each slot,
a dumbbell or the projected and crossed opened network of a child. This file writes it as a band word, block by block,
so that statements about the shape of the word (which band meets which, in which order) can be read off its syntax.

This first part is the slotted 15j word of one node, `net15jDQ`: its seventeen factors (`net15jShape`) are rainbows of
caps or cups, crossings and slots, and each is one band generator. The bands are labelled by the triangles through a
map `f`, so the same word serves every node; the slot `m̂` holds an open band word `S m` from its lower legs to its
upper legs, moved to its band position (`BWord.shiftPos`). `eval_net15jBandQ` says that the band word evaluates to
`net15jDQ` with, in each slot, the operator of `S m`. A reflected node, `net15jDR`, is the same shape turned upside
down (the factors in reverse order, caps and cups exchanged, the legs of each crossing swapped by the band order):
`eval_net15jBandR`. Neither is a view from behind (`BWord.behind`), which reflects left and right.

A glued slot holds the child's network opened at its own slot, the operator `midBandOpRect` of the two halves of the
child's word: `openBandW` writes it as a band word (rainbows of the bands beside the slot, the legs crossing the lower
bands, the two halves), and `openWordQ`, `openWordR` give it at each slot of a plain and of a reflected node
(`evalFrom_openWordQ`, `evalFrom_openWordR`).

Over a glue tree, `GlueTree.glueBandD` builds the slot words as `glueD` does, block by block: a dumbbell, or the
projector pairs, the leg crossings and the child's opened band word. With triangle and tetrahedron labels of the
colours of the nodes, and legs that meet at every glued slot (`GlueTree.LegsAligned`), it evaluates to `glueD`
(`GlueTree.glueBandD_spec`) and the closed word to `glueWord` (`GlueTree.eval_glueBand`). For the tree of an edge
star (`StarTree.toGlue`) the labels are the faces and the tetrahedra of the complex, coloured by the colouring itself
(`col_faceLab`), and the legs meet because both nodes name them by the vertex order of the tetrahedron they share
(`StarTree.toGlue_legsAligned`); so the glued word of an edge star is the value of a band word whose bands are faces
of the complex (`StarTree.eval_glueBand_toGlue`).

Checks: the crossing sense of a node gives its coefficient and the opposite sense a different one
(`crossSense_eq`, `crossCoef_false_ne_true`), and on a star of two 4-simplices with a zero colour a slot is glued to
the explicit child and the theorem applies (`twoStar_glueBand`).

This band word is the input of the long completeness argument (`Lightlike/Diagram/LongCompleteness.lean`), which is
proved only under the named hypothesis `hMM` of `BWord.closedVal_longCompleteness_core` (the two legs meet in one
order at the walk's stop). Nothing here proves `hMM`. On the computed walks the legs meet in reversed order at the
stop: on the edge-star words of two cores, the join of the tetrahedron 0235 along the triangle 235 (core 0145) and that
of 0345 along 345 (core 0123), walked from either end, brings the legs as `x`, `y` to a vertex that reads them as `y`,
`x` (a computation on a transcription of the words, not a Lean proof), so `hMM` as stated fails on those words.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

section net15jBand

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The lower legs of the slot `m̂` as bands, labelled by `f` (the faces of `slotLow`). -/
def slotLowBands (f : Finset (Fin 5) → L) : Fin 5 → List L
  | 0 => [f {1, 2, 4}, f {2, 3, 4}]
  | 1 => [f {2, 3, 4}, f {0, 2, 4}]
  | 2 => [f {0, 1, 4}, f {1, 3, 4}]
  | 3 => [f {1, 2, 4}, f {0, 1, 4}]
  | 4 => [f {0, 1, 3}, f {1, 2, 3}]

/-- The upper legs of the slot `m̂` as bands, labelled by `f` (the faces of `slotUp`). -/
def slotUpBands (f : Finset (Fin 5) → L) : Fin 5 → List L
  | 0 => [f {1, 2, 3}, f {1, 3, 4}]
  | 1 => [f {0, 3, 4}, f {0, 2, 3}]
  | 2 => [f {0, 1, 3}, f {0, 3, 4}]
  | 3 => [f {0, 2, 4}, f {0, 1, 2}]
  | 4 => [f {0, 1, 2}, f {0, 2, 3}]

/-- **The slotted 15j word as a band word**: the factors of `net15jShape` in order, triangles labelled by `f`,
crossings of sense `d`, the slot `m̂` filled by the open word `S m` at its band position. -/
def net15jBandQ (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L) : BWord L :=
  [.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
    ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++
      ((S 3).shiftPos 1 ++
        [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))))

set_option maxHeartbeats 1600000 in
/-- **The slotted 15j word as a band word**: `net15jBandQ` evaluates to `net15jDQ` at `q = a²` with the crossing
coefficient `a` (sense `true`) or `a⁻¹`, the widths of the triangles read through `f`, and in the slot `m̂` the operator
of `S m` on its lower legs, when every `S m` runs from the lower to the upper legs of its slot. -/
theorem eval_net15jBandQ (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.eval a ν (net15jBandQ f d S) =
      net15jDQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the bands after each piece, from the bottom
  have b7 : BWord.bandsFrom []
      [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] =
      some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have s3 : BWord.bandsFrom
      [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 3).shiftPos 1) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have s0 : BWord.bandsFrom
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 0).shiftPos 4) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have s1 : BWord.bandsFrom
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 1).shiftPos 6) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bP : BWord.bandsFrom
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}]
      [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] =
      some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have s2 : BWord.bandsFrom
      [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ((S 2).shiftPos 1) =
      some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  -- the bands after each suffix of the word
  have u6 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++
      [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, b7, Option.bind_some, s3]
  have u5 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
      [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, u6, Option.bind_some, s0]
  have u4 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
      [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u5, Option.bind_some, s1]
  have u3 : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
      ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
        [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) =
      some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u4, Option.bind_some, bP]
  have u2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
      ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
        [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) =
      some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u3, Option.bind_some, s2]
  have u1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++
        ((S 3).shiftPos 1 ++
          [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) =
      some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u2, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}]
      (hS 4)
  -- the slots, moved to their band positions
  have e3 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotLowBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}]
      [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have e0 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotLowBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}]
      [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have e1 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotLowBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}]
      [] (hS 1)
  have e2 : BWord.evalFrom a ν
      [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotLowBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}]
      [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have e4 : BWord.evalFrom a ν
      [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotLowBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}]
      [f {0, 2, 3}] (hS 4)
  rw [BWord.eval_eq_evalFrom, net15jBandQ, BWord.evalFrom_append _ _ _ u1, BWord.evalFrom_append _ _ _ u2,
    BWord.evalFrom_append _ _ _ u3, BWord.evalFrom_append _ _ _ u4, BWord.evalFrom_append _ _ _ u5,
    BWord.evalFrom_append _ _ _ u6, BWord.evalFrom_append _ _ _ b7, e4, e2, e1, e0, e3]
  simp only [net15jDQ, net15jShape, Blk15.evalQ, slotPos, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
  simp only [two_mul, add_assoc]
  ac_rfl

/-- **The reflected slotted 15j word as a band word**: the factors of `net15jShape` in reverse order, caps and cups
exchanged (`Blk15.evalR`), triangles labelled by `f`, crossings of sense `d`, the slot `m̂` filled by the open word
`S m` from its upper to its lower legs. -/
def net15jBandR (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L) : BWord L :=
  [.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++
    ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++
      ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))))

set_option maxHeartbeats 1600000 in
/-- **The reflected slotted 15j word as a band word**: `net15jBandR` evaluates to `net15jDR` at `q = a²` with the
crossing coefficient `a` (sense `true`) or `a⁻¹`, in the slot `m̂` the operator of `S m` on its upper legs, when every
`S m` runs from the upper to the lower legs of its slot. -/
theorem eval_net15jBandR (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.eval a ν (net15jBandR f d S) =
      net15jDR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  have u7 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}),
    .cup 0 (f {0, 1, 2})] =
      some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3},
        f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have u6 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
    .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) =
      some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u7, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}]
      [f {0, 2, 3}] (hS 4)
  have u5 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}),
    .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) =
      some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u6, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 1, 2}]
      [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have u4 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++
    ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4},
        f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, u5, Option.bind_some]
    simp [BWord.bandsFrom, BGenB.bands]
  have u3 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++
    ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}),
      .cup 0 (f {0, 1, 2})]))))) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, u4, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}]
      [] (hS 1)
  have u2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
    .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) =
      some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, u3, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}]
      [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have u1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++
    ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++
      ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))))) =
      some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, u2, Option.bind_some]
    exact BWord.bandsFrom_shiftPos [f {0, 2, 4}]
      [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have e3 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotUpBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}]
      [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have e0 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotUpBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}]
      [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have e1 : BWord.evalFrom a ν
      [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}]
      ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotUpBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}]
      [] (hS 1)
  have e2 : BWord.evalFrom a ν
      [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotUpBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}]
      [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have e4 : BWord.evalFrom a ν
      [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}]
      ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotUpBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}]
      [f {0, 2, 3}] (hS 4)
  rw [BWord.eval_eq_evalFrom, net15jBandR, BWord.evalFrom_append _ _ _ u1, BWord.evalFrom_append _ _ _ u2,
    BWord.evalFrom_append _ _ _ u3, BWord.evalFrom_append _ _ _ u4, BWord.evalFrom_append _ _ _ u5,
    BWord.evalFrom_append _ _ _ u6, BWord.evalFrom_append _ _ _ u7, e3, e0, e1, e2, e4]
  simp only [net15jDR, net15jShape, Blk15.evalR, slotPos, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply]
  simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
  simp only [two_mul, add_assoc]
  ac_rfl

end net15jBand

section openBand

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The rainbow of cups creating the bands `P` and their mirror image at band position `j`, the outermost first. -/
def cupsRainbowW (j : ℕ) : List L → BWord L
  | [] => []
  | p :: P => cupsRainbowW (j + 1) P ++ [.cup j p]

/-- The rainbow of caps closing the bands `P` and their mirror image at band position `j`, the innermost first. -/
def capsRainbowW (j : ℕ) : List L → BWord L
  | [] => []
  | _ :: P => .cap j :: capsRainbowW (j + 1) P

/-- The two bands at the bottom crossing the next `n` bands upwards, of sense `d`: the upper one first. -/
def legsUpW (n : ℕ) (d : Bool) : BWord L := BWord.crossUp 0 n d ++ BWord.crossUp 1 n d

/-- The two bands after the first `n` crossing them downwards, of sense `d`: the lower one first. -/
def legsDownW (n : ℕ) (d : Bool) : BWord L := BWord.crossDown 1 n d ++ BWord.crossDown 0 n d

omit [Inhabited L] in
lemma bandStrands_cons (ν : L → ℕ) (p : L) (P : List L) : bandStrands ν (p :: P) = ν p + bandStrands ν P := by
  simp [bandStrands]

omit [Inhabited L] in
lemma bandStrands_append (ν : L → ℕ) (P Q : List L) : bandStrands ν (P ++ Q) = bandStrands ν P + bandStrands ν Q := by
  simp [bandStrands]

/-- A word on the first bands runs the same with more bands on top. -/
lemma bandsFrom_append_post (post : List L) {bs bs' : List L} {u : BWord L} (h : BWord.bandsFrom bs u = some bs') :
    BWord.bandsFrom (bs ++ post) u = some (bs' ++ post) := by
  simpa using BWord.bandsFrom_shiftPos [] post h

lemma bandsFrom_cupsRainbowW (P : List L) : ∀ pre post : List L,
    BWord.bandsFrom (pre ++ post) (cupsRainbowW pre.length P) = some (pre ++ P ++ P.reverse ++ post) := by
  induction P with
  | nil => intro pre post; simp [cupsRainbowW, BWord.bandsFrom]
  | cons p P ih =>
    intro pre post
    have h1 : BWord.bandsFrom (pre ++ post) [.cup pre.length p] = some ((pre ++ [p]) ++ ([p] ++ post)) := by
      simp [BWord.bandsFrom, BGenB.bands]
    have h2 := ih (pre ++ [p]) ([p] ++ post)
    simp only [List.length_append, List.length_singleton] at h2
    rw [cupsRainbowW, BWord.bandsFrom_append, h1, Option.bind_some, h2]
    simp

lemma evalFrom_cupsRainbowW (a : kˣ) (ν : L → ℕ) (P : List L) : ∀ pre post : List L,
    BWord.evalFrom a ν (pre ++ post) (cupsRainbowW pre.length P) =
      nestCup (a ^ 2) (bandStrands ν pre) (bandStrands ν P) := by
  induction P with
  | nil => intro pre post; simp [cupsRainbowW, BWord.evalFrom, bandStrands, nestCup]
  | cons p P ih =>
    intro pre post
    have h1 : BWord.bandsFrom (pre ++ post) [.cup pre.length p] = some ((pre ++ [p]) ++ ([p] ++ post)) := by
      simp [BWord.bandsFrom, BGenB.bands]
    have e1 : BWord.evalFrom a ν (pre ++ post) [.cup pre.length p] =
        (nestCup (a ^ 2) (bandStrands ν pre) (ν p) : Module.End k (ModelSpace k)) := by
      simp [BWord.evalFrom, BWord.bandsFrom, BGenB.op, strandsBelow, bandStrands]
    have h2 := ih (pre ++ [p]) ([p] ++ post)
    simp only [List.length_append, List.length_singleton] at h2
    rw [cupsRainbowW, BWord.evalFrom_append _ _ _ h1, h2, e1, bandStrands_cons, nestCup_add, bandStrands_append]
    simp [bandStrands]

lemma bandsFrom_capsRainbowW (P : List L) : ∀ pre post : List L,
    BWord.bandsFrom (pre ++ P ++ P.reverse ++ post) (capsRainbowW pre.length P) = some (pre ++ post) := by
  induction P with
  | nil => intro pre post; simp [capsRainbowW, BWord.bandsFrom]
  | cons p P ih =>
    intro pre post
    have e : pre ++ p :: P ++ (p :: P).reverse ++ post = (pre ++ [p]) ++ P ++ P.reverse ++ ([p] ++ post) := by simp
    have h2 := ih (pre ++ [p]) ([p] ++ post)
    simp only [List.length_append, List.length_singleton] at h2
    rw [e, capsRainbowW, BWord.bandsFrom, h2, Option.bind_some]
    simp [BGenB.bands]

lemma evalFrom_capsRainbowW (a : kˣ) (ν : L → ℕ) (P : List L) : ∀ pre post : List L,
    BWord.evalFrom a ν (pre ++ P ++ P.reverse ++ post) (capsRainbowW pre.length P) =
      nestCap (a ^ 2) (bandStrands ν pre) (bandStrands ν P) := by
  induction P with
  | nil => intro pre post; simp [capsRainbowW, BWord.evalFrom, bandStrands, nestCap]
  | cons p P ih =>
    intro pre post
    have e : pre ++ p :: P ++ (p :: P).reverse ++ post = (pre ++ [p]) ++ P ++ P.reverse ++ ([p] ++ post) := by simp
    have hb := bandsFrom_capsRainbowW P (pre ++ [p]) ([p] ++ post)
    have h2 := ih (pre ++ [p]) ([p] ++ post)
    simp only [List.length_append, List.length_singleton] at h2 hb
    rw [e, capsRainbowW, BWord.evalFrom, hb, h2, bandStrands_cons, nestCap_add, bandStrands_append]
    simp [BGenB.op, strandsBelow, bandStrands]

lemma bandsFrom_legsUpW (u₁ u₂ : L) (d : Bool) (P post : List L) :
    BWord.bandsFrom (u₁ :: u₂ :: (P ++ post)) (legsUpW P.length d) = some (P ++ u₁ :: u₂ :: post) := by
  have h1 : BWord.bandsFrom (u₁ :: u₂ :: (P ++ post)) (BWord.crossUp 1 P.length d) = some (u₁ :: (P ++ u₂ :: post)) :=
    BWord.bandsFrom_crossUp [u₁] u₂ d P post
  have h0 : BWord.bandsFrom (u₁ :: (P ++ u₂ :: post)) (BWord.crossUp 0 P.length d) = some (P ++ u₁ :: u₂ :: post) :=
    BWord.bandsFrom_crossUp [] u₁ d P (u₂ :: post)
  rw [legsUpW, BWord.bandsFrom_append, h1, Option.bind_some, h0]

lemma evalFrom_legsUpW (a : kˣ) (ν : L → ℕ) (u₁ u₂ : L) (d : Bool) (P post : List L) :
    BWord.evalFrom a ν (u₁ :: u₂ :: (P ++ post)) (legsUpW P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) 0 (ν u₁ + ν u₂) (bandStrands ν P) := by
  have h1 : BWord.bandsFrom (u₁ :: u₂ :: (P ++ post)) (BWord.crossUp 1 P.length d) = some (u₁ :: (P ++ u₂ :: post)) :=
    BWord.bandsFrom_crossUp [u₁] u₂ d P post
  have e1 : BWord.evalFrom a ν (u₁ :: u₂ :: (P ++ post)) (BWord.crossUp 1 P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) (bandStrands ν [u₁]) (ν u₂) (bandStrands ν P) :=
    BWord.evalFrom_crossUp a ν [u₁] u₂ d P post
  have e0 : BWord.evalFrom a ν (u₁ :: (P ++ u₂ :: post)) (BWord.crossUp 0 P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) (bandStrands ν []) (ν u₁) (bandStrands ν P) :=
    BWord.evalFrom_crossUp a ν [] u₁ d P (u₂ :: post)
  have hTL : IsTL (-((TemperleyLieb.crossCoef a d) ^ 2 + (TemperleyLieb.crossCoef a d)⁻¹ ^ 2)) (eA (k := k) a) := by
    cases d
    · exact isTL_eA_inv a
    · exact isTL_eA a
  rw [legsUpW, BWord.evalFrom_append _ _ _ h1, e0, e1, bundleX_split_gen hTL 0 (ν u₁) (ν u₂)]
  simp [bandStrands]

lemma bandsFrom_legsDownW (l₁ l₂ : L) (d : Bool) (P post : List L) :
    BWord.bandsFrom (P ++ l₁ :: l₂ :: post) (legsDownW P.length d) = some (l₁ :: l₂ :: (P ++ post)) := by
  have h0 : BWord.bandsFrom (P ++ l₁ :: l₂ :: post) (BWord.crossDown 0 P.length d) = some (l₁ :: (P ++ l₂ :: post)) :=
    BWord.bandsFrom_crossDown [] l₁ d P (l₂ :: post)
  have h1 : BWord.bandsFrom (l₁ :: (P ++ l₂ :: post)) (BWord.crossDown 1 P.length d) = some (l₁ :: l₂ :: (P ++ post)) :=
    BWord.bandsFrom_crossDown [l₁] l₂ d P post
  rw [legsDownW, BWord.bandsFrom_append, h0, Option.bind_some, h1]

lemma evalFrom_legsDownW (a : kˣ) (ν : L → ℕ) (l₁ l₂ : L) (d : Bool) (P post : List L) :
    BWord.evalFrom a ν (P ++ l₁ :: l₂ :: post) (legsDownW P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) 0 (bandStrands ν P) (ν l₁ + ν l₂) := by
  have h0 : BWord.bandsFrom (P ++ l₁ :: l₂ :: post) (BWord.crossDown 0 P.length d) = some (l₁ :: (P ++ l₂ :: post)) :=
    BWord.bandsFrom_crossDown [] l₁ d P (l₂ :: post)
  have e0 : BWord.evalFrom a ν (P ++ l₁ :: l₂ :: post) (BWord.crossDown 0 P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) (bandStrands ν []) (bandStrands ν P) (ν l₁) :=
    BWord.evalFrom_crossDown a ν [] l₁ d P (l₂ :: post)
  have e1 : BWord.evalFrom a ν (l₁ :: (P ++ l₂ :: post)) (BWord.crossDown 1 P.length d) =
      bundleX (TemperleyLieb.crossCoef a d) (eA a) (bandStrands ν [l₁]) (bandStrands ν P) (ν l₂) :=
    BWord.evalFrom_crossDown a ν [l₁] l₂ d P post
  rw [legsDownW, BWord.evalFrom_append _ _ _ h0, e0, e1, bundleX_add_right_gen _ _ 0 _ (ν l₁) (ν l₂)]
  simp [bandStrands]

/-- **The opened network as a band word**: from the upper legs `u₁, u₂` of a slot, a rainbow of the bands `P` below
the slot crossed under the legs, a rainbow of the bands `Q` above it, the closing word `Tw` of the network (from
`P, u₁, u₂, Q` to nothing) and its creating word `Bw` (from nothing to `P, l₁, l₂, Q`), then the rainbows closed and
`P` crossed back over the lower legs `l₁, l₂`. -/
def openBandW (P Q : List L) (Tw Bw : BWord L) : BWord L :=
  capsRainbowW 2 P ++ (legsDownW P.length true ++ (capsRainbowW (P.length + 2) Q ++ (Bw ++ (Tw ++
    (cupsRainbowW (P.length + 2) Q ++ (legsUpW P.length false ++ cupsRainbowW 2 P))))))

/-- **The opened network as a band word**: `openBandW` evaluates to the rectangular band operator `midBandOpRect` of
the strands of `P`, the legs and `Q`, with the closing and creating words in place of the two halves of the network. -/
theorem evalFrom_openBandW (a : kˣ) (ν : L → ℕ) (u₁ u₂ l₁ l₂ : L) (P Q : List L) (Tw Bw : BWord L)
    (hT : BWord.bandsFrom (P ++ u₁ :: u₂ :: Q) Tw = some []) (hB : BWord.bandsFrom [] Bw = some (P ++ l₁ :: l₂ :: Q)) :
    BWord.evalFrom a ν [u₁, u₂] (openBandW P Q Tw Bw) =
      midBandOpRect a (bandStrands ν P) (ν l₁ + ν l₂) (ν u₁ + ν u₂) (bandStrands ν Q)
        (BWord.evalFrom a ν (P ++ u₁ :: u₂ :: Q) Tw) (BWord.evalFrom a ν [] Bw) := by
  have b1 : BWord.bandsFrom [u₁, u₂] (cupsRainbowW 2 P) = some (u₁ :: u₂ :: (P ++ P.reverse)) := by
    simpa using bandsFrom_cupsRainbowW P [u₁, u₂] []
  have b2 : BWord.bandsFrom (u₁ :: u₂ :: (P ++ P.reverse)) (legsUpW P.length false) =
      some (P ++ u₁ :: u₂ :: P.reverse) := bandsFrom_legsUpW u₁ u₂ false P P.reverse
  have b3 : BWord.bandsFrom (P ++ u₁ :: u₂ :: P.reverse) (cupsRainbowW (P.length + 2) Q) =
      some (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    simpa using bandsFrom_cupsRainbowW Q (P ++ [u₁, u₂]) P.reverse
  have b4 : BWord.bandsFrom (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) Tw = some (Q.reverse ++ P.reverse) := by
    simpa using bandsFrom_append_post (Q.reverse ++ P.reverse) hT
  have b5 : BWord.bandsFrom (Q.reverse ++ P.reverse) Bw = some (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    simpa using bandsFrom_append_post (Q.reverse ++ P.reverse) hB
  have b6 : BWord.bandsFrom (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) (capsRainbowW (P.length + 2) Q) =
      some (P ++ l₁ :: l₂ :: P.reverse) := by
    simpa using bandsFrom_capsRainbowW Q (P ++ [l₁, l₂]) P.reverse
  have b7 : BWord.bandsFrom (P ++ l₁ :: l₂ :: P.reverse) (legsDownW P.length true) =
      some (l₁ :: l₂ :: (P ++ P.reverse)) := bandsFrom_legsDownW l₁ l₂ true P P.reverse
  have s2 : BWord.bandsFrom [u₁, u₂] (legsUpW P.length false ++ cupsRainbowW 2 P) =
      some (P ++ u₁ :: u₂ :: P.reverse) := by
    rw [BWord.bandsFrom_append, b1, Option.bind_some, b2]
  have s3 : BWord.bandsFrom [u₁, u₂] (cupsRainbowW (P.length + 2) Q ++ (legsUpW P.length false ++ cupsRainbowW 2 P)) =
      some (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    rw [BWord.bandsFrom_append, s2, Option.bind_some, b3]
  have s4 : BWord.bandsFrom [u₁, u₂] (Tw ++ (cupsRainbowW (P.length + 2) Q ++
      (legsUpW P.length false ++ cupsRainbowW 2 P))) = some (Q.reverse ++ P.reverse) := by
    rw [BWord.bandsFrom_append, s3, Option.bind_some, b4]
  have s5 : BWord.bandsFrom [u₁, u₂] (Bw ++ (Tw ++ (cupsRainbowW (P.length + 2) Q ++
      (legsUpW P.length false ++ cupsRainbowW 2 P)))) = some (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    rw [BWord.bandsFrom_append, s4, Option.bind_some, b5]
  have s6 : BWord.bandsFrom [u₁, u₂] (capsRainbowW (P.length + 2) Q ++ (Bw ++ (Tw ++
      (cupsRainbowW (P.length + 2) Q ++ (legsUpW P.length false ++ cupsRainbowW 2 P))))) =
      some (P ++ l₁ :: l₂ :: P.reverse) := by
    rw [BWord.bandsFrom_append, s5, Option.bind_some, b6]
  have s7 : BWord.bandsFrom [u₁, u₂] (legsDownW P.length true ++ (capsRainbowW (P.length + 2) Q ++ (Bw ++ (Tw ++
      (cupsRainbowW (P.length + 2) Q ++ (legsUpW P.length false ++ cupsRainbowW 2 P)))))) =
      some (l₁ :: l₂ :: (P ++ P.reverse)) := by
    rw [BWord.bandsFrom_append, s6, Option.bind_some, b7]
  have e1 : BWord.evalFrom a ν [u₁, u₂] (cupsRainbowW 2 P) =
      (nestCup (a ^ 2) (ν u₁ + ν u₂) (bandStrands ν P) : Module.End k (ModelSpace k)) := by
    simpa [bandStrands] using evalFrom_cupsRainbowW (k := k) a ν P [u₁, u₂] []
  have e2 := evalFrom_legsUpW (k := k) a ν u₁ u₂ false P P.reverse
  have e3 : BWord.evalFrom a ν (P ++ u₁ :: u₂ :: P.reverse) (cupsRainbowW (P.length + 2) Q) =
      (nestCup (a ^ 2) (bandStrands ν P + (ν u₁ + ν u₂)) (bandStrands ν Q) : Module.End k (ModelSpace k)) := by
    simpa [bandStrands] using evalFrom_cupsRainbowW (k := k) a ν Q (P ++ [u₁, u₂]) P.reverse
  have e4 : BWord.evalFrom a ν (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) Tw =
      BWord.evalFrom a ν (P ++ u₁ :: u₂ :: Q) Tw := by
    simpa using BWord.evalFrom_append_right (k := k) a ν (Q.reverse ++ P.reverse) hT
  have e5 : BWord.evalFrom a ν (Q.reverse ++ P.reverse) Bw = BWord.evalFrom a ν [] Bw := by
    simpa using BWord.evalFrom_append_right (k := k) a ν (Q.reverse ++ P.reverse) hB
  have e6 : BWord.evalFrom a ν (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) (capsRainbowW (P.length + 2) Q) =
      (nestCap (a ^ 2) (bandStrands ν P + (ν l₁ + ν l₂)) (bandStrands ν Q) : Module.End k (ModelSpace k)) := by
    simpa [bandStrands] using evalFrom_capsRainbowW (k := k) a ν Q (P ++ [l₁, l₂]) P.reverse
  have e7 := evalFrom_legsDownW (k := k) a ν l₁ l₂ true P P.reverse
  have e8 : BWord.evalFrom a ν (l₁ :: l₂ :: (P ++ P.reverse)) (capsRainbowW 2 P) =
      (nestCap (a ^ 2) (ν l₁ + ν l₂) (bandStrands ν P) : Module.End k (ModelSpace k)) := by
    simpa [bandStrands] using evalFrom_capsRainbowW (k := k) a ν P [l₁, l₂] []
  rw [openBandW, BWord.evalFrom_append _ _ _ s7, BWord.evalFrom_append _ _ _ s6, BWord.evalFrom_append _ _ _ s5,
    BWord.evalFrom_append _ _ _ s4, BWord.evalFrom_append _ _ _ s3, BWord.evalFrom_append _ _ _ s2,
    BWord.evalFrom_append _ _ _ b1, e1, e2, e3, e4, e5, e6, e7, e8, midBandOpRect]
  simp only [TemperleyLieb.crossCoef, Bool.false_eq_true, ↓reduceIte, mul_assoc]

/-- The opened network runs from the upper legs of its slot to the lower legs. -/
theorem bandsFrom_openBandW (u₁ u₂ l₁ l₂ : L) (P Q : List L) (Tw Bw : BWord L)
    (hT : BWord.bandsFrom (P ++ u₁ :: u₂ :: Q) Tw = some []) (hB : BWord.bandsFrom [] Bw = some (P ++ l₁ :: l₂ :: Q)) :
    BWord.bandsFrom [u₁, u₂] (openBandW P Q Tw Bw) = some [l₁, l₂] := by
  have b1 : BWord.bandsFrom [u₁, u₂] (cupsRainbowW 2 P) = some (u₁ :: u₂ :: (P ++ P.reverse)) := by
    simpa using bandsFrom_cupsRainbowW P [u₁, u₂] []
  have b3 : BWord.bandsFrom (P ++ u₁ :: u₂ :: P.reverse) (cupsRainbowW (P.length + 2) Q) =
      some (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    simpa using bandsFrom_cupsRainbowW Q (P ++ [u₁, u₂]) P.reverse
  have b4 : BWord.bandsFrom (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) Tw = some (Q.reverse ++ P.reverse) := by
    simpa using bandsFrom_append_post (Q.reverse ++ P.reverse) hT
  have b5 : BWord.bandsFrom (Q.reverse ++ P.reverse) Bw = some (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    simpa using bandsFrom_append_post (Q.reverse ++ P.reverse) hB
  have b6 : BWord.bandsFrom (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) (capsRainbowW (P.length + 2) Q) =
      some (P ++ l₁ :: l₂ :: P.reverse) := by
    simpa using bandsFrom_capsRainbowW Q (P ++ [l₁, l₂]) P.reverse
  have b8 : BWord.bandsFrom (l₁ :: l₂ :: (P ++ P.reverse)) (capsRainbowW 2 P) = some [l₁, l₂] := by
    simpa using bandsFrom_capsRainbowW P [l₁, l₂] []
  simp only [openBandW, BWord.bandsFrom_append, b1, Option.bind_some, bandsFrom_legsUpW, b3, b4, b5, b6,
    bandsFrom_legsDownW, b8]

end openBand

section openAtQ

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `0̂` as a band word (`net15jOpenAtQ`). -/
theorem evalFrom_openAtBandQ_0 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.evalFrom a ν (slotUpBands f 0) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}),
        .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)))))
      ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
        .cup 0 (f {0, 2, 4})]))) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 0 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tr0 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotLowBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tr2 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotLowBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tr3 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotLowBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
      ((S 1).shiftPos 6)) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
        f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
      ((S 1).shiftPos 6))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
        f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
        f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6))))) = some [] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6))))) =
      net15jPreOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 0 := by
    rw [BWord.evalFrom_append _ _ _ tv3, BWord.evalFrom_append _ _ _ tv2, BWord.evalFrom_append _ _ _ tv1,
        BWord.evalFrom_append _ _ _ tv0, tr0, tr2, tr3]
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have br1 : BWord.evalFrom a ν [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotLowBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have eB : BWord.evalFrom a ν [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) =
      net15jSufOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 0 := by
    rw [BWord.evalFrom_append _ _ _ bv0, br1]
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, ]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
    f {0, 1, 4}] ++ f {1, 2, 3} :: f {1, 3, 4} :: [f {2, 3, 4}, f {0, 2, 4}]) ([.cap 0, .cap 2, .cap 1, .cap 2] ++
      ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
        ((S 1).shiftPos 6))))) = some [] := tv4
  have hB : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}] ++ f {1, 2, 4} :: f {2, 3, 4} :: [f {2, 3, 4}, f {0, 2, 4}]) := bv1
  have hO := evalFrom_openBandW (k := k) a ν (f {1, 2, 3}) (f {1, 3, 4}) (f {1, 2, 4}) (f {2, 3, 4}) [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ hT hB
  rw [show slotUpBands f 0 = [f {1, 2, 3}, f {1, 3, 4}] from rfl, hO, net15jOpenAtQ, ← eT, ← eB]
  congr <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `1̂` as a band word (`net15jOpenAtQ`). -/
theorem evalFrom_openAtBandQ_1 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.evalFrom a ν (slotUpBands f 1) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}] []
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}),
        .X 3 d, .X 2 d, .cap 0]))))
      ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
        .cup 0 (f {0, 2, 4})])))) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 1 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tr1 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotLowBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tr2 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotLowBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
        f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0]))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
        f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])))) = some [] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])))) =
      net15jPreOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 1 := by
    rw [BWord.evalFrom_append _ _ _ tv2, BWord.evalFrom_append _ _ _ tv1, BWord.evalFrom_append _ _ _ tv0, tr1, tr2]
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have br1 : BWord.evalFrom a ν [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotLowBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have br2 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotLowBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
    .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have eB : BWord.evalFrom a ν [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
    .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) =
      net15jSufOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 1 := by
    rw [BWord.evalFrom_append _ _ _ bv1, BWord.evalFrom_append _ _ _ bv0, br1, br2]
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, ]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
    f {1, 3, 4}] ++ f {0, 3, 4} :: f {0, 2, 3} :: []) ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++
      ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])))) = some [] := tv3
  have hB : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
    .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some ([f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] ++ f {2, 3, 4} :: f {0, 2, 4} :: []) := bv2
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 3, 4}) (f {0, 2, 3}) (f {2, 3, 4}) (f {0, 2, 4}) [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ hT hB
  rw [show slotUpBands f 1 = [f {0, 3, 4}, f {0, 2, 3}] from rfl, hO, net15jOpenAtQ, ← eT, ← eB]
  congr <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `2̂` as a band word (`net15jOpenAtQ`). -/
theorem evalFrom_openAtBandQ_2 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.evalFrom a ν (slotUpBands f 2) (openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
      f {1, 2, 3}, f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5))
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++
        ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
          .cup 0 (f {0, 2, 4})])))))) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 2 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tr0 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotLowBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5)) = some [] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have eT : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5)) =
      net15jPreOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 2 := by
    rw [BWord.evalFrom_append _ _ _ tv0, tr0]
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape,

      Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have br1 : BWord.evalFrom a ν [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotLowBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have br2 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotLowBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have br3 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotLowBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
    .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
    ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
    ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
        f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have eB : BWord.evalFrom a ν [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
    ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})]))))) =
      net15jSufOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 2 := by
    rw [BWord.evalFrom_append _ _ _ bv3, BWord.evalFrom_append _ _ _ bv2, BWord.evalFrom_append _ _ _ bv1,
        BWord.evalFrom_append _ _ _ bv0, br1, br2, br3]
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,

      Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 1, 2}] ++ f {0, 1, 3} :: f {0, 3, 4} :: [f {0, 3, 4}, f {0, 1, 3},
    f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]) ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5)) = some [] := tv1
  have hB : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
    ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})]))))) = some ([f {0, 1, 2}] ++ f {0, 1, 4} :: f {1, 3, 4} :: [f {0, 3, 4},
        f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]) := bv4
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 1, 3}) (f {0, 3, 4}) (f {0, 1, 4}) (f {1, 3, 4}) [f {0, 1,
      2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ hT hB
  rw [show slotUpBands f 2 = [f {0, 1, 3}, f {0, 3, 4}] from rfl, hO, net15jOpenAtQ, ← eT, ← eB]
  congr <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `3̂` as a band word (`net15jOpenAtQ`). -/
theorem evalFrom_openAtBandQ_3 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.evalFrom a ν (slotUpBands f 3) (openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}),
        .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))))
      ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 3 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tr0 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotLowBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tr1 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotLowBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tr3 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotLowBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tr4 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}]) (BWord.evalFrom a ν (slotLowBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
      ((S 0).shiftPos 4))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
        f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
      ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
        f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4},
        f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))))) = some [] := by
    rw [BWord.bandsFrom_append, tv4, Option.bind_some, tq5]
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))))) =
      net15jPreOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 3 := by
    rw [BWord.evalFrom_append _ _ _ tv4, BWord.evalFrom_append _ _ _ tv3, BWord.evalFrom_append _ _ _ tv2,
        BWord.evalFrom_append _ _ _ tv1, BWord.evalFrom_append _ _ _ tv0, tr0, tr1, tr3, tr4]
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape,

      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have eB : BWord.evalFrom a ν [] ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})]) =
      net15jSufOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 3 := by
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,

      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow,
      Blk15.evalQ]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}] ++ f {0, 2, 4} :: f {0, 1, 2} :: [f {0, 1, 4}, f {1, 2, 4},
    f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]) ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++
      ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
        ((S 0).shiftPos 4)))))) = some [] := tv5
  have hB : BWord.bandsFrom [] ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})]) = some ([f {0, 2, 4}] ++ f {1, 2, 4} :: f {0, 1, 4} :: [f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]) := bv0
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 2, 4}) (f {0, 1, 2}) (f {1, 2, 4}) (f {0, 1, 4}) [f {0, 2,
      4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ hT hB
  rw [show slotUpBands f 3 = [f {0, 2, 4}, f {0, 1, 2}] from rfl, hO, net15jOpenAtQ, ← eT, ← eB]
  congr <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    slotLow, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `4̂` as a band word (`net15jOpenAtQ`). -/
theorem evalFrom_openAtBandQ_4 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.evalFrom a ν (slotUpBands f 4) (openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}] [f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2])
      ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
        ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
          .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))))) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 4 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have eT : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2},
    f {0, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2]) =
      net15jPreOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 4 := by
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape,

      Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow,
      Blk15.evalQ]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
    .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have br1 : BWord.evalFrom a ν [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotLowBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have br2 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
        f {0, 1, 4}]) (BWord.evalFrom a ν (slotLowBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have br3 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}]) (BWord.evalFrom a ν (slotLowBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4},
    f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have br5 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
    f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotLowBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
    .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
    .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++
    ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++
    ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
      .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
        f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
    ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
      .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4},
        f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv4, Option.bind_some, bq5]
  have eB : BWord.evalFrom a ν [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
    ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
      .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) =
      net15jSufOpQ (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) 4 := by
    rw [BWord.evalFrom_append _ _ _ bv4, BWord.evalFrom_append _ _ _ bv3, BWord.evalFrom_append _ _ _ bv2,
        BWord.evalFrom_append _ _ _ bv1, BWord.evalFrom_append _ _ _ bv0, br1, br2, br3, br5]
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,

      Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4},
    f {0, 1, 3}] ++ f {0, 1, 2} :: f {0, 2, 3} :: [f {0, 2, 3}]) ([.cap 0, .cap 2, .cap 1, .cap 2]) = some [] := tv0
  have hB : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++
    ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}),
      .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some ([f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4},
        f {0, 3, 4}, f {0, 1, 3}] ++ f {0, 1, 3} :: f {1, 2, 3} :: [f {0, 2, 3}]) := bv5
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 1, 2}) (f {0, 2, 3}) (f {0, 1, 3}) (f {1, 2, 3}) [f {0, 1, 2},
      f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ hT hB
  rw [show slotUpBands f 4 = [f {0, 1, 2}, f {0, 2, 3}] from rfl, hO, net15jOpenAtQ, ← eT, ← eB]
  congr <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

end openAtQ

section openAtR

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `0̂` reflected, as a band word (`net15jOpenAtR`). -/
theorem evalFrom_openAtBandR_0 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.evalFrom a ν (slotLowBands f 0) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3,
        4}, f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1))
      ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 0 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tr0 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotUpBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1)) = some [] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1)) =
      net15jPreOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 0 := by
    rw [BWord.evalFrom_append _ _ _ tv0, tr0]
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, Blk15.evalR, slotPos, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, mul_assoc]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have br1 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0,
      2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
          3}]) (BWord.evalFrom a ν (slotUpBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have br2 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotUpBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have br4 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0,
      3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3,
          4}]) (BWord.evalFrom a ν (slotUpBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have eB : BWord.evalFrom a ν [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) =
      net15jSufOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 0 := by
    rw [BWord.evalFrom_append _ _ _ bv3, BWord.evalFrom_append _ _ _ bv2, BWord.evalFrom_append _ _ _ bv1,
        BWord.evalFrom_append _ _ _ bv0, br1, br2, br4]
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape, Blk15.evalR, slotPos, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] ++ f {1, 2, 4} :: f {2, 3,
      4} :: [f {2, 3, 4}, f {0, 2, 4}]) ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1)) = some [] := tv1
  have hB : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
      4}] ++ f {1, 2, 3} :: f {1, 3, 4} :: [f {2, 3, 4}, f {0, 2, 4}]) := bv4
  have hO := evalFrom_openBandW (k := k) a ν (f {1, 2, 4}) (f {2, 3, 4}) (f {1, 2, 3}) (f {1, 3, 4}) [f {0, 2, 4},
      f {0, 2,
      4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ hT hB
  rw [show slotLowBands f 0 = [f {1, 2, 4}, f {2, 3, 4}] from rfl, hO, net15jOpenAtR, ← eT, ← eB]
  congr 1 <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `1̂` reflected, as a band word (`net15jOpenAtR`). -/
theorem evalFrom_openAtBandR_1 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.evalFrom a ν (slotLowBands f 1) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2,
        3}, f {1, 3, 4}] []
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)))
      ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0,
          3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 1 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tr0 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
          4}]) (BWord.evalFrom a ν (slotUpBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tr1 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotUpBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0,
      1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4))) = some [] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4))) =
      net15jPreOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 1 := by
    rw [BWord.evalFrom_append _ _ _ tv1, BWord.evalFrom_append _ _ _ tv0, tr0, tr1]
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, Blk15.evalR, slotPos, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, mul_assoc]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have br1 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0,
      2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
          3}]) (BWord.evalFrom a ν (slotUpBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have br2 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotUpBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have eB : BWord.evalFrom a ν [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) =
      net15jSufOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 1 := by
    rw [BWord.evalFrom_append _ _ _ bv2, BWord.evalFrom_append _ _ _ bv1, BWord.evalFrom_append _ _ _ bv0, br1, br2]
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape, Blk15.evalR, slotPos, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] ++ f {2,
      3, 4} :: f {0, 2, 4} :: []) ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4))) = some [] := tv2
  have hB : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some ([f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}] ++ f {0, 3, 4} :: f {0, 2, 3} :: []) := bv3
  have hO := evalFrom_openBandW (k := k) a ν (f {2, 3, 4}) (f {0, 2, 4}) (f {0, 3, 4}) (f {0, 2, 3}) [f {0, 2, 4},
      f {0, 2,
      4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ hT hB
  rw [show slotLowBands f 1 = [f {2, 3, 4}, f {0, 2, 4}] from rfl, hO, net15jOpenAtR, ← eT, ← eB]
  congr 1 <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `2̂` reflected, as a band word (`net15jOpenAtR`). -/
theorem evalFrom_openAtBandR_2 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.evalFrom a ν (slotLowBands f 2) (openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
        3}, f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4])))))
      ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
          2})]))) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 2 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tr1 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0,
      3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3,
          4}]) (BWord.evalFrom a ν (slotUpBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tr2 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
          4}]) (BWord.evalFrom a ν (slotUpBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tr3 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotUpBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq4 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4])) = some [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
      f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}),
      .X 2 d, .X 3 d, .cap 4])))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4]))))) = some [] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have eT : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4]))))) =
      net15jPreOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 2 := by
    rw [BWord.evalFrom_append _ _ _ tv3, BWord.evalFrom_append _ _ _ tv2, BWord.evalFrom_append _ _ _ tv1,
        BWord.evalFrom_append _ _ _ tv0, tr1, tr2, tr3]
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,


      Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have br1 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0,
      2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
          3}]) (BWord.evalFrom a ν (slotUpBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have eB : BWord.evalFrom a ν [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0,
      2, 3}), .cup 0 (f {0, 1, 2})])) =
      net15jSufOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 2 := by
    rw [BWord.evalFrom_append _ _ _ bv0, br1]
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape,


      Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands,
      Blk15.evalR, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 1, 2}] ++ f {0, 1, 4} :: f {1, 3, 4} :: [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3},
      f {1, 2, 3}, f {0, 2, 3}]) ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4]))))) = some [] := tv4
  have hB : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some ([f {0, 1, 2}] ++ f {0, 1, 3} :: f {0, 3, 4} :: [f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]) := bv1
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 1, 4}) (f {1, 3, 4}) (f {0, 1, 3}) (f {0, 3, 4}) [f {0, 1,
      2}] [f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ hT hB
  rw [show slotLowBands f 2 = [f {0, 1, 4}, f {1, 3, 4}] from rfl, hO, net15jOpenAtR, ← eT, ← eB]
  congr 1 <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `3̂` reflected, as a band word (`net15jOpenAtR`). -/
theorem evalFrom_openAtBandR_3 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.evalFrom a ν (slotLowBands f 3) (openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
        4}, f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2])
      ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))))) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 3 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have eT : BWord.evalFrom a ν [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2]) =
      net15jPreOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 3 := by
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,


      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow,
      Blk15.evalR]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have br1 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0,
      2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) =
      sh (bandStrands ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
          3}]) (BWord.evalFrom a ν (slotUpBands f 4) (S 4)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have br2 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotUpBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have br4 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0,
      3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3,
          4}]) (BWord.evalFrom a ν (slotUpBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq5 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have br5 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
          4}]) (BWord.evalFrom a ν (slotUpBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv4, Option.bind_some, bq5]
  have eB : BWord.evalFrom a ν [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) =
      net15jSufOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 3 := by
    rw [BWord.evalFrom_append _ _ _ bv4, BWord.evalFrom_append _ _ _ bv3, BWord.evalFrom_append _ _ _ bv2,
        BWord.evalFrom_append _ _ _ bv1, BWord.evalFrom_append _ _ _ bv0, br1, br2, br4, br5]
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape,


      Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 2, 4}] ++ f {1, 2, 4} :: f {0, 1, 4} :: [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4},
      f {2, 3, 4}, f {0, 2, 4}]) ([.cap 0, .cap 1, .cap 3, .cap 2]) = some [] := tv0
  have hB : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some ([f {0, 2, 4}] ++ f {0, 2, 4} :: f {0, 1,
      2} :: [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]) := bv5
  have hO := evalFrom_openBandW (k := k) a ν (f {1, 2, 4}) (f {0, 1, 4}) (f {0, 2, 4}) (f {0, 1, 2}) [f {0, 2,
      4}] [f {0, 1,
      4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ hT hB
  rw [show slotLowBands f 3 = [f {1, 2, 4}, f {0, 1, 4}] from rfl, hO, net15jOpenAtR, ← eT, ← eB]
  congr 1 <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    slotLow, bandStrands] <;> omega

set_option maxHeartbeats 1600000 in
/-- The slotted 15j word opened at its slot `4̂` reflected, as a band word (`net15jOpenAtR`). -/
theorem evalFrom_openAtBandR_4 (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.evalFrom a ν (slotLowBands f 4) (openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
        3}] [f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))))
      ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 4 := by
  have hE : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl
  -- the closing half
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tr0 : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) =
      sh (bandStrands ν [f {0, 1, 2}]) (BWord.evalFrom a ν (slotUpBands f 2) (S 2)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tr2 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0,
      3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3,
          4}]) (BWord.evalFrom a ν (slotUpBands f 1) (S 1)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tr3 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) =
      sh (bandStrands ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
          4}]) (BWord.evalFrom a ν (slotUpBands f 0) (S 0)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tr4 : BWord.evalFrom a ν [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2,
      3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) =
      sh (bandStrands ν [f {0, 2, 4}]) (BWord.evalFrom a ν (slotUpBands f 3) (S 3)) :=
    BWord.evalFrom_shiftPos a ν [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq5 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)) = some [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1,
      3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1)))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}),
      .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))))) = some [] := by
    rw [BWord.bandsFrom_append, tv4, Option.bind_some, tq5]
  have eT : BWord.evalFrom a ν [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1,
      2, 3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))))) =
      net15jPreOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 4 := by
    rw [BWord.evalFrom_append _ _ _ tv4, BWord.evalFrom_append _ _ _ tv3, BWord.evalFrom_append _ _ _ tv2,
        BWord.evalFrom_append _ _ _ tv1, BWord.evalFrom_append _ _ _ tv0, tr0, tr2, tr3, tr4]
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, List.drop_succ_cons,


      Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
    all_goals (try ac_rfl)
  -- the creating half
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have eB : BWord.evalFrom a ν [] ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0,
      1, 2})]) =
      net15jSufOpR (fun F => ν (f F)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) 4 := by
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape,


      Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow,
      Blk15.evalR]
    all_goals (try simp only [two_mul])
    all_goals (try ac_rfl)
  have hT : BWord.bandsFrom ([f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] ++ f {0, 1,
      3} :: f {1, 2, 3} :: [f {0, 2, 3}]) ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))))) = some [] := tv5
  have hB : BWord.bandsFrom [] ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})]) = some ([f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] ++ f {0, 1, 2} :: f {0, 2,
      3} :: [f {0, 2, 3}]) := bv0
  have hO := evalFrom_openBandW (k := k) a ν (f {0, 1, 3}) (f {1, 2, 3}) (f {0, 1, 2}) (f {0, 2, 3}) [f {0, 1, 2},
      f {0, 1,
      3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ hT hB
  rw [show slotLowBands f 4 = [f {0, 1, 3}, f {1, 2, 3}] from rfl, hO, net15jOpenAtR, ← eT, ← eB]
  congr 1 <;> simp [net15jPad, net15jSuf, slotIdx, net15jShape, chainW, Blk15.outW, slotPos, Blk15.lowW,
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

end openAtR

section openWordQ

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The opened word at the slot `0̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandQ_0 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsFrom (slotUpBands f 0) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4},
        f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)))))
      ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
          4})]))) = some (slotLowBands f 0) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4},
      f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)) = some [f {0, 1, 2},
      f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0,
      1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1,
      .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6))))) = some [] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
      4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0,
      2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2,
      4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  exact bandsFrom_openBandW (f {1, 2, 3}) (f {1, 3, 4}) (f {1, 2, 4}) (f {2, 3, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0,
      1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ tv4 bv1

/-- The opened word at the slot `1̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandQ_1 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsFrom (slotUpBands f 1) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}] []
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0]))))
      ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
          .cup 0 (f {0, 2, 4})])))) = some (slotLowBands f 1) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4},
      f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])) = some [f {0, 1, 2},
      f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0]))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3},
      f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1,
      .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0])))) = some [] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
      4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0,
      2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2,
      4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3,
      4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
      4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  exact bandsFrom_openBandW (f {0, 3, 4}) (f {0, 2, 3}) (f {2, 3, 4}) (f {0, 2, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0,
      1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ tv3 bv2

/-- The opened word at the slot `2̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandQ_2 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsFrom (slotUpBands f 2) (openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5))
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
          .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
          .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some (slotLowBands f 2) := by
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5)) = some [] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
      4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0,
      2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4},
      f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2,
      4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3,
      4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
      4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1,
      4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
      .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1,
      3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  exact bandsFrom_openBandW (f {0, 1, 3}) (f {0, 3, 4}) (f {0, 1, 4}) (f {1, 3, 4}) [f {0, 1, 2}] [f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ tv1 bv4

/-- The opened word at the slot `3̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandQ_3 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsFrom (slotUpBands f 3) (openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))))
      ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
          4})])) = some (slotLowBands f 3) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4},
      f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have tq5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0,
      1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1,
      .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))))) = some [] := by
    rw [BWord.bandsFrom_append, tv4, Option.bind_some, tq5]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
      4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0,
      2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  exact bandsFrom_openBandW (f {0, 2, 4}) (f {0, 1, 2}) (f {1, 2, 4}) (f {0, 1, 4}) [f {0, 2, 4}] [f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ tv5 bv0

/-- The opened word at the slot `4̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandQ_4 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsFrom (slotUpBands f 4) (openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
        3}] [f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2])
      ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
          .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
          .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))))) = some (slotLowBands f 4) := by
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2,
      4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0,
      2, 4}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have bq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4},
      f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2,
      4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3,
      4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1,
      4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1,
      4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4},
      f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
      .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1,
      3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
      .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
      .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some [f {0, 1, 2}, f {0, 1, 3},
      f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv4, Option.bind_some, bq5]
  exact bandsFrom_openBandW (f {0, 1, 2}) (f {0, 2, 3}) (f {0, 1, 3}) (f {1, 2, 3}) [f {0, 1, 2}, f {0, 1, 3}, f {0,
      3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ tv0 bv5

/-- **The opened word of a plain node at the slot `m̂`**, as a band word. -/
def openWordQ (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L) : Fin 5 → BWord L
  | 0 => openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)))))
      ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))
  | 1 => openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] []
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0]))))
      ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}),
          .cup 0 (f {0, 2, 4})])))
  | 2 => openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5))
      ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
          .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
          .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))
  | 3 => openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d,
          .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))))
      ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])
  | 4 => openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}]
      ([.cap 0, .cap 2, .cap 1, .cap 2])
      ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d,
          .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}),
          .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))))

/-- The opened word runs between the legs of its slot. -/
theorem bandsFrom_openWordQ (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) (m : Fin 5) :
    BWord.bandsFrom (slotUpBands f m) (openWordQ f d S m) = some (slotLowBands f m) := by
  match m with
  | 0 => exact bandsFrom_openAtBandQ_0 f d S hS
  | 1 => exact bandsFrom_openAtBandQ_1 f d S hS
  | 2 => exact bandsFrom_openAtBandQ_2 f d S hS
  | 3 => exact bandsFrom_openAtBandQ_3 f d S hS
  | 4 => exact bandsFrom_openAtBandQ_4 f d S hS

/-- **The opened word of a plain node evaluates to `net15jOpenAtQ`.** -/
theorem evalFrom_openWordQ (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) (m : Fin 5) :
    BWord.evalFrom a ν (slotUpBands f m) (openWordQ f d S m) =
      net15jOpenAtQ (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotLowBands f m) (S m)) m := by
  match m with
  | 0 => exact evalFrom_openAtBandQ_0 a ν f d S hS
  | 1 => exact evalFrom_openAtBandQ_1 a ν f d S hS
  | 2 => exact evalFrom_openAtBandQ_2 a ν f d S hS
  | 3 => exact evalFrom_openAtBandQ_3 a ν f d S hS
  | 4 => exact evalFrom_openAtBandQ_4 a ν f d S hS

end openWordQ

section openWordR

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The opened word at the slot `0̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandR_0 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsFrom (slotLowBands f 0) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4},
        f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1))
      ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some (slotUpBands f 0) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1)) = some [] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  exact bandsFrom_openBandW (f {1, 2, 4}) (f {2, 3, 4}) (f {1, 2, 3}) (f {1, 3, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0,
      1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ tv1 bv4

/-- The opened word at the slot `1̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandR_1 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsFrom (slotLowBands f 1) (openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
        f {1, 3, 4}] []
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)))
      ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0,
          3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some (slotUpBands f 1) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0,
      1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4))) = some [] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  exact bandsFrom_openBandW (f {2, 3, 4}) (f {0, 2, 4}) (f {0, 3, 4}) (f {0, 2, 3}) [f {0, 2, 4}, f {0, 2, 4}, f {0,
      1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ tv2 bv3

/-- The opened word at the slot `2̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandR_2 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsFrom (slotLowBands f 2) (openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3},
        f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4])))))
      ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
          2})]))) = some (slotUpBands f 2) := by
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq1 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq4 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4])) = some [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
      f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}),
      .X 2 d, .X 3 d, .cap 4])))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3,
      4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4]))))) = some [] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  exact bandsFrom_openBandW (f {0, 1, 4}) (f {1, 3, 4}) (f {0, 1, 3}) (f {0, 3, 4}) [f {0, 1, 2}] [f {0, 3, 4},
      f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ tv4 bv1

/-- The opened word at the slot `3̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandR_3 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsFrom (slotLowBands f 3) (openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4},
        f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2])
      ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))))) = some (slotUpBands f 3) := by
  have tq0 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2,
      3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4)
  have bq2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have bq3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have bq5 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have bv0 := bq0
  have bv1 : BWord.bandsFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2,
      3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1,
      3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1,
      3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
      .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, bv4, Option.bind_some, bq5]
  exact bandsFrom_openBandW (f {1, 2, 4}) (f {0, 1, 4}) (f {0, 2, 4}) (f {0, 1, 2}) [f {0, 2, 4}] [f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ tv0 bv5

/-- The opened word at the slot `4̂` runs between the legs of the slot. -/
theorem bandsFrom_openAtBandR_4 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsFrom (slotLowBands f 4) (openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1,
        3}] [f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))))
      ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
          2})])) = some (slotUpBands f 4) := by
  have tq0 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3},
      f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsFrom_shiftPos [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2)
  have tq1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2},
      f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tq2 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3,
      4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3},
      f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1)
  have tq3 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0)
  have tq4 : BWord.bandsFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsFrom_shiftPos [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3)
  have tq5 : BWord.bandsFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3,
      4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)) = some [f {0, 2, 4},
      f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1,
      3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
      .cap 4] ++ ((S 2).shiftPos 1)))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4},
      f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}),
      .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4},
      f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2,
      3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3,
      .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
      .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))))) = some [] := by
    rw [BWord.bandsFrom_append, tv4, Option.bind_some, tq5]
  have bq0 : BWord.bandsFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1,
      2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0,
      2, 3}] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have bv0 := bq0
  exact bandsFrom_openBandW (f {0, 1, 3}) (f {1, 2, 3}) (f {0, 1, 2}) (f {0, 2, 3}) [f {0, 1, 2}, f {0, 1, 3}, f {0,
      3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ tv5 bv0

/-- **The opened word of a reflected node at the slot `m̂`**, as a band word. -/
def openWordR (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L) : Fin 5 → BWord L
  | 0 => openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1))
      ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))
  | 1 => openBandW [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] []
      ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)))
      ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0,
          3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))
  | 2 => openBandW [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4])))))
      ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))
  | 3 => openBandW [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}]
      ([.cap 0, .cap 1, .cap 3, .cap 2])
      ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d,
          .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}),
          .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))))
  | 4 => openBandW [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}]
      ([.cap 0, .cap 1, .cap 3,
          .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d,
          .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))))
      ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])

/-- The opened word runs between the legs of its slot. -/
theorem bandsFrom_openWordR (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) (m : Fin 5) :
    BWord.bandsFrom (slotLowBands f m) (openWordR f d S m) = some (slotUpBands f m) := by
  match m with
  | 0 => exact bandsFrom_openAtBandR_0 f d S hS
  | 1 => exact bandsFrom_openAtBandR_1 f d S hS
  | 2 => exact bandsFrom_openAtBandR_2 f d S hS
  | 3 => exact bandsFrom_openAtBandR_3 f d S hS
  | 4 => exact bandsFrom_openAtBandR_4 f d S hS

/-- **The opened word of a reflected node evaluates to `net15jOpenAtR`.** -/
theorem evalFrom_openWordR (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) (m : Fin 5) :
    BWord.evalFrom a ν (slotLowBands f m) (openWordR f d S m) =
      net15jOpenAtR (fun F => ν (f F)) a (if d then (a : k) else (a : k)⁻¹)
        (fun m => BWord.evalFrom a ν (slotUpBands f m) (S m)) m := by
  match m with
  | 0 => exact evalFrom_openAtBandR_0 a ν f d S hS
  | 1 => exact evalFrom_openAtBandR_1 a ν f d S hS
  | 2 => exact evalFrom_openAtBandR_2 a ν f d S hS
  | 3 => exact evalFrom_openAtBandR_3 a ν f d S hS
  | 4 => exact evalFrom_openAtBandR_4 a ν f d S hS

end openWordR

section glueBand

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The two bottom bands crossed (`X 0 d`) when `x` holds, else nothing. -/
def legXW (x d : Bool) : BWord L := if x then [.X 0 d] else []

/-- The dumbbell of a slot: its two start bands fused into the band `e`, split into the end bands `out`. -/
def dumbW (out : List L) (e : L) : BWord L := [.V 0 (out.getD 0 default) (out.getD 1 default), .W 0 e]

lemma bandsFrom_legXW (x d : Bool) (b₁ b₂ : L) :
    BWord.bandsFrom [b₁, b₂] (legXW x d : BWord L) = some (if x then [b₁, b₂].reverse else [b₁, b₂]) := by
  cases x <;> simp [legXW, BWord.bandsFrom, BGenB.bands]

lemma evalFrom_legXW (a : kˣ) (ν : L → ℕ) (x d : Bool) (b₁ b₂ : L) :
    BWord.evalFrom a ν [b₁, b₂] (legXW x d : BWord L) =
      if x then bundleX (if d then (a : k) else (a : k)⁻¹) (eA a) 0 (ν b₁) (ν b₂) else 1 := by
  cases x <;> simp [legXW, BWord.evalFrom, BWord.bandsFrom, BGenB.op, strandsBelow]

lemma bandsFrom_jwPair (b₁ b₂ : L) : BWord.bandsFrom [b₁, b₂] ([.jw 0, .jw 1] : BWord L) = some [b₁, b₂] := by
  simp [BWord.bandsFrom, BGenB.bands]

lemma evalFrom_jwPair (a : kˣ) (ν : L → ℕ) (b₁ b₂ : L) :
    BWord.evalFrom a ν [b₁, b₂] ([.jw 0, .jw 1] : BWord L) = Qab (a ^ 2) (ν b₁) (ν b₂) := by
  simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, Qab]

lemma bandsFrom_dumbW (s₁ s₂ x y e : L) : BWord.bandsFrom [s₁, s₂] (dumbW [x, y] e) = some [x, y] := by
  simp [dumbW, BWord.bandsFrom, BGenB.bands]

lemma evalFrom_dumbW (a : kˣ) (ν : L → ℕ) (s₁ s₂ x y e : L) :
    BWord.evalFrom a ν [s₁, s₂] (dumbW [x, y] e) =
      Vop (a ^ 2) (ν x) (ν y) (arms15 (ν x) (ν y) (ν e)) * Wop (a ^ 2) (ν s₁) (ν s₂) (arms15 (ν s₁) (ν s₂) (ν e)) := by
  simp [dumbW, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, arms15, sh_zero_left]

/-- The lower legs of a slot through the labels have the widths of `slotLow`. -/
lemma slotLowBands_spec (f : Finset (Fin 5) → L) (ν : L → ℕ) (m : Fin 5) :
    slotLowBands f m = [(slotLowBands f m).getD 0 default, (slotLowBands f m).getD 1 default] ∧
      ν ((slotLowBands f m).getD 0 default) = (slotLow (fun F => ν (f F)) m).1 ∧
      ν ((slotLowBands f m).getD 1 default) = (slotLow (fun F => ν (f F)) m).2 := by
  match m with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩

/-- The upper legs of a slot through the labels have the widths of `slotUp`. -/
lemma slotUpBands_spec (f : Finset (Fin 5) → L) (ν : L → ℕ) (m : Fin 5) :
    slotUpBands f m = [(slotUpBands f m).getD 0 default, (slotUpBands f m).getD 1 default] ∧
      ν ((slotUpBands f m).getD 0 default) = (slotUp (fun F => ν (f F)) m).1 ∧
      ν ((slotUpBands f m).getD 1 default) = (slotUp (fun F => ν (f F)) m).2 := by
  match m with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩

end glueBand

section glueTreeBand

variable {L : Type*} [Inhabited L] {N : ℕ}

namespace GlueTree

variable (G : GlueTree N) (lab : Fin N → Finset (Fin 5) → L) (tet : Fin N → Fin 5 → L)

/-- The start legs of the slot `m̂` of the node `n` as bands, its triangles labelled by `lab n`. -/
def srcBands (n : Fin N) (m : Fin 5) : List L :=
  if (G.kind n).refl then slotUpBands (lab n) m else slotLowBands (lab n) m

/-- The end legs of the slot `m̂` of the node `n` as bands. -/
def tgtBands (n : Fin N) (m : Fin 5) : List L :=
  if (G.kind n).refl then slotLowBands (lab n) m else slotUpBands (lab n) m

/-- **The slot words of the glued tree as band words**, block by block as `glueD`: a dumbbell (its tetrahedron band
labelled by `tet`), or the projector pairs, the leg crossings and the child's band word opened at its slot. -/
def glueBandD : ℕ → Fin N → Fin 5 → BWord L
  | 0, n, m => dumbW (G.tgtBands lab n m) (tet n m)
  | d + 1, n, m =>
    match G.kid n m with
    | none => dumbW (G.tgtBands lab n m) (tet n m)
    | some (c, m', xl, xu) =>
      [.jw 0, .jw 1] ++ (legXW xu false ++ ((if (G.kind c).refl then
        openWordR (lab c) (!(G.kind c).inv) (glueBandD d c) m' else
        openWordQ (lab c) (!(G.kind c).inv) (glueBandD d c) m') ++ (legXW xl true ++ [.jw 0, .jw 1])))

/-- **The glued word of the tree as a band word**, closed at the network `root`. -/
def glueBand (d : ℕ) (root : Fin N) : BWord L :=
  if (G.kind root).refl then net15jBandR (lab root) (!(G.kind root).inv) (G.glueBandD lab tet d root)
  else net15jBandQ (lab root) (!(G.kind root).inv) (G.glueBandD lab tet d root)

/-- **The legs of every glued slot meet**: the start legs of a slot, crossed when its start legs are, are the end legs
of the child's slot, and the child's start legs, crossed when its end legs are, are the end legs of the slot. -/
def LegsAligned : Prop :=
  ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) →
    (if xl then (G.srcBands lab n m).reverse else G.srcBands lab n m) = G.tgtBands lab c m' ∧
      (if xu then (G.srcBands lab c m').reverse else G.srcBands lab c m') = G.tgtBands lab n m

variable {G lab tet}

lemma srcBands_spec (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (n : Fin N) (m : Fin 5) :
    ∃ s₁ s₂, G.srcBands lab n m = [s₁, s₂] ∧ ν s₁ = (G.src n m).1 ∧ ν s₂ = (G.src n m).2 := by
  have hJn : (fun F => ν (lab n F)) = G.J n := funext (hJ n)
  unfold srcBands GlueTree.src NodeKind.slotSrc
  split_ifs
  · obtain ⟨e, h1, h2⟩ := slotUpBands_spec (lab n) ν m
    rw [hJn] at h1 h2
    exact ⟨_, _, e, h1, h2⟩
  · obtain ⟨e, h1, h2⟩ := slotLowBands_spec (lab n) ν m
    rw [hJn] at h1 h2
    exact ⟨_, _, e, h1, h2⟩

lemma tgtBands_spec (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (n : Fin N) (m : Fin 5) :
    ∃ s₁ s₂, G.tgtBands lab n m = [s₁, s₂] ∧ ν s₁ = (G.tgt n m).1 ∧ ν s₂ = (G.tgt n m).2 := by
  have hJn : (fun F => ν (lab n F)) = G.J n := funext (hJ n)
  unfold tgtBands GlueTree.tgt NodeKind.slotTgt
  split_ifs
  · obtain ⟨e, h1, h2⟩ := slotLowBands_spec (lab n) ν m
    rw [hJn] at h1 h2
    exact ⟨_, _, e, h1, h2⟩
  · obtain ⟨e, h1, h2⟩ := slotUpBands_spec (lab n) ν m
    rw [hJn] at h1 h2
    exact ⟨_, _, e, h1, h2⟩

lemma eA_aHalf (θ : ℝ) : (eA (aHalf θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) = modelE (qE θ) := by
  rw [← aHalf_sq]; rfl

lemma dumbW_spec (θ : ℝ) (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (hI : ∀ n m, ν (tet n m) = G.I n m)
    (n : Fin N) (m : Fin 5) :
    BWord.bandsFrom (G.srcBands lab n m) (dumbW (G.tgtBands lab n m) (tet n m)) = some (G.tgtBands lab n m) ∧
      BWord.evalFrom (aHalf θ) ν (G.srcBands lab n m) (dumbW (G.tgtBands lab n m) (tet n m)) = G.nodeDumb θ n m := by
  obtain ⟨s₁, s₂, hs, hs₁, hs₂⟩ := srcBands_spec ν hJ n m
  obtain ⟨t₁, t₂, ht, ht₁, ht₂⟩ := tgtBands_spec ν hJ n m
  rw [hs, ht, bandsFrom_dumbW, evalFrom_dumbW, hs₁, hs₂, ht₁, ht₂, hI, aHalf_sq]
  exact ⟨rfl, rfl⟩

lemma openSpec (θ : ℝ) (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (d : ℕ) (c : Fin N)
    (ih : ∀ m, BWord.bandsFrom (G.srcBands lab c m) (G.glueBandD lab tet d c m) = some (G.tgtBands lab c m) ∧
      BWord.evalFrom (aHalf θ) ν (G.srcBands lab c m) (G.glueBandD lab tet d c m) = G.glueD θ d c m) (m' : Fin 5) :
    BWord.bandsFrom (G.tgtBands lab c m') (if (G.kind c).refl then
        openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
        openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') = some (G.srcBands lab c m') ∧
      BWord.evalFrom (aHalf θ) ν (G.tgtBands lab c m') (if (G.kind c).refl then
        openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
        openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') =
        (G.kind c).openW (G.J c) θ (G.glueD θ d c) m' := by
  have hJc : (fun F => ν (lab c F)) = G.J c := funext (hJ c)
  have hc : (if !(G.kind c).inv then ((aHalf θ : ℂˣ) : ℂ) else ((aHalf θ : ℂˣ) : ℂ)⁻¹) =
      crossCoef (G.kind c).inv θ := by
    cases (G.kind c).inv <;> simp [crossCoef]
  cases hr : (G.kind c).refl
  · have hS : ∀ m, BWord.bandsFrom (slotLowBands (lab c) m) (G.glueBandD lab tet d c m) =
        some (slotUpBands (lab c) m) := fun m => by simpa [srcBands, tgtBands, hr] using (ih m).1
    have hD : (fun m => BWord.evalFrom (aHalf θ) ν (slotLowBands (lab c) m) (G.glueBandD lab tet d c m)) =
        G.glueD θ d c := funext fun m => by simpa [srcBands, hr] using (ih m).2
    simp only [tgtBands, srcBands, hr, Bool.false_eq_true, ↓reduceIte, NodeKind.openW]
    refine ⟨bandsFrom_openWordQ _ _ _ hS m', ?_⟩
    rw [evalFrom_openWordQ _ _ _ _ _ hS m', hJc, hc, hD]
  · have hS : ∀ m, BWord.bandsFrom (slotUpBands (lab c) m) (G.glueBandD lab tet d c m) =
        some (slotLowBands (lab c) m) := fun m => by simpa [srcBands, tgtBands, hr] using (ih m).1
    have hD : (fun m => BWord.evalFrom (aHalf θ) ν (slotUpBands (lab c) m) (G.glueBandD lab tet d c m)) =
        G.glueD θ d c := funext fun m => by simpa [srcBands, hr] using (ih m).2
    simp only [tgtBands, srcBands, hr, ↓reduceIte, NodeKind.openW]
    refine ⟨bandsFrom_openWordR _ _ _ hS m', ?_⟩
    rw [evalFrom_openWordR _ _ _ _ _ hS m', hJc, hc, hD]

set_option maxHeartbeats 800000 in
/-- **The slot words of the glued tree as band words**: from the start legs of every slot, `glueBandD` runs to its end
legs and evaluates to `glueD`, when the triangle and tetrahedron labels have the colours of the nodes and the legs of
every glued slot meet. -/
theorem glueBandD_spec (θ : ℝ) (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (hI : ∀ n m, ν (tet n m) = G.I n m)
    (hA : G.LegsAligned lab) : ∀ d n m,
    BWord.bandsFrom (G.srcBands lab n m) (G.glueBandD lab tet d n m) = some (G.tgtBands lab n m) ∧
      BWord.evalFrom (aHalf θ) ν (G.srcBands lab n m) (G.glueBandD lab tet d n m) = G.glueD θ d n m := by
  intro d
  induction d with
  | zero => intro n m; exact dumbW_spec θ ν hJ hI n m
  | succ d ih =>
    intro n m
    cases hk : G.kid n m with
    | none =>
      have h := dumbW_spec (tet := tet) θ ν hJ hI n m
      simp only [glueBandD, hk, glueD]
      exact h
    | some x =>
      obtain ⟨c, m', xl, xu⟩ := x
      obtain ⟨hal, hau⟩ := hA n m c m' xl xu hk
      obtain ⟨hOb, hOe⟩ := openSpec (tet := tet) θ ν hJ d c (ih c) m'
      obtain ⟨s₁, s₂, hs, hs₁, hs₂⟩ := srcBands_spec ν hJ n m
      obtain ⟨t₁, t₂, ht, ht₁, ht₂⟩ := tgtBands_spec ν hJ n m
      obtain ⟨p₁, p₂, hp, hp₁, hp₂⟩ := srcBands_spec ν hJ c m'
      rw [hs] at hal ⊢
      rw [hp] at hau hOb
      simp only [glueBandD, hk]
      have bC : BWord.bandsFrom [s₁, s₂] (legXW xl true ++ [.jw 0, .jw 1]) = some (G.tgtBands lab c m') := by
        rw [BWord.bandsFrom_append, bandsFrom_jwPair, Option.bind_some, bandsFrom_legXW, hal]
      have bO : BWord.bandsFrom [s₁, s₂] ((if (G.kind c).refl then
          openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
          openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') ++
            (legXW xl true ++ [.jw 0, .jw 1])) = some [p₁, p₂] := by
        rw [BWord.bandsFrom_append, bC, Option.bind_some, hOb]
      have bB : BWord.bandsFrom [s₁, s₂] (legXW xu false ++ ((if (G.kind c).refl then
          openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
          openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') ++
            (legXW xl true ++ [.jw 0, .jw 1]))) = some (G.tgtBands lab n m) := by
        rw [BWord.bandsFrom_append, bO, Option.bind_some, bandsFrom_legXW, hau]
      refine ⟨?_, ?_⟩
      · rw [BWord.bandsFrom_append, bB, Option.bind_some, ht, bandsFrom_jwPair]
      · rw [BWord.evalFrom_append _ _ _ bB, BWord.evalFrom_append _ _ _ bO, BWord.evalFrom_append _ _ _ bC,
          BWord.evalFrom_append _ _ _ (bandsFrom_jwPair s₁ s₂), ht, evalFrom_jwPair, evalFrom_legXW, hOe,
          evalFrom_legXW, evalFrom_jwPair, glueD_succ_of_kid G θ d hk, glueX, legCross, legCross, ← hs₁, ← hs₂,
          ← ht₁, ← ht₂, ← hp₁, ← hp₂, aHalf_sq, eA_aHalf]
        simp only [crossCoef, Bool.false_eq_true, ↓reduceIte, Units.val_inv_eq_inv_val, mul_assoc]

end GlueTree

end glueTreeBand

namespace GlueTree

variable {L : Type*} [Inhabited L] {N : ℕ} {G : GlueTree N} {lab : Fin N → Finset (Fin 5) → L}
  {tet : Fin N → Fin 5 → L}

/-- **The glued word of a tree is the value of a band word**: `glueBand` evaluates to `glueWord`, when the triangle and
tetrahedron labels have the colours of the nodes and the legs of every glued slot meet. -/
theorem eval_glueBand (θ : ℝ) (ν : L → ℕ) (hJ : ∀ n F, ν (lab n F) = G.J n F) (hI : ∀ n m, ν (tet n m) = G.I n m)
    (hA : G.LegsAligned lab) (d : ℕ) (root : Fin N) :
    BWord.eval (aHalf θ) ν (G.glueBand lab tet d root) = G.glueWord θ d root := by
  have hs := glueBandD_spec θ ν hJ hI hA d root
  have hJr : (fun F => ν (lab root F)) = G.J root := funext (hJ root)
  have hc : (if !(G.kind root).inv then ((aHalf θ : ℂˣ) : ℂ) else ((aHalf θ : ℂˣ) : ℂ)⁻¹) =
      crossCoef (G.kind root).inv θ := by
    cases (G.kind root).inv <;> simp [crossCoef]
  unfold glueBand glueWord NodeKind.word
  cases hr : (G.kind root).refl
  · have hS : ∀ m, BWord.bandsFrom (slotLowBands (lab root) m) (G.glueBandD lab tet d root m) =
        some (slotUpBands (lab root) m) := fun m => by simpa [srcBands, tgtBands, hr] using (hs m).1
    have hD : (fun m => BWord.evalFrom (aHalf θ) ν (slotLowBands (lab root) m) (G.glueBandD lab tet d root m)) =
        G.glueD θ d root := funext fun m => by simpa [srcBands, hr] using (hs m).2
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_net15jBandQ _ _ _ _ _ hS, hJr, hc, hD, aHalf_sq]
  · have hS : ∀ m, BWord.bandsFrom (slotUpBands (lab root) m) (G.glueBandD lab tet d root m) =
        some (slotLowBands (lab root) m) := fun m => by simpa [srcBands, tgtBands, hr] using (hs m).1
    have hD : (fun m => BWord.evalFrom (aHalf θ) ν (slotUpBands (lab root) m) (G.glueBandD lab tet d root m)) =
        G.glueD θ d root := funext fun m => by simpa [srcBands, hr] using (hs m).2
    simp only [↓reduceIte]
    rw [eval_net15jBandR _ _ _ _ _ hS, hJr, hc, hD, aHalf_sq]

end GlueTree

section starBand

variable {V : Type*} [LinearOrder V]

/-- The triangles of the node of a 4-simplex `s` as faces of the complex: the face `F` of the reversed local colouring
is the image of `F` under the reversed sorted vertices of `s`. -/
def faceLab (s : Finset V) (h : #s = 5) (F : Finset (Fin 5)) : Finset V :=
  (F.map Fin.revPerm.toEmbedding).map (s.orderEmbOfFin h).toEmbedding

/-- **The triangle labels have the colours of the node** (the condition `J n F = col (faceLab n F)`). -/
lemma col_faceLab (col : Finset V → ℕ) (s : Finset V) (h : #s = 5) (F : Finset (Fin 5)) :
    col (faceLab s h F) = revJ (vertJ col s h) F := rfl

/-- The lower legs of a slot as faces: those opposite the second and the fourth vertex of its tetrahedron, swapped for
`m` odd (the face form of `slotLow_vert`). -/
theorem slotLowBands_faceLab (s : Finset V) (h : #s = 5) (m : Fin 5) :
    slotLowBands (faceLab s h) m = if (m : ℕ) % 2 = 1 then [tetFace s h m 3, tetFace s h m 1]
      else [tetFace s h m 1, tetFace s h m 3] := by
  unfold tetFace faceLab
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;>
    exact congrArg (fun F : Finset (Fin 5) => F.map (s.orderEmbOfFin h).toEmbedding) (by decide)

/-- The upper legs of a slot as faces: those opposite the first and the third vertex of its tetrahedron, swapped for
`m` odd (the face form of `slotUp_vert`). -/
theorem slotUpBands_faceLab (s : Finset V) (h : #s = 5) (m : Fin 5) :
    slotUpBands (faceLab s h) m = if (m : ℕ) % 2 = 1 then [tetFace s h m 2, tetFace s h m 0]
      else [tetFace s h m 0, tetFace s h m 2] := by
  unfold tetFace faceLab
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;>
    exact congrArg (fun F : Finset (Fin 5) => F.map (s.orderEmbOfFin h).toEmbedding) (by decide)

/-- A face of a slot is a face of its tetrahedron `t`, named by the order of the vertices of `t` alone. -/
lemma tetFace_of_slotTet {s : Finset V} (h : #s = 5) {m : Fin 5} {t : Finset V} (ht : #t = 4)
    (htm : slotTet s h m = t) (j : Fin 4) : tetFace s h m j = t.erase (t.orderEmbOfFin ht j) := by
  subst htm; exact tetFace_eq s h m j

variable {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5) (col : Finset V → ℕ) (o : Finset V → ℤ)

namespace StarTree

/-- The crossings of a glued slot of the star tree: both legs are crossed exactly when the two slot indices differ in
parity. -/
lemma toGlue_kid_cross {n : Fin #S} {m : Fin 5} {c : Fin #S} {m' : Fin 5} {xl xu : Bool}
    (hk : (T.toGlue hS col o).kid n m = some (c, m', xl, xu)) :
    xl = decide ((m : ℕ) % 2 ≠ (m' : ℕ) % 2) ∧ xu = decide ((m : ℕ) % 2 ≠ (m' : ℕ) % 2) := by
  simp only [toGlue] at hk
  split_ifs at hk with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
  exact ⟨rfl, rfl⟩

/-- The triangle labels of the star tree: the faces of the complex. -/
noncomputable def faceLabs (n : Fin #S) : Finset (Fin 5) → Finset V := faceLab (starNode S n) (hS _ (starNode_mem S n))

/-- The tetrahedron labels of the star tree: the tetrahedra of the complex. -/
noncomputable def tetLabs (n : Fin #S) (m : Fin 5) : Finset V := slotTet (starNode S n) (hS _ (starNode_mem S n)) m

set_option maxHeartbeats 800000 in
/-- **The legs of the glued star tree meet face by face**: a child is glued through the tetrahedron it shares with its
parent, and both name the legs by the order of the vertices of that tetrahedron, crossed when the slot parities differ.
-/
theorem toGlue_legsAligned : (T.toGlue hS col o).LegsAligned (faceLabs hS) := by
  intro n m c m' xl xu hk
  obtain ⟨hxl, hxu⟩ := T.toGlue_kid_cross hS col o hk
  obtain ⟨⟨hcr, hcp, -⟩, htet⟩ := T.toGlue_kid hS col o hk
  have hd : T.depth (starNode S c) = T.depth (starNode S n) + 1 := by
    rw [T.depth_of_ne_root (starNode_mem S c) hcr, hcp]
  set t := slotTet (starNode S n) (hS _ (starNode_mem S n)) m with htdef
  have ht : #t = 4 := card_slotTet _ _ m
  have fn := tetFace_of_slotTet (hS _ (starNode_mem S n)) ht htdef.symm
  have fc := tetFace_of_slotTet (hS _ (starNode_mem S c)) ht htet
  subst hxl hxu
  simp only [GlueTree.srcBands, GlueTree.tgtBands, faceLabs, slotLowBands_faceLab, slotUpBands_faceLab, fn, fc]
  simp only [toGlue, hd]
  rcases Nat.mod_two_eq_zero_or_one (m : ℕ) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (m' : ℕ) with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one (T.depth (starNode S n)) with h3 | h3 <;>
    simp [h1, h2, h3, Nat.add_mod]

/-- **The glued word of an edge star is the value of a band word** whose bands are the faces and the tetrahedra of
the complex, coloured by `col`. -/
theorem eval_glueBand_toGlue (θ : ℝ) (d : ℕ) (root : Fin #S) :
    BWord.eval (aHalf θ) col ((T.toGlue hS col o).glueBand (faceLabs hS) (tetLabs hS) d root) =
      (T.toGlue hS col o).glueWord θ d root :=
  GlueTree.eval_glueBand θ col (fun _ _ => rfl) (fun _ _ => rfl) (T.toGlue_legsAligned hS col o) d root

end StarTree

end starBand

section bandTests

/-- **The sense of the crossings of a node** (plain or reflected): the band crossing of sense `!inv` carries the
coefficient `crossCoef inv` of the node, so the mirror image is not inverted twice. -/
lemma crossSense_eq (inv : Bool) (θ : ℝ) :
    (if !inv then ((aHalf θ : ℂˣ) : ℂ) else ((aHalf θ : ℂˣ) : ℂ)⁻¹) = crossCoef inv θ := by
  cases inv <;> simp [crossCoef]

/-- Wrong-sense control: at `θ = 1` the two senses give different crossing coefficients, so a band word with the
crossings of the opposite sense is the word of the mirror node, not of the node. -/
lemma crossCoef_false_ne_true : crossCoef false 1 ≠ crossCoef true 1 := by
  intro h
  simp only [crossCoef, Bool.false_eq_true, ↓reduceIte, Units.val_inv_eq_inv_val] at h
  have h2 : ((aHalf 1 : ℂˣ) : ℂ) ^ 2 = 1 := by
    calc ((aHalf 1 : ℂˣ) : ℂ) ^ 2 = (aHalf 1 : ℂ) * (aHalf 1 : ℂ)⁻¹ := by rw [sq, ← h]
      _ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
  rw [← Units.val_pow_eq_pow_val, aHalf_sq] at h2
  simp only [qE, Units.val_mk0] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have him := congrArg Complex.im hn
  simp at him
  have hπ := Real.pi_gt_three
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

/-- The star of two 4-simplices through the tetrahedron `{0, 1, 2, 3}`. -/
def twoStar : Finset (Finset ℕ) := {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}}

lemma twoStar_card : ∀ s ∈ twoStar, #s = 5 := by decide

/-- The tree on the star of two 4-simplices: the second is the child of the first. -/
def twoStarTree : StarTree twoStar where
  root := {0, 1, 2, 3, 4}
  parent := fun _ => {0, 1, 2, 3, 4}
  rank := fun s => if s = {0, 1, 2, 3, 4} then 0 else 1
  root_mem := by decide
  parent_mem := fun _ _ _ => by decide
  parent_tet := by decide
  rank_lt := by decide

lemma twoStar_pm : ∀ t : Finset ℕ, ∀ a ∈ twoStar, ∀ b ∈ twoStar, ∀ c ∈ twoStar, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
    a = b ∨ a = c ∨ b = c := by
  intro t a ha b hb c hc _ _ _ _
  simp only [twoStar, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- A colouring with a zero colour: the faces through the vertex `5` have colour `0`. -/
def twoStarCol (F : Finset ℕ) : ℕ := if 5 ∈ F then 0 else 2

/-- **Non-vacuity, with a zero colour**: on the star of two 4-simplices, coloured with a zero colour, a slot of the
root is glued (to the explicit child), and the glued word is the value of its band word. -/
theorem twoStar_glueBand :
    twoStarCol {0, 1, 5} = 0 ∧
    ∃ n m c m' x, (twoStarTree.toGlue twoStar_card twoStarCol (fun _ => 1)).kid n m = some (c, m', x, x) ∧
      ∀ θ d, BWord.eval (aHalf θ) twoStarCol ((twoStarTree.toGlue twoStar_card twoStarCol (fun _ => 1)).glueBand
          (StarTree.faceLabs twoStar_card) (StarTree.tetLabs twoStar_card) d n) =
        (twoStarTree.toGlue twoStar_card twoStarCol (fun _ => 1)).glueWord θ d n := by
  refine ⟨by decide, ?_⟩
  obtain ⟨c, hc⟩ := exists_starNode (S := twoStar) (s := {0, 1, 2, 3, 5}) (by decide)
  have hcr : starNode twoStar c ≠ twoStarTree.root := by rw [hc]; decide
  exact ⟨_, _, c, _, _, twoStarTree.kid_parent twoStar_card twoStarCol _ twoStar_pm hcr,
    fun θ d => twoStarTree.eval_glueBand_toGlue twoStar_card twoStarCol _ θ d _⟩

end bandTests

end Lightlike.TV
