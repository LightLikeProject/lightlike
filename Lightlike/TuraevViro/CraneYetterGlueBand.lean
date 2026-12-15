import Mathlib
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandRelabel
import Lightlike.Diagram.BandFarComm
import Lightlike.TuraevViro.CraneYetterStarTree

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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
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
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalQ, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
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
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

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
    simp only [net15jPreOpQ, net15jPre, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpQ, net15jSuf, slotIdx, net15jShape, Blk15.evalQ, slotPos, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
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
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, Blk15.evalR, slotPos, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape, Blk15.evalR, slotPos, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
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
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, Blk15.evalR, slotPos, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape, Blk15.evalR, slotPos, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    Blk15.upW, slotLow, slotUp, bandStrands] <;> omega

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
    simp only [net15jPreOpR, net15jSuf, slotIdx, net15jShape, Blk15.evalR, slotPos, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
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
    simp only [net15jSufOpR, net15jPre, slotIdx, net15jShape, Blk15.evalR, slotPos, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, bandStrands, hE, mul_assoc,
      Blk15.evalR, slotPos]
    all_goals (try simp only [two_mul, add_assoc])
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

end Lightlike.TV
