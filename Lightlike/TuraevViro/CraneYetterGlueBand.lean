import Mathlib
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandRelabel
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

end Lightlike.TV
