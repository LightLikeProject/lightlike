import Lightlike.Diagram.LongCompleteness
import Lightlike.TuraevViro.CraneYetterGlueBand

/-!
# The concrete words of the 2-4 move at `0123` (data; QU2 case 0123, steps 3 to 6)

The glued band word of the star of `45` (`word45c`), the six stops of the three joins (`J1`, `J2`, `J3`, two steps each:
the cut `T`, `B` of the walked word at the stop `[V p x y, W p e₀]`), the word `J3` leaves, the word without its loop
(`finalWord`) and the glued band word of the before side (`wordBeforeC`). All are literal lists of generators over the
labels of the complex (`Lab = Finset (Fin 6)`: triangles and tetrahedra).

* `word45c` is `GlueTree.glueBand` of the table tree `tab45` (`word45c_eq_tab`, by `decide`): the table tree is the
  kind and kid data of `StarTree.toGlue` for `tree45` at the orientation `o33 (-1)` (the 4-simplex omitting `v` has
  `inv = (o33 (-1) ≠ 1)`, reflected at odd depth), the labels `faceLab`, `slotTet` of the sorted vertices. That
  `toGlue` has this data is a statement of the joins, not in this module.
* The crossing senses of the templates are those of the kinds of the nodes (`d = !(kind n).inv`): the root `12345` and the
  child `01345` have orientation `-1` at `o33 (-1)`, so their `net15j` crossings are inverse (`X _ false`); the other two
  children have direct ones. (A transcription with every template crossing direct differs from `word45c` in exactly the
  four generators `X 3 false, X 2 false` of the root and `X 3 false, X 4 false` of the child `01345`, at the indices
  `117, 118, 158, 159` of the list.)
* The stops are the vertex walk of the mirror-match harness (the walk rules of `WalkRule` and the box moves), run on
  `word45c`; the stop cut `stop = T ++ [V p x y, W p e₀] ++ B` is the definition, the joined word is
  `T ++ [jw p, jw (p + 1)] ++ B` (matched) or with `X p d` (reversed). The input of each step is the joined word of the
  step before (`chainIn`).
* The static facts of a stop (the run is fresh, `B` delivers the legs, the joined word is closed) are decided here
  (`StepData.Static`, `stepJ1a_static`, ...); what depends on the colouring is not in this file.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The labels of the glued words: the triangles and the tetrahedra of the complex. -/
abbrev Lab := Finset (Fin 6)

/-! ### The labels -/

/-- The face `012`. -/
def l012 : Lab := {0, 1, 2}

/-- The face `013`. -/
def l013 : Lab := {0, 1, 3}

/-- The face `014`. -/
def l014 : Lab := {0, 1, 4}

/-- The face `015`. -/
def l015 : Lab := {0, 1, 5}

/-- The face `023`. -/
def l023 : Lab := {0, 2, 3}

/-- The face `024`. -/
def l024 : Lab := {0, 2, 4}

/-- The face `025`. -/
def l025 : Lab := {0, 2, 5}

/-- The face `034`. -/
def l034 : Lab := {0, 3, 4}

/-- The face `035`. -/
def l035 : Lab := {0, 3, 5}

/-- The face `045`. -/
def l045 : Lab := {0, 4, 5}

/-- The face `123`. -/
def l123 : Lab := {1, 2, 3}

/-- The face `124`. -/
def l124 : Lab := {1, 2, 4}

/-- The face `125`. -/
def l125 : Lab := {1, 2, 5}

/-- The face `134`. -/
def l134 : Lab := {1, 3, 4}

/-- The face `135`. -/
def l135 : Lab := {1, 3, 5}

/-- The face `145`. -/
def l145 : Lab := {1, 4, 5}

/-- The face `234`. -/
def l234 : Lab := {2, 3, 4}

/-- The face `235`. -/
def l235 : Lab := {2, 3, 5}

/-- The face `245`. -/
def l245 : Lab := {2, 4, 5}

/-- The face `345`. -/
def l345 : Lab := {3, 4, 5}

/-- The face `0124`. -/
def l0124 : Lab := {0, 1, 2, 4}

/-- The face `0125`. -/
def l0125 : Lab := {0, 1, 2, 5}

/-- The face `0134`. -/
def l0134 : Lab := {0, 1, 3, 4}

/-- The face `0135`. -/
def l0135 : Lab := {0, 1, 3, 5}

/-- The face `0145`. -/
def l0145 : Lab := {0, 1, 4, 5}

/-- The face `0234`. -/
def l0234 : Lab := {0, 2, 3, 4}

/-- The face `0235`. -/
def l0235 : Lab := {0, 2, 3, 5}

/-- The face `0245`. -/
def l0245 : Lab := {0, 2, 4, 5}

/-- The face `0345`. -/
def l0345 : Lab := {0, 3, 4, 5}

/-- The face `1234`. -/
def l1234 : Lab := {1, 2, 3, 4}

/-- The face `1235`. -/
def l1235 : Lab := {1, 2, 3, 5}

/-! ### The words -/

/-- Piece 1 of 4 of the glued band word of the star of `45` (`word45c`). -/
def word45c_0 : BWord Lab :=
  [
  .cap 0, .cap 2, .cap 1, .cap 2, .jw 5,
  .jw 6, .cap 7, .cap 8, .cap 9, .cap 10,
  .cap 11, .X 6 true, .X 7 true, .X 8 true, .X 9 true,
  .X 10 true, .X 5 true, .X 6 true, .X 7 true, .X 8 true,
  .X 9 true, .cap 12, .cup 7 l025, .cup 6 l245, .cup 7 l235,
  .cup 5 l345, .cap 5, .cap 6, .cap 8, .cap 7,
  .V 6 l034 l045, .W 6 l0345, .V 9 l034 l023, .W 9 l0234, .V 11 l023 l035,
  .W 11 l0235, .cup 5 l035, .X 7 true, .X 8 true, .cap 9,
  .V 6 l045 l024, .W 6 l0245, .cup 12 l235, .X 9 false, .X 8 false,
  .X 7 false, .X 6 false, .X 5 false, .X 10 false, .X 9 false,
  .X 8 false, .X 7 false, .X 6 false, .cup 11 l245, .cup 10 l025,
  .cup 9 l025, .cup 8 l245, .cup 7 l345, .jw 5, .jw 6]

/-- Piece 2 of 4 of the glued band word of the star of `45` (`word45c`). -/
def word45c_1 : BWord Lab :=
  [
  .jw 1, .jw 2, .cap 3, .cap 4, .cap 5,
  .cap 6, .cap 7, .X 2 true, .X 3 true, .X 4 true,
  .X 5 true, .X 6 true, .X 1 true, .X 2 true, .X 3 true,
  .X 4 true, .X 5 true, .cap 8, .cup 3 l015, .cup 2 l145,
  .cup 3 l125, .cup 1 l245, .cap 1, .cap 2, .cap 4,
  .cap 3, .V 2 l024 l045, .W 2 l0245, .V 5 l024 l012, .W 5 l0124,
  .V 7 l012 l025, .W 7 l0125, .cup 1 l025, .X 3 true, .X 4 true,
  .cap 5, .V 2 l045 l014, .W 2 l0145, .cup 8 l125, .X 5 false,
  .X 4 false, .X 3 false, .X 2 false, .X 1 false, .X 6 false,
  .X 5 false, .X 4 false, .X 3 false, .X 2 false, .cup 7 l145,
  .cup 6 l015, .cup 5 l015, .cup 4 l145, .cup 3 l245, .jw 1,
  .jw 2, .cup 4 l245, .X 3 false, .X 2 false, .cap 0]

/-- Piece 3 of 4 of the glued band word of the star of `45` (`word45c`). -/
def word45c_2 : BWord Lab :=
  [
  .V 6 l125 l235, .W 6 l1235, .V 4 l234 l124, .W 4 l1234, .jw 1,
  .jw 2, .X 1 false, .cap 3, .cap 4, .cap 5,
  .cap 6, .cap 7, .X 2 true, .X 3 true, .X 4 true,
  .X 5 true, .X 6 true, .X 1 true, .X 2 true, .X 3 true,
  .X 4 true, .X 5 true, .cap 8, .cup 3 l015, .cup 2 l145,
  .cup 3 l135, .cup 1 l345, .cap 1, .cap 2, .cap 4,
  .cap 3, .V 2 l034 l045, .W 2 l0345, .V 5 l034 l013, .W 5 l0134,
  .V 7 l013 l035, .W 7 l0135, .cup 1 l035, .X 3 false, .X 4 false,
  .cap 5, .V 2 l045 l014, .W 2 l0145, .cup 8 l135, .X 5 false,
  .X 4 false, .X 3 false, .X 2 false, .X 1 false, .X 6 false,
  .X 5 false, .X 4 false, .X 3 false, .X 2 false, .cup 7 l145,
  .cup 6 l015, .cup 5 l015, .cup 4 l145, .cup 3 l345, .X 1 true]

/-- Piece 4 of 4 of the glued band word of the star of `45` (`word45c`). -/
def word45c_3 : BWord Lab :=
  [
  .jw 1, .jw 2, .cup 2 l145, .cup 3 l123, .cup 1 l134,
  .cup 0 l135]

/-- The glued band word of the star of `45`: `glueBand` of the table tree `tab45`, the data of `tree45.toGlue` at `o33 (-1)` (186 generators, in pieces `word45c_0`, ...). -/
def word45c : BWord Lab := word45c_0 ++ word45c_1 ++ word45c_2 ++ word45c_3

/-- Piece 1 of 2 of the glued band word of the before side (`wordBeforeC`). -/
def wordBeforeC_0 : BWord Lab :=
  [
  .cap 0, .cap 2, .cap 1, .cap 2, .V 5 l234 l124,
  .W 5 l1234, .V 1 l134 l014, .W 1 l0134, .cup 4 l134, .X 3 false,
  .X 2 false, .cap 0, .V 6 l014 l124, .W 6 l0124, .jw 4,
  .jw 5, .cap 6, .cap 7, .cap 8, .cap 9,
  .X 5 true, .X 6 true, .X 7 true, .X 8 true, .X 4 true,
  .X 5 true, .X 6 true, .X 7 true, .cap 10, .cap 11,
  .V 10 l012 l025, .W 10 l0125, .cup 4 l025, .X 6 true, .X 7 true,
  .cap 8, .V 5 l035 l013, .W 5 l0135, .V 9 l135 l123, .W 9 l1235,
  .cup 6 l015, .cup 5 l135, .cup 6 l125, .cup 4 l235, .cap 4,
  .cap 5, .cap 7, .cap 6, .V 5 l023 l035, .W 5 l0235,
  .cup 11 l025, .cup 10 l012, .X 7 false, .X 6 false, .X 5 false,
  .X 4 false, .X 8 false, .X 7 false, .X 6 false, .X 5 false]

/-- Piece 2 of 2 of the glued band word of the before side (`wordBeforeC`). -/
def wordBeforeC_1 : BWord Lab :=
  [
  .cup 9 l035, .cup 8 l235, .cup 7 l025, .cup 6 l025, .jw 4,
  .jw 5, .V 1 l024 l234, .W 1 l0234, .cup 2 l034, .cup 3 l012,
  .cup 1 l023, .cup 0 l024]

/-- The glued band word of the before side (the star of `0123`): `glueBand` of the table tree `tabBefore` (72 generators, in pieces `wordBeforeC_0`, ...). -/
def wordBeforeC : BWord Lab := wordBeforeC_0 ++ wordBeforeC_1

/-- Piece 1 of 3 of the walked word of step `J1a` before its stop (`stepJ1a_T`). -/
def stepJ1a_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 4, .cap 2, .cap 3,
  .jw 8, .cap 9, .cap 10, .cap 11, .cap 12,
  .cap 13, .cap 14, .X 8 true, .X 9 true, .X 10 true,
  .X 11 true, .X 12 true, .X 13 true, .X 7 true, .X 6 true,
  .X 8 true, .X 7 true, .X 9 true, .X 8 true, .X 10 true,
  .X 9 true, .X 11 true, .X 10 true, .X 12 true, .X 11 true,
  .cap 15, .cup 9 l025, .cup 8 l245, .cup 10 l235, .cup 7 l0345,
  .cup 6 l035, .cap 6, .cap 7, .cap 9, .cap 8,
  .V 7 l034 l045, .cap 7, .V 11 l034 l023, .W 11 l0234, .V 13 l023 l035,
  .W 13 l0235, .cup 6 l035, .X 9 true, .X 10 true, .cap 11,
  .V 8 l045 l024, .W 8 l0245, .cup 14 l235, .X 11 false, .X 10 false,
  .X 9 false, .X 8 false, .X 7 false, .X 6 false, .X 12 false]

/-- Piece 2 of 3 of the walked word of step `J1a` before its stop (`stepJ1a_T`). -/
def stepJ1a_T_1 : BWord Lab :=
  [
  .X 11 false, .X 10 false, .X 9 false, .X 8 false, .X 7 false,
  .cup 13 l245, .cup 12 l025, .cup 11 l025, .cup 10 l245, .cup 9 l0345,
  .cup 8 l035, .jw 6, .jw 7, .jw 2, .jw 3,
  .cap 4, .cap 5, .cap 6, .cap 7, .cap 8,
  .X 3 true, .X 4 true, .X 5 true, .X 6 true, .X 7 true,
  .X 2 true, .X 3 true, .X 4 true, .X 5 true, .X 6 true,
  .cap 9, .cup 4 l015, .cup 3 l145, .cup 4 l125, .cup 2 l245,
  .cap 2, .cap 3, .cap 5, .cap 4, .V 3 l024 l045,
  .W 3 l0245, .V 6 l024 l012, .W 6 l0124, .V 8 l012 l025, .W 8 l0125,
  .cup 2 l025, .X 4 true, .X 5 true, .cap 6, .V 3 l045 l014,
  .W 3 l0145, .cup 9 l125, .X 6 false, .X 5 false, .X 4 false,
  .X 3 false, .X 2 false, .X 7 false, .X 6 false, .X 5 false]

/-- Piece 3 of 3 of the walked word of step `J1a` before its stop (`stepJ1a_T`). -/
def stepJ1a_T_2 : BWord Lab :=
  [
  .X 4 false, .X 3 false, .cup 8 l145, .cup 7 l015, .cup 6 l015,
  .cup 5 l145, .cup 4 l245, .jw 2, .jw 3, .cup 5 l245,
  .X 4 false, .X 3 false, .cap 0, .V 7 l125 l235, .W 7 l1235,
  .V 5 l234 l124, .W 5 l1234, .jw 1, .X 1 false, .X 2 false,
  .cap 4, .cap 5, .cap 6, .cap 7, .cap 8,
  .cap 9, .X 3 true, .X 4 true, .X 5 true, .X 6 true,
  .X 7 true, .X 8 true, .X 2 true, .X 3 true, .X 1 true,
  .X 2 true, .X 4 true, .X 3 true, .X 5 true, .X 4 true,
  .X 6 true, .X 5 true, .X 7 true, .X 6 true, .cap 10,
  .cup 4 l015, .cup 3 l145, .cup 5 l135, .cup 2 l035, .cup 1 l0345,
  .cap 1, .cap 2, .cap 4, .cap 3, .V 2 l034 l045,
  .cap 2]

/-- The cut `T` of the stop of `J1.1` (the part of the walked word above the stop) (176 generators, in pieces `stepJ1a_T_0`, ...). -/
def stepJ1a_T : BWord Lab := stepJ1a_T_0 ++ stepJ1a_T_1 ++ stepJ1a_T_2

/-- The cut `B` of the stop of `J1.1` (the part of the walked word below the stop) (36 generators). -/
def stepJ1a_B : BWord Lab :=
  [
  .V 6 l034 l013, .W 6 l0134, .V 8 l013 l035, .W 8 l0135, .cup 1 l035,
  .X 4 false, .X 5 false, .cap 6, .V 3 l045 l014, .W 3 l0145,
  .cup 9 l135, .X 6 false, .X 5 false, .X 4 false, .X 3 false,
  .X 2 false, .X 1 false, .X 7 false, .X 6 false, .X 5 false,
  .X 4 false, .X 3 false, .X 2 false, .cup 8 l145, .cup 7 l015,
  .cup 6 l015, .cup 5 l145, .cup 4 l035, .cup 3 l0345, .X 1 true,
  .jw 1, .jw 2, .cup 2 l145, .cup 3 l123, .cup 1 l134,
  .cup 0 l135]

/-- Piece 1 of 4 of the walked word of step `J1b` before its stop (`stepJ1b_T`). -/
def stepJ1b_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 2, .cap 6, .cap 3,
  .cap 4, .jw 10, .cap 11, .cap 12, .cap 13,
  .cap 14, .cap 15, .cap 16, .cap 17, .X 10 true,
  .X 11 true, .X 12 true, .X 13 true, .X 14 true, .X 15 true,
  .X 16 true, .X 9 true, .X 8 true, .X 7 true, .X 10 true,
  .X 11 true, .X 9 true, .X 8 true, .X 10 true, .X 9 true,
  .X 12 true, .X 11 true, .X 10 true, .X 13 true, .X 12 true,
  .X 11 true, .X 14 true, .X 13 true, .X 12 true, .X 15 true,
  .X 14 true, .X 13 true, .cap 18, .cup 11 l025, .cup 10 l245,
  .cup 13 l235, .cup 9 l045, .cup 8 l034, .cup 7 l035, .cap 7,
  .cap 8, .cap 10, .cap 9, .cap 8, .V 13 l034 l023,
  .W 13 l0234, .V 15 l023 l035, .W 15 l0235, .cup 7 l035, .X 11 true]

/-- Piece 2 of 4 of the walked word of step `J1b` before its stop (`stepJ1b_T`). -/
def stepJ1b_T_1 : BWord Lab :=
  [
  .X 12 true, .cap 13, .V 10 l045 l024, .W 10 l0245, .cup 16 l235,
  .X 13 false, .X 12 false, .X 11 false, .X 10 false, .X 9 false,
  .X 8 false, .X 7 false, .X 14 false, .X 13 false, .X 12 false,
  .X 11 false, .X 10 false, .X 9 false, .X 8 false, .cup 15 l245,
  .cup 14 l025, .cup 13 l025, .cup 12 l245, .cup 11 l045, .cup 10 l034,
  .cup 9 l035, .jw 7, .jw 8, .jw 3, .jw 4,
  .cap 5, .cap 6, .cap 7, .cap 8, .cap 9,
  .X 4 true, .X 5 true, .X 6 true, .X 7 true, .X 8 true,
  .X 3 true, .X 4 true, .X 5 true, .X 6 true, .X 7 true,
  .cap 10, .cup 5 l015, .cup 4 l145, .cup 5 l125, .cup 3 l245,
  .cap 3, .cap 4, .cap 6, .cap 5, .V 4 l024 l045,
  .W 4 l0245, .V 7 l024 l012, .W 7 l0124, .V 9 l012 l025, .W 9 l0125]

/-- Piece 3 of 4 of the walked word of step `J1b` before its stop (`stepJ1b_T`). -/
def stepJ1b_T_2 : BWord Lab :=
  [
  .cup 3 l025, .X 5 true, .X 6 true, .cap 7, .V 4 l045 l014,
  .W 4 l0145, .cup 10 l125, .X 7 false, .X 6 false, .X 5 false,
  .X 4 false, .X 3 false, .X 8 false, .X 7 false, .X 6 false,
  .X 5 false, .X 4 false, .cup 9 l145, .cup 8 l015, .cup 7 l015,
  .cup 6 l145, .cup 5 l245, .jw 3, .jw 4, .cup 6 l245,
  .X 5 false, .X 4 false, .cap 0, .V 8 l125 l235, .W 8 l1235,
  .V 6 l234 l124, .W 6 l1234, .jw 1, .X 1 false, .X 2 false,
  .X 3 false, .cap 5, .cap 6, .cap 7, .cap 8,
  .cap 9, .cap 10, .cap 11, .X 4 true, .X 5 true,
  .X 6 true, .X 7 true, .X 8 true, .X 9 true, .X 10 true,
  .X 3 true, .X 4 true, .X 2 true, .X 3 true, .X 5 true,
  .X 4 true, .X 1 true, .X 2 true, .X 3 true, .X 6 true]

/-- Piece 4 of 4 of the walked word of step `J1b` before its stop (`stepJ1b_T`). -/
def stepJ1b_T_3 : BWord Lab :=
  [
  .X 5 true, .X 4 true, .X 7 true, .X 6 true, .X 5 true,
  .X 8 true, .X 7 true, .X 6 true, .X 9 true, .X 8 true,
  .X 7 true, .cap 12, .cup 5 l015, .cup 4 l145, .cup 7 l135,
  .cup 3 l035, .cup 2 l034, .cup 1 l045, .cap 1, .cap 2,
  .cap 4, .cap 3]

/-- The cut `T` of the stop of `J1.2` (the part of the walked word above the stop) (202 generators, in pieces `stepJ1b_T_0`, ...). -/
def stepJ1b_T : BWord Lab := stepJ1b_T_0 ++ stepJ1b_T_1 ++ stepJ1b_T_2 ++ stepJ1b_T_3

/-- The cut `B` of the stop of `J1.2` (the part of the walked word below the stop) (43 generators). -/
def stepJ1b_B : BWord Lab :=
  [
  .cap 2, .jw 3, .X 3 false, .X 4 false, .V 7 l034 l013,
  .W 7 l0134, .V 9 l013 l035, .W 9 l0135, .cup 1 l035, .X 5 false,
  .X 6 false, .cap 7, .V 4 l045 l014, .W 4 l0145, .cup 10 l135,
  .X 7 false, .X 6 false, .X 5 false, .X 4 false, .X 3 false,
  .X 2 false, .X 1 false, .X 8 false, .X 7 false, .X 6 false,
  .X 5 false, .X 4 false, .X 3 false, .X 2 false, .cup 9 l145,
  .cup 8 l015, .cup 7 l015, .cup 6 l145, .cup 5 l035, .cup 4 l034,
  .cup 3 l045, .X 1 true, .jw 1, .jw 2, .cup 2 l145,
  .cup 3 l123, .cup 1 l134, .cup 0 l135]

/-- Piece 1 of 3 of the walked word of step `J2a` before its stop (`stepJ2a_T`). -/
def stepJ2a_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 2, .cap 6, .cap 3,
  .cap 4, .cap 5, .jw 12, .cap 13, .cap 14,
  .cap 15, .cap 16, .cap 17, .cap 18, .cap 19,
  .cap 20, .cap 21, .X 12 true, .X 13 true, .X 14 true,
  .X 15 true, .X 16 true, .X 17 true, .X 18 true, .X 19 true,
  .X 20 true, .X 11 true, .X 10 true, .X 9 true, .X 12 true,
  .X 13 true, .X 11 true, .X 10 true, .X 12 true, .X 11 true,
  .X 14 true, .X 15 true, .X 13 true, .X 14 true, .X 12 true,
  .X 13 true, .X 16 true, .X 15 true, .X 14 true, .X 17 true,
  .X 16 true, .X 15 true, .X 18 true, .X 19 true, .X 17 true,
  .X 18 true, .X 16 true, .X 17 true, .cap 22, .cup 14 l025,
  .cup 13 l025, .cup 12 l0245, .cup 15 l235, .cup 11 l045, .cup 10 l034]

/-- Piece 2 of 3 of the walked word of step `J2a` before its stop (`stepJ2a_T`). -/
def stepJ2a_T_1 : BWord Lab :=
  [
  .cup 9 l035, .cap 9, .cap 10, .cap 12, .cap 11,
  .cap 10, .V 15 l034 l023, .W 15 l0234, .V 17 l023 l035, .W 17 l0235,
  .cup 9 l035, .X 13 true, .X 14 true, .cap 15, .cap 16,
  .V 12 l045 l024, .cap 13, .cup 21 l235, .X 17 false, .X 18 false,
  .X 16 false, .X 17 false, .X 15 false, .X 16 false, .X 14 false,
  .X 15 false, .X 13 false, .X 14 false, .X 12 false, .X 13 false,
  .X 11 false, .X 12 false, .X 10 false, .X 11 false, .X 9 false,
  .X 10 false, .X 19 false, .X 18 false, .X 17 false, .X 16 false,
  .X 15 false, .X 14 false, .X 13 false, .X 12 false, .X 11 false,
  .cup 20 l0245, .cup 19 l025, .cup 18 l025, .cup 17 l025, .cup 16 l025,
  .cup 15 l0245, .cup 14 l045, .cup 13 l034, .cup 12 l035, .jw 11,
  .jw 5, .cap 6, .cap 7, .cap 8, .cap 9]

/-- Piece 3 of 3 of the walked word of step `J2a` before its stop (`stepJ2a_T`). -/
def stepJ2a_T_2 : BWord Lab :=
  [
  .cap 10, .cap 11, .X 5 true, .X 6 true, .X 7 true,
  .X 8 true, .X 9 true, .X 10 true, .X 4 true, .X 5 true,
  .X 3 true, .X 4 true, .X 6 true, .X 5 true, .X 7 true,
  .X 6 true, .X 8 true, .X 7 true, .X 9 true, .X 8 true,
  .cap 12, .cup 6 l015, .cup 5 l145, .cup 7 l125, .cup 4 l0245,
  .cup 3 l025, .cap 3, .cap 4, .cap 6, .cap 5,
  .V 4 l024 l045, .cap 4]

/-- The cut `T` of the stop of `J2.1` (the part of the walked word above the stop) (152 generators, in pieces `stepJ2a_T_0`, ...). -/
def stepJ2a_T : BWord Lab := stepJ2a_T_0 ++ stepJ2a_T_1 ++ stepJ2a_T_2

/-- Piece 1 of 3 of the walked word of step `J2a` after its stop (`stepJ2a_B`). -/
def stepJ2a_B_0 : BWord Lab :=
  [
  .V 8 l024 l012, .W 8 l0124, .V 10 l012 l025, .W 10 l0125, .cup 3 l025,
  .X 6 true, .X 7 true, .cap 8, .V 5 l045 l014, .W 5 l0145,
  .cup 11 l125, .X 8 false, .X 7 false, .X 6 false, .X 5 false,
  .X 4 false, .X 3 false, .X 9 false, .X 8 false, .X 7 false,
  .X 6 false, .X 5 false, .X 4 false, .cup 10 l145, .cup 9 l015,
  .cup 8 l015, .cup 7 l145, .cup 6 l0245, .cup 5 l025, .jw 3,
  .jw 4, .cup 7 l0245, .cup 6 l025, .X 5 false, .X 4 false,
  .cap 0, .V 8 l125 l235, .W 8 l1235, .V 6 l234 l124, .W 6 l1234,
  .jw 1, .X 1 false, .X 2 false, .X 3 false, .cap 5,
  .cap 6, .cap 7, .cap 8, .cap 9, .cap 10,
  .cap 11, .X 4 true, .X 5 true, .X 6 true, .X 7 true,
  .X 8 true, .X 9 true, .X 10 true, .X 3 true, .X 4 true]

/-- Piece 2 of 3 of the walked word of step `J2a` after its stop (`stepJ2a_B`). -/
def stepJ2a_B_1 : BWord Lab :=
  [
  .X 2 true, .X 3 true, .X 5 true, .X 4 true, .X 1 true,
  .X 2 true, .X 3 true, .X 6 true, .X 5 true, .X 4 true,
  .X 7 true, .X 6 true, .X 5 true, .X 8 true, .X 7 true,
  .X 6 true, .X 9 true, .X 8 true, .X 7 true, .cap 12,
  .cup 5 l015, .cup 4 l145, .cup 7 l135, .cup 3 l035, .cup 2 l034,
  .cup 1 l045, .cap 1, .cap 2, .cap 4, .cap 3,
  .jw 2, .jw 3, .X 2 false, .cap 2, .jw 3,
  .X 3 false, .X 4 false, .V 7 l034 l013, .W 7 l0134, .V 9 l013 l035,
  .W 9 l0135, .cup 1 l035, .X 5 false, .X 6 false, .cap 7,
  .V 4 l045 l014, .W 4 l0145, .cup 10 l135, .X 7 false, .X 6 false,
  .X 5 false, .X 4 false, .X 3 false, .X 2 false, .X 1 false,
  .X 8 false, .X 7 false, .X 6 false, .X 5 false, .X 4 false]

/-- Piece 3 of 3 of the walked word of step `J2a` after its stop (`stepJ2a_B`). -/
def stepJ2a_B_2 : BWord Lab :=
  [
  .X 3 false, .X 2 false, .cup 9 l145, .cup 8 l015, .cup 7 l015,
  .cup 6 l145, .cup 5 l035, .cup 4 l034, .cup 3 l045, .X 1 true,
  .jw 1, .jw 2, .cup 2 l145, .cup 3 l123, .cup 1 l134,
  .cup 0 l135]

/-- The cut `B` of the stop of `J2.1` (the part of the walked word below the stop) (136 generators, in pieces `stepJ2a_B_0`, ...). -/
def stepJ2a_B : BWord Lab := stepJ2a_B_0 ++ stepJ2a_B_1 ++ stepJ2a_B_2

/-- Piece 1 of 4 of the walked word of step `J2b` before its stop (`stepJ2b_T`). -/
def stepJ2b_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 2, .cap 6, .cap 3,
  .cap 4, .cap 5, .cap 6, .jw 14, .cap 15,
  .cap 16, .cap 17, .cap 18, .cap 19, .cap 20,
  .cap 21, .cap 22, .cap 23, .cap 24, .cap 25,
  .X 14 true, .X 15 true, .X 16 true, .X 17 true, .X 18 true,
  .X 19 true, .X 20 true, .X 21 true, .X 22 true, .X 23 true,
  .X 24 true, .X 13 true, .X 12 true, .X 11 true, .X 14 true,
  .X 15 true, .X 13 true, .X 12 true, .X 14 true, .X 13 true,
  .X 16 true, .X 17 true, .X 18 true, .X 15 true, .X 16 true,
  .X 17 true, .X 14 true, .X 15 true, .X 16 true, .X 19 true,
  .X 18 true, .X 17 true, .X 20 true, .X 19 true, .X 18 true,
  .X 21 true, .X 22 true, .X 23 true, .X 20 true, .X 21 true]

/-- Piece 2 of 4 of the walked word of step `J2b` before its stop (`stepJ2b_T`). -/
def stepJ2b_T_1 : BWord Lab :=
  [
  .X 22 true, .X 19 true, .X 20 true, .X 21 true, .cap 26,
  .cup 17 l025, .cup 16 l025, .cup 15 l024, .cup 14 l045, .cup 17 l235,
  .cup 13 l045, .cup 12 l034, .cup 11 l035, .cap 11, .cap 12,
  .cap 14, .cap 13, .cap 12, .V 17 l034 l023, .W 17 l0234,
  .V 19 l023 l035, .W 19 l0235, .cup 11 l035, .X 15 true, .X 16 true,
  .cap 17, .cap 18, .cap 19, .cap 16, .cup 26 l235,
  .X 21 false, .X 22 false, .X 20 false, .X 21 false, .X 23 false,
  .X 22 false, .X 19 false, .X 20 false, .X 21 false, .X 18 false,
  .X 19 false, .X 20 false, .X 17 false, .X 18 false, .X 19 false,
  .X 16 false, .X 17 false, .X 18 false, .X 15 false, .X 16 false,
  .X 14 false, .X 15 false, .X 17 false, .X 16 false, .X 13 false,
  .X 14 false, .X 15 false, .X 12 false, .X 13 false, .X 14 false]

/-- Piece 3 of 4 of the walked word of step `J2b` before its stop (`stepJ2b_T`). -/
def stepJ2b_T_2 : BWord Lab :=
  [
  .X 11 false, .X 12 false, .X 13 false, .X 24 false, .X 23 false,
  .X 22 false, .X 21 false, .X 20 false, .X 19 false, .X 18 false,
  .X 17 false, .X 16 false, .X 15 false, .X 14 false, .cup 25 l045,
  .cup 24 l024, .cup 23 l025, .cup 22 l025, .cup 21 l025, .cup 20 l025,
  .cup 19 l024, .cup 18 l045, .cup 17 l045, .cup 16 l034, .cup 15 l035,
  .jw 14, .jw 6, .cap 7, .cap 8, .cap 9,
  .cap 10, .cap 11, .cap 12, .cap 13, .X 6 true,
  .X 7 true, .X 8 true, .X 9 true, .X 10 true, .X 11 true,
  .X 12 true, .X 5 true, .X 6 true, .X 7 true, .X 4 true,
  .X 3 true, .X 5 true, .X 6 true, .X 4 true, .X 5 true,
  .X 8 true, .X 7 true, .X 6 true, .X 9 true, .X 8 true,
  .X 7 true, .X 10 true, .X 9 true, .X 8 true, .X 11 true]

/-- Piece 4 of 4 of the walked word of step `J2b` before its stop (`stepJ2b_T`). -/
def stepJ2b_T_3 : BWord Lab :=
  [
  .X 10 true, .X 9 true, .cap 14, .cup 7 l015, .cup 6 l145,
  .cup 9 l125, .cup 5 l045, .cup 4 l024, .cup 3 l025, .cap 3,
  .cap 4, .cap 6, .cap 5]

/-- The cut `T` of the stop of `J2.2` (the part of the walked word above the stop) (193 generators, in pieces `stepJ2b_T_0`, ...). -/
def stepJ2b_T : BWord Lab := stepJ2b_T_0 ++ stepJ2b_T_1 ++ stepJ2b_T_2 ++ stepJ2b_T_3

/-- Piece 1 of 3 of the walked word of step `J2b` after its stop (`stepJ2b_B`). -/
def stepJ2b_B_0 : BWord Lab :=
  [
  .cap 4, .jw 5, .V 9 l024 l012, .W 9 l0124, .V 11 l012 l025,
  .W 11 l0125, .cup 3 l025, .X 7 true, .X 8 true, .cap 9,
  .V 6 l045 l014, .W 6 l0145, .cup 12 l125, .X 9 false, .X 8 false,
  .X 7 false, .X 6 false, .X 5 false, .X 4 false, .X 3 false,
  .X 10 false, .X 9 false, .X 8 false, .X 7 false, .X 6 false,
  .X 5 false, .X 4 false, .cup 11 l145, .cup 10 l015, .cup 9 l015,
  .cup 8 l145, .cup 7 l045, .cup 6 l024, .cup 5 l025, .jw 3,
  .jw 4, .cup 8 l045, .cup 7 l024, .cup 6 l025, .X 5 false,
  .X 4 false, .cap 0, .V 8 l125 l235, .W 8 l1235, .V 6 l234 l124,
  .W 6 l1234, .jw 1, .X 1 false, .X 2 false, .X 3 false,
  .cap 5, .cap 6, .cap 7, .cap 8, .cap 9,
  .cap 10, .cap 11, .X 4 true, .X 5 true, .X 6 true]

/-- Piece 2 of 3 of the walked word of step `J2b` after its stop (`stepJ2b_B`). -/
def stepJ2b_B_1 : BWord Lab :=
  [
  .X 7 true, .X 8 true, .X 9 true, .X 10 true, .X 3 true,
  .X 4 true, .X 2 true, .X 3 true, .X 5 true, .X 4 true,
  .X 1 true, .X 2 true, .X 3 true, .X 6 true, .X 5 true,
  .X 4 true, .X 7 true, .X 6 true, .X 5 true, .X 8 true,
  .X 7 true, .X 6 true, .X 9 true, .X 8 true, .X 7 true,
  .cap 12, .cup 5 l015, .cup 4 l145, .cup 7 l135, .cup 3 l035,
  .cup 2 l034, .cup 1 l045, .cap 1, .cap 2, .cap 4,
  .cap 3, .jw 2, .jw 3, .X 2 false, .cap 2,
  .jw 3, .X 3 false, .X 4 false, .V 7 l034 l013, .W 7 l0134,
  .V 9 l013 l035, .W 9 l0135, .cup 1 l035, .X 5 false, .X 6 false,
  .cap 7, .V 4 l045 l014, .W 4 l0145, .cup 10 l135, .X 7 false,
  .X 6 false, .X 5 false, .X 4 false, .X 3 false, .X 2 false]

/-- Piece 3 of 3 of the walked word of step `J2b` after its stop (`stepJ2b_B`). -/
def stepJ2b_B_2 : BWord Lab :=
  [
  .X 1 false, .X 8 false, .X 7 false, .X 6 false, .X 5 false,
  .X 4 false, .X 3 false, .X 2 false, .cup 9 l145, .cup 8 l015,
  .cup 7 l015, .cup 6 l145, .cup 5 l035, .cup 4 l034, .cup 3 l045,
  .X 1 true, .jw 1, .jw 2, .cup 2 l145, .cup 3 l123,
  .cup 1 l134, .cup 0 l135]

/-- The cut `B` of the stop of `J2.2` (the part of the walked word below the stop) (142 generators, in pieces `stepJ2b_B_0`, ...). -/
def stepJ2b_B : BWord Lab := stepJ2b_B_0 ++ stepJ2b_B_1 ++ stepJ2b_B_2

/-- Piece 1 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 2, .cap 6, .cap 3,
  .cap 4, .cap 5, .cap 6, .jw 14, .cap 15,
  .cap 16, .cap 17, .cap 18, .cap 19, .cap 20,
  .cap 21, .cap 22, .cap 23, .cap 24, .cap 25,
  .X 14 true, .X 15 true, .X 16 true, .X 17 true, .X 18 true,
  .X 19 true, .X 20 true, .X 21 true, .X 22 true, .X 23 true,
  .X 24 true, .X 13 true, .X 12 true, .X 11 true, .X 14 true,
  .X 15 true, .X 13 true, .X 12 true, .X 14 true, .X 13 true,
  .X 16 true, .X 17 true, .X 18 true, .X 15 true, .X 16 true,
  .X 17 true, .X 14 true, .X 15 true, .X 16 true, .X 19 true,
  .X 18 true, .X 17 true, .X 20 true, .X 19 true, .X 18 true,
  .X 21 true, .X 22 true, .X 23 true, .X 20 true, .X 21 true]

/-- Piece 2 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_1 : BWord Lab :=
  [
  .X 22 true, .X 19 true, .X 20 true, .X 21 true, .cap 26,
  .cup 17 l025, .cup 16 l025, .cup 15 l024, .cup 14 l045, .cup 17 l235,
  .cup 13 l045, .cup 12 l034, .cup 11 l035, .cap 11, .cap 12,
  .cap 14, .cap 13, .cap 12, .V 17 l034 l023, .W 17 l0234,
  .V 19 l023 l035, .W 19 l0235, .cup 11 l035, .X 15 true, .X 16 true,
  .cap 17, .cap 18, .cap 19, .cap 16, .cup 26 l235,
  .X 21 false, .X 22 false, .X 20 false, .X 21 false, .X 23 false,
  .X 22 false, .X 19 false, .X 20 false, .X 21 false, .X 18 false,
  .X 19 false, .X 20 false, .X 17 false, .X 18 false, .X 19 false,
  .X 16 false, .X 17 false, .X 18 false, .X 15 false, .X 16 false,
  .X 14 false, .X 15 false, .X 17 false, .X 16 false, .X 13 false,
  .X 14 false, .X 15 false, .X 12 false, .X 13 false, .X 14 false]

/-- Piece 3 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_2 : BWord Lab :=
  [
  .X 11 false, .X 12 false, .X 13 false, .X 24 false, .X 23 false,
  .X 22 false, .X 21 false, .X 20 false, .X 19 false, .X 18 false,
  .X 17 false, .X 16 false, .X 15 false, .X 14 false, .cup 25 l045,
  .cup 24 l024, .cup 23 l025, .cup 22 l025, .cup 21 l025, .cup 20 l025,
  .cup 19 l024, .cup 18 l045, .cup 17 l045, .cup 16 l034, .cup 15 l035,
  .jw 14, .jw 6, .cap 7, .cap 8, .cap 9,
  .cap 10, .cap 11, .cap 12, .cap 13, .cap 14,
  .cap 15, .X 6 true, .X 7 true, .X 8 true, .X 9 true,
  .X 10 true, .X 11 true, .X 12 true, .X 13 true, .X 14 true,
  .X 5 true, .X 6 true, .X 7 true, .X 4 true, .X 3 true,
  .X 5 true, .X 6 true, .X 4 true, .X 5 true, .X 8 true,
  .X 9 true, .X 7 true, .X 8 true, .X 6 true, .X 7 true]

/-- Piece 4 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_3 : BWord Lab :=
  [
  .X 10 true, .X 9 true, .X 8 true, .X 11 true, .X 10 true,
  .X 9 true, .X 12 true, .X 13 true, .X 11 true, .X 12 true,
  .X 10 true, .X 11 true, .cap 16, .cup 8 l015, .cup 7 l015,
  .cup 6 l0145, .cup 9 l125, .cup 5 l045, .cup 4 l024, .cup 3 l025,
  .cap 3, .cap 4, .cap 6, .cap 5, .jw 4,
  .jw 5, .cap 4, .jw 5, .V 9 l024 l012, .W 9 l0124,
  .V 11 l012 l025, .W 11 l0125, .cup 3 l025, .X 7 true, .X 8 true,
  .cap 9, .cap 10, .V 6 l045 l014, .cap 7, .cup 15 l125,
  .X 11 false, .X 12 false, .X 10 false, .X 11 false, .X 9 false,
  .X 10 false, .X 8 false, .X 9 false, .X 7 false, .X 8 false,
  .X 6 false, .X 7 false, .X 5 false, .X 6 false, .X 4 false,
  .X 5 false, .X 3 false, .X 4 false, .X 13 false, .X 12 false]

/-- Piece 5 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_4 : BWord Lab :=
  [
  .X 11 false, .X 10 false, .X 9 false, .X 8 false, .X 7 false,
  .X 6 false, .X 5 false, .cup 14 l0145, .cup 13 l015, .cup 12 l015,
  .cup 11 l015, .cup 10 l015, .cup 9 l0145, .cup 8 l045, .cup 7 l024,
  .cup 6 l025, .jw 5, .cup 9 l045, .cup 8 l024, .cup 7 l025,
  .X 6 false, .X 5 false, .cap 0, .V 9 l125 l235, .W 9 l1235,
  .V 7 l234 l124, .W 7 l1234, .jw 1, .X 1 false, .X 2 false,
  .X 3 false, .cap 5, .cap 6, .cap 7, .cap 8,
  .cap 9, .cap 10, .cap 11, .cap 12, .cap 13,
  .X 4 true, .X 5 true, .X 6 true, .X 7 true, .X 8 true,
  .X 9 true, .X 10 true, .X 11 true, .X 12 true, .X 3 true,
  .X 4 true, .X 2 true, .X 3 true, .X 5 true, .X 4 true,
  .X 1 true, .X 2 true, .X 3 true, .X 6 true, .X 7 true]

/-- Piece 6 of 6 of the walked word of step `J3a` before its stop (`stepJ3a_T`). -/
def stepJ3a_T_5 : BWord Lab :=
  [
  .X 5 true, .X 6 true, .X 4 true, .X 5 true, .X 8 true,
  .X 7 true, .X 6 true, .X 9 true, .X 8 true, .X 7 true,
  .X 10 true, .X 11 true, .X 9 true, .X 10 true, .X 8 true,
  .X 9 true, .cap 14, .cup 6 l015, .cup 5 l0145, .cup 4 l015,
  .cup 7 l135, .cup 3 l035, .cup 2 l034, .cup 1 l045, .cap 1,
  .cap 2, .cap 4, .cap 3, .jw 2, .jw 3,
  .X 2 false, .cap 2, .jw 3, .X 3 false, .X 4 false,
  .V 7 l034 l013, .W 7 l0134, .V 9 l013 l035, .W 9 l0135, .cup 1 l035,
  .X 5 false, .X 6 false, .cap 7, .cap 8, .V 4 l045 l014,
  .cap 5]

/-- The cut `T` of the stop of `J3.1` (the part of the walked word above the stop) (346 generators, in pieces `stepJ3a_T_0`, ...). -/
def stepJ3a_T : BWord Lab := stepJ3a_T_0 ++ stepJ3a_T_1 ++ stepJ3a_T_2 ++ stepJ3a_T_3 ++ stepJ3a_T_4 ++ stepJ3a_T_5

/-- The cut `B` of the stop of `J3.1` (the part of the walked word below the stop) (45 generators). -/
def stepJ3a_B : BWord Lab :=
  [
  .cup 13 l135, .X 9 false, .X 8 false, .X 10 false, .X 9 false,
  .X 7 false, .X 8 false, .X 6 false, .X 7 false, .X 5 false,
  .X 4 false, .X 6 false, .X 5 false, .X 3 false, .X 4 false,
  .X 2 false, .X 3 false, .X 1 false, .X 2 false, .X 11 false,
  .X 10 false, .X 9 false, .X 8 false, .X 7 false, .X 6 false,
  .X 5 false, .X 4 false, .X 3 false, .cup 12 l015, .cup 11 l0145,
  .cup 10 l015, .cup 9 l015, .cup 8 l0145, .cup 7 l015, .cup 6 l035,
  .cup 5 l034, .cup 4 l045, .X 2 true, .X 1 true, .jw 1,
  .cup 3 l0145, .cup 2 l015, .cup 3 l123, .cup 1 l134, .cup 0 l135]

/-- Piece 1 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 2, .cap 6, .cap 3,
  .cap 4, .cap 5, .cap 6, .jw 14, .cap 15,
  .cap 16, .cap 17, .cap 18, .cap 19, .cap 20,
  .cap 21, .cap 22, .cap 23, .cap 24, .cap 25,
  .X 14 true, .X 15 true, .X 16 true, .X 17 true, .X 18 true,
  .X 19 true, .X 20 true, .X 21 true, .X 22 true, .X 23 true,
  .X 24 true, .X 13 true, .X 12 true, .X 11 true, .X 14 true,
  .X 15 true, .X 13 true, .X 12 true, .X 14 true, .X 13 true,
  .X 16 true, .X 17 true, .X 18 true, .X 15 true, .X 16 true,
  .X 17 true, .X 14 true, .X 15 true, .X 16 true, .X 19 true,
  .X 18 true, .X 17 true, .X 20 true, .X 19 true, .X 18 true,
  .X 21 true, .X 22 true, .X 23 true, .X 20 true, .X 21 true]

/-- Piece 2 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_1 : BWord Lab :=
  [
  .X 22 true, .X 19 true, .X 20 true, .X 21 true, .cap 26,
  .cup 17 l025, .cup 16 l025, .cup 15 l024, .cup 14 l045, .cup 17 l235,
  .cup 13 l045, .cup 12 l034, .cup 11 l035, .cap 11, .cap 12,
  .cap 14, .cap 13, .cap 12, .V 17 l034 l023, .W 17 l0234,
  .V 19 l023 l035, .W 19 l0235, .cup 11 l035, .X 15 true, .X 16 true,
  .cap 17, .cap 18, .cap 19, .cap 16, .cup 26 l235,
  .X 21 false, .X 22 false, .X 20 false, .X 21 false, .X 23 false,
  .X 22 false, .X 19 false, .X 20 false, .X 21 false, .X 18 false,
  .X 19 false, .X 20 false, .X 17 false, .X 18 false, .X 19 false,
  .X 16 false, .X 17 false, .X 18 false, .X 15 false, .X 16 false,
  .X 14 false, .X 15 false, .X 17 false, .X 16 false, .X 13 false,
  .X 14 false, .X 15 false, .X 12 false, .X 13 false, .X 14 false]

/-- Piece 3 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_2 : BWord Lab :=
  [
  .X 11 false, .X 12 false, .X 13 false, .X 24 false, .X 23 false,
  .X 22 false, .X 21 false, .X 20 false, .X 19 false, .X 18 false,
  .X 17 false, .X 16 false, .X 15 false, .X 14 false, .cup 25 l045,
  .cup 24 l024, .cup 23 l025, .cup 22 l025, .cup 21 l025, .cup 20 l025,
  .cup 19 l024, .cup 18 l045, .cup 17 l045, .cup 16 l034, .cup 15 l035,
  .jw 14, .jw 6, .cap 7, .cap 8, .cap 9,
  .cap 10, .cap 11, .cap 12, .cap 13, .cap 14,
  .cap 15, .cap 16, .cap 17, .X 6 true, .X 7 true,
  .X 8 true, .X 9 true, .X 10 true, .X 11 true, .X 12 true,
  .X 13 true, .X 14 true, .X 15 true, .X 16 true, .X 5 true,
  .X 6 true, .X 7 true, .X 4 true, .X 3 true, .X 5 true,
  .X 6 true, .X 4 true, .X 5 true, .X 8 true, .X 9 true]

/-- Piece 4 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_3 : BWord Lab :=
  [
  .X 10 true, .X 7 true, .X 8 true, .X 9 true, .X 6 true,
  .X 7 true, .X 8 true, .X 11 true, .X 10 true, .X 9 true,
  .X 12 true, .X 11 true, .X 10 true, .X 13 true, .X 14 true,
  .X 15 true, .X 12 true, .X 13 true, .X 14 true, .X 11 true,
  .X 12 true, .X 13 true, .cap 18, .cup 9 l015, .cup 8 l015,
  .cup 7 l014, .cup 6 l045, .cup 9 l125, .cup 5 l045, .cup 4 l024,
  .cup 3 l025, .cap 3, .cap 4, .cap 6, .cap 5,
  .jw 4, .jw 5, .cap 4, .jw 5, .V 9 l024 l012,
  .W 9 l0124, .V 11 l012 l025, .W 11 l0125, .cup 3 l025, .X 7 true,
  .X 8 true, .cap 9, .cap 10, .cap 11, .cap 8,
  .cup 18 l125, .X 13 false, .X 14 false, .X 12 false, .X 13 false,
  .X 15 false, .X 14 false, .X 11 false, .X 12 false, .X 13 false]

/-- Piece 5 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_4 : BWord Lab :=
  [
  .X 10 false, .X 11 false, .X 12 false, .X 9 false, .X 10 false,
  .X 11 false, .X 8 false, .X 9 false, .X 10 false, .X 7 false,
  .X 8 false, .X 6 false, .X 7 false, .X 9 false, .X 8 false,
  .X 5 false, .X 6 false, .X 7 false, .X 4 false, .X 5 false,
  .X 6 false, .X 3 false, .X 4 false, .X 5 false, .X 16 false,
  .X 15 false, .X 14 false, .X 13 false, .X 12 false, .X 11 false,
  .X 10 false, .X 9 false, .X 8 false, .X 7 false, .X 6 false,
  .cup 17 l045, .cup 16 l014, .cup 15 l015, .cup 14 l015, .cup 13 l015,
  .cup 12 l015, .cup 11 l014, .cup 10 l045, .cup 9 l045, .cup 8 l024,
  .cup 7 l025, .jw 6, .cup 10 l045, .cup 9 l024, .cup 8 l025,
  .X 7 false, .X 6 false, .cap 0, .V 10 l125 l235, .W 10 l1235,
  .V 8 l234 l124, .W 8 l1234, .jw 1, .X 1 false, .X 2 false]

/-- Piece 6 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_5 : BWord Lab :=
  [
  .X 3 false, .cap 5, .cap 6, .cap 7, .cap 8,
  .cap 9, .cap 10, .cap 11, .cap 12, .cap 13,
  .cap 14, .cap 15, .X 4 true, .X 5 true, .X 6 true,
  .X 7 true, .X 8 true, .X 9 true, .X 10 true, .X 11 true,
  .X 12 true, .X 13 true, .X 14 true, .X 3 true, .X 4 true,
  .X 2 true, .X 3 true, .X 5 true, .X 4 true, .X 1 true,
  .X 2 true, .X 3 true, .X 6 true, .X 7 true, .X 8 true,
  .X 5 true, .X 6 true, .X 7 true, .X 4 true, .X 5 true,
  .X 6 true, .X 9 true, .X 8 true, .X 7 true, .X 10 true,
  .X 9 true, .X 8 true, .X 11 true, .X 12 true, .X 13 true,
  .X 10 true, .X 11 true, .X 12 true, .X 9 true, .X 10 true,
  .X 11 true, .cap 16, .cup 7 l015, .cup 6 l045, .cup 5 l014]

/-- Piece 7 of 7 of the walked word of step `J3b` before its stop (`stepJ3b_T`). -/
def stepJ3b_T_6 : BWord Lab :=
  [
  .cup 4 l015, .cup 7 l135, .cup 3 l035, .cup 2 l034, .cup 1 l045,
  .cap 1, .cap 2, .cap 4, .cap 3, .jw 2,
  .jw 3, .X 2 false, .cap 2, .jw 3, .X 3 false,
  .X 4 false, .V 7 l034 l013, .W 7 l0134, .V 9 l013 l035, .W 9 l0135,
  .cup 1 l035, .X 5 false, .X 6 false, .cap 7, .cap 8,
  .cap 9]

/-- The cut `T` of the stop of `J3.2` (the part of the walked word above the stop) (386 generators, in pieces `stepJ3b_T_0`, ...). -/
def stepJ3b_T : BWord Lab := stepJ3b_T_0 ++ stepJ3b_T_1 ++ stepJ3b_T_2 ++ stepJ3b_T_3 ++ stepJ3b_T_4 ++ stepJ3b_T_5 ++ stepJ3b_T_6

/-- Piece 1 of 2 of the walked word of step `J3b` after its stop (`stepJ3b_B`). -/
def stepJ3b_B_0 : BWord Lab :=
  [
  .cap 6, .jw 6, .X 5 true, .X 4 true, .cup 16 l135,
  .X 11 false, .X 10 false, .X 9 false, .X 12 false, .X 13 false,
  .X 11 false, .X 10 false, .X 12 false, .X 11 false, .X 8 false,
  .X 9 false, .X 10 false, .X 7 false, .X 8 false, .X 9 false,
  .X 6 false, .X 5 false, .X 4 false, .X 7 false, .X 6 false,
  .X 8 false, .X 7 false, .X 5 false, .X 6 false, .X 3 false,
  .X 4 false, .X 5 false, .X 2 false, .X 3 false, .X 4 false,
  .X 1 false, .X 2 false, .X 3 false, .X 14 false, .X 13 false,
  .X 12 false, .X 11 false, .X 10 false, .X 9 false, .X 8 false,
  .X 7 false, .X 6 false, .X 5 false, .X 4 false, .cup 15 l015,
  .cup 14 l014, .cup 13 l045, .cup 12 l015, .cup 11 l015, .cup 10 l045,
  .cup 9 l014, .cup 8 l015, .cup 7 l035, .cup 6 l034, .cup 5 l045]

/-- Piece 2 of 2 of the walked word of step `J3b` after its stop (`stepJ3b_B`). -/
def stepJ3b_B_1 : BWord Lab :=
  [
  .X 3 true, .X 2 true, .X 1 true, .jw 1, .cup 4 l045,
  .cup 3 l014, .cup 2 l015, .cup 3 l123, .cup 1 l134, .cup 0 l135]

/-- The cut `B` of the stop of `J3.2` (the part of the walked word below the stop) (70 generators, in pieces `stepJ3b_B_0`, ...). -/
def stepJ3b_B : BWord Lab := stepJ3b_B_0 ++ stepJ3b_B_1

/-- Piece 1 of 5 of the word `J3` leaves without the loop of `045` (`finalWord`). -/
def finalWord_0 : BWord Lab :=
  [
  .cap 0, .cap 1, .cap 4, .cap 2, .cap 3,
  .cap 4, .jw 10, .cap 11, .cap 12, .cap 13,
  .cap 14, .cap 15, .cap 16, .cap 17, .cap 18,
  .X 10 true, .X 11 true, .X 12 true, .X 13 true, .X 14 true,
  .X 15 true, .X 16 true, .X 17 true, .X 9 true, .X 8 true,
  .X 10 true, .X 9 true, .X 11 true, .X 12 true, .X 10 true,
  .X 11 true, .X 13 true, .X 12 true, .X 14 true, .X 13 true,
  .X 15 true, .X 16 true, .X 14 true, .X 15 true, .cap 19,
  .cup 12 l025, .cup 11 l025, .cup 10 l024, .cup 12 l235, .cup 9 l034,
  .cup 8 l035, .cap 8, .cap 9, .cap 11, .cap 9,
  .V 12 l034 l023, .W 12 l0234, .V 14 l023 l035, .W 14 l0235, .cup 8 l035,
  .X 10 true, .X 11 true, .cap 12, .cap 13, .cap 11]

/-- Piece 2 of 5 of the word `J3` leaves without the loop of `045` (`finalWord`). -/
def finalWord_1 : BWord Lab :=
  [
  .cup 19 l235, .X 15 false, .X 16 false, .X 14 false, .X 15 false,
  .X 13 false, .X 14 false, .X 12 false, .X 13 false, .X 11 false,
  .X 12 false, .X 10 false, .X 11 false, .X 9 false, .X 10 false,
  .X 8 false, .X 9 false, .X 17 false, .X 16 false, .X 15 false,
  .X 14 false, .X 13 false, .X 12 false, .X 11 false, .X 10 false,
  .cup 18 l024, .cup 17 l025, .cup 16 l025, .cup 15 l025, .cup 14 l025,
  .cup 13 l024, .cup 12 l034, .cup 11 l035, .jw 10, .jw 4,
  .cap 5, .cap 6, .cap 7, .cap 8, .cap 9,
  .cap 10, .cap 11, .cap 12, .X 4 true, .X 5 true,
  .X 6 true, .X 7 true, .X 8 true, .X 9 true, .X 10 true,
  .X 11 true, .X 3 true, .X 4 true, .X 2 true, .X 3 true,
  .X 5 true, .X 6 true, .X 4 true, .X 5 true, .X 7 true]

/-- Piece 3 of 5 of the word `J3` leaves without the loop of `045` (`finalWord`). -/
def finalWord_2 : BWord Lab :=
  [
  .X 6 true, .X 8 true, .X 7 true, .X 9 true, .X 10 true,
  .X 8 true, .X 9 true, .cap 13, .cup 6 l015, .cup 5 l015,
  .cup 4 l014, .cup 6 l125, .cup 3 l024, .cup 2 l025, .cap 2,
  .cap 3, .cap 5, .jw 3, .cap 3, .jw 4,
  .V 6 l024 l012, .W 6 l0124, .V 8 l012 l025, .W 8 l0125, .cup 2 l025,
  .X 4 true, .X 5 true, .cap 6, .cap 7, .cap 5,
  .cup 13 l125, .X 9 false, .X 10 false, .X 8 false, .X 9 false,
  .X 7 false, .X 8 false, .X 6 false, .X 7 false, .X 5 false,
  .X 6 false, .X 4 false, .X 5 false, .X 3 false, .X 4 false,
  .X 2 false, .X 3 false, .X 11 false, .X 10 false, .X 9 false,
  .X 8 false, .X 7 false, .X 6 false, .X 5 false, .X 4 false,
  .cup 12 l014, .cup 11 l015, .cup 10 l015, .cup 9 l015, .cup 8 l015]

/-- Piece 4 of 5 of the word `J3` leaves without the loop of `045` (`finalWord`). -/
def finalWord_3 : BWord Lab :=
  [
  .cup 7 l014, .cup 6 l024, .cup 5 l025, .jw 4, .cup 7 l024,
  .cup 6 l025, .X 5 false, .X 4 false, .cap 0, .V 8 l125 l235,
  .W 8 l1235, .V 6 l234 l124, .W 6 l1234, .jw 1, .X 1 false,
  .X 2 false, .cap 4, .cap 5, .cap 6, .cap 7,
  .cap 8, .cap 9, .cap 10, .cap 11, .X 3 true,
  .X 4 true, .X 5 true, .X 6 true, .X 7 true, .X 8 true,
  .X 9 true, .X 10 true, .X 2 true, .X 3 true, .X 1 true,
  .X 2 true, .X 4 true, .X 5 true, .X 3 true, .X 4 true,
  .X 6 true, .X 5 true, .X 7 true, .X 6 true, .X 8 true,
  .X 9 true, .X 7 true, .X 8 true, .cap 12, .cup 5 l015,
  .cup 4 l014, .cup 3 l015, .cup 5 l135, .cup 2 l035, .cup 1 l034,
  .cap 1, .cap 2, .cap 4, .jw 2, .cap 2]

/-- Piece 5 of 5 of the word `J3` leaves without the loop of `045` (`finalWord`). -/
def finalWord_4 : BWord Lab :=
  [
  .jw 3, .X 3 false, .V 5 l034 l013, .W 5 l0134, .V 7 l013 l035,
  .W 7 l0135, .cup 1 l035, .X 3 false, .X 4 false, .cap 5,
  .cap 6, .jw 3, .cap 4, .jw 4, .X 3 true,
  .cup 12 l135, .X 8 false, .X 7 false, .X 9 false, .X 8 false,
  .X 6 false, .X 7 false, .X 5 false, .X 6 false, .X 4 false,
  .X 3 false, .X 5 false, .X 4 false, .X 2 false, .X 3 false,
  .X 1 false, .X 2 false, .X 10 false, .X 9 false, .X 8 false,
  .X 7 false, .X 6 false, .X 5 false, .X 4 false, .X 3 false,
  .cup 11 l015, .cup 10 l014, .cup 9 l015, .cup 8 l015, .cup 7 l014,
  .cup 6 l015, .cup 5 l035, .cup 4 l034, .X 2 true, .X 1 true,
  .jw 1, .cup 3 l014, .cup 2 l015, .cup 3 l123, .cup 1 l134,
  .cup 0 l135]

/-- The word `J3` leaves without the loop of `045`: the joined word of `J3b` with the strands of the closed component of the cups of `045` and every crossing with them deleted (296 generators, in pieces `finalWord_0`, ...). -/
def finalWord : BWord Lab := finalWord_0 ++ finalWord_1 ++ finalWord_2 ++ finalWord_3 ++ finalWord_4


/-! ### The steps -/

/-- **The data of one step of a join**: the run `e₀` of the input word, the legs `x, y` of the stop `[V p x y, W p e₀]`,
the sense of the crossing of the joined word (`none`: matched stop, no crossing; `some d`: reversed stop, `X p d`), the
position `p` and the cut `T`, `B` of the walked word at the stop. -/
structure StepData where
  /-- The run of the input word that the stop joins. -/
  e₀ : Lab
  /-- The first leg of the stop `V p x y`. -/
  x : Lab
  /-- The second leg of the stop `V p x y`. -/
  y : Lab
  /-- The sense of the crossing of the joined word: `none` for a matched stop, `some d` for a reversed one. -/
  tw : Option Bool
  /-- The position of the stop. -/
  p : ℕ
  /-- The walked word before the stop. -/
  T : BWord Lab
  /-- The walked word after the stop. -/
  B : BWord Lab

/-- The stop word of a step: the walked word. -/
def StepData.stop (s : StepData) : BWord Lab := s.T ++ [.V s.p s.x s.y, .W s.p s.e₀] ++ s.B

/-- The joined word of a stop cut at `p`: the legs `x, y` replaced by the projector pair (`none`), followed by the crossing
of sense `d` when the stop was reversed (`some d`). -/
def joinedWord (tw : Option Bool) (p : ℕ) (T B : BWord Lab) : BWord Lab :=
  match tw with
  | none => T ++ [.jw p, .jw (p + 1)] ++ B
  | some d => T ++ [.jw p, .jw (p + 1), .X p d] ++ B

/-- The word after a step: the joined word of its stop. -/
def StepData.out (s : StepData) : BWord Lab := joinedWord s.tw s.p s.T s.B

/-- The bands `B` delivers to the stop. -/
def StepData.bs (s : StepData) : List Lab := (BWord.bands s.B).getD []

/-- The bands `T` starts from: the bands `B` delivers for a matched stop, with the legs `x, y` put in at `p, p + 1` for a
reversed stop. -/
def StepData.bsT (s : StepData) : List Lab :=
  match s.tw with
  | none => s.bs
  | some _ => s.bs.take s.p ++ [s.x, s.y] ++ s.bs.drop (s.p + 2)

/-- **The static facts of a stop** (those of the cores that do not read the colouring): the run is fresh, `B` delivers the
legs (as `x, y` at `p, p + 1` for the matched stop, as `y, x` for the reversed one) and the joined word is closed. -/
def StepData.Static (s : StepData) : Prop :=
  BWord.FreshRun s.e₀ s.T s.B ∧ BWord.bands s.B = some s.bs ∧
    (s.tw = none → s.bs.getD s.p default = s.x ∧ s.bs.getD (s.p + 1) default = s.y) ∧
    (s.tw ≠ none → s.bs.getD s.p default = s.y ∧ s.bs.getD (s.p + 1) default = s.x) ∧
    BWord.bands s.out = some []

/-- The decidable form of `StepData.Static`. -/
def StepData.StaticDec (s : StepData) : Prop :=
  (∀ g ∈ s.T, s.e₀ ∉ g.labels) ∧ (∀ g ∈ s.B, s.e₀ ∉ g.labels) ∧ s.e₀ ∉ s.bs ∧ BWord.bands s.B = some s.bs ∧
    (s.tw = none → s.bs.getD s.p default = s.x ∧ s.bs.getD (s.p + 1) default = s.y) ∧
    (s.tw ≠ none → s.bs.getD s.p default = s.y ∧ s.bs.getD (s.p + 1) default = s.x) ∧
    BWord.bands s.out = some []

instance (s : StepData) : Decidable s.StaticDec := by unfold StepData.StaticDec; infer_instance

lemma StepData.static_of_dec {s : StepData} (h : s.StaticDec) : s.Static := by
  obtain ⟨hT, hB, he, hb, hm, hr, hc⟩ := h
  refine ⟨⟨hT, hB, fun bs hbs => ?_⟩, hb, hm, hr, hc⟩
  rw [hb] at hbs
  cases hbs
  exact he

/-- The first step of `J1`: run `345`, legs `035`, `0345`; the stop is reversed, closed by the inverse crossing. -/
def stepJ1a : StepData :=
  ⟨l345, l035, l0345, some false, 3, stepJ1a_T, stepJ1a_B⟩

/-- The second step of `J1`: run `0345`, legs `034`, `045`; reversed, inverse crossing. -/
def stepJ1b : StepData :=
  ⟨l0345, l034, l045, some false, 2, stepJ1b_T, stepJ1b_B⟩

/-- The first step of `J2`: run `245`, legs `025`, `0245`; matched. -/
def stepJ2a : StepData :=
  ⟨l245, l025, l0245, none, 5, stepJ2a_T, stepJ2a_B⟩

/-- The second step of `J2`: run `0245`, legs `024`, `045`; matched. -/
def stepJ2b : StepData :=
  ⟨l0245, l024, l045, none, 4, stepJ2b_T, stepJ2b_B⟩

/-- The first step of `J3`: run `145`, legs `0145`, `015`; reversed, direct crossing. -/
def stepJ3a : StepData :=
  ⟨l145, l0145, l015, some true, 4, stepJ3a_T, stepJ3a_B⟩

/-- The second step of `J3`: run `0145`, legs `045`, `014`; reversed, direct crossing. -/
def stepJ3b : StepData :=
  ⟨l0145, l045, l014, some true, 4, stepJ3b_T, stepJ3b_B⟩

/-! ### The chain: the input of each step is the joined word of the step before -/

/-- The six steps in the order of the joins. -/
def chainData : Fin 6 → StepData := ![stepJ1a, stepJ1b, stepJ2a, stepJ2b, stepJ3a, stepJ3b]

/-- The input word of each step: `word45c` for the first, the joined word of the step before for the others. -/
def chainIn : Fin 6 → BWord Lab :=
  ![word45c, stepJ1a.out, stepJ1b.out, stepJ2a.out, stepJ2b.out, stepJ3a.out]

/-- The word `J3` leaves: the joined word of the last step (it contains the loop of `045`). -/
def loopWord : BWord Lab := stepJ3b.out

lemma chainIn_succ (k : Fin 5) : chainIn k.succ = (chainData k.castSucc).out := by
  fin_cases k <;> rfl

/-! ### The static facts, decided -/

theorem stepJ1a_static : stepJ1a.Static := StepData.static_of_dec (by decide +kernel)

theorem stepJ1b_static : stepJ1b.Static := StepData.static_of_dec (by decide +kernel)

theorem stepJ2a_static : stepJ2a.Static := StepData.static_of_dec (by decide +kernel)

theorem stepJ2b_static : stepJ2b.Static := StepData.static_of_dec (by decide +kernel)

theorem stepJ3a_static : stepJ3a.Static := StepData.static_of_dec (by decide +kernel)

theorem stepJ3b_static : stepJ3b.Static := StepData.static_of_dec (by decide +kernel)

theorem word45c_closed : BWord.bands word45c = some [] := by decide +kernel

theorem wordBeforeC_closed : BWord.bands wordBeforeC = some [] := by decide +kernel

theorem finalWord_closed : BWord.bands finalWord = some [] := by decide +kernel

theorem loopWord_closed : BWord.bands loopWord = some [] := by decide +kernel

/-! ### The table trees: `glueBand` of the data of `toGlue` is the concrete word -/

/-- Equality of generators as a `Bool`, by `decide` on the labels (the kernel can evaluate it; the derived decidable
equality of `BGenB` gets stuck on labels that are equal as finsets but not as terms). -/
def genBEq : BGenB Lab → BGenB Lab → Bool
  | .cup i a, .cup j b => i == j && decide (a = b)
  | .cap i, .cap j => i == j
  | .jw i, .jw j => i == j
  | .V i a b, .V j c d => i == j && decide (a = c) && decide (b = d)
  | .W i a, .W j b => i == j && decide (a = b)
  | .X i a, .X j b => i == j && a == b
  | _, _ => false

/-- Equality of band words as a `Bool`. -/
def listBEq : BWord Lab → BWord Lab → Bool
  | [], [] => true
  | a :: as, b :: bs => genBEq a b && listBEq as bs
  | _, _ => false

lemma genBEq_sound {a b : BGenB Lab} (h : genBEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [genBEq]

lemma listBEq_sound : ∀ {a b : BWord Lab}, listBEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listBEq, Bool.and_eq_true] at h
    rw [genBEq_sound h.1, listBEq_sound h.2]

/-- The sorted vertices of the 4-simplices of the star of `45`, indexed by the omitted vertex. -/
def verts45 : Fin 4 → Fin 5 → Fin 6 := ![![1, 2, 3, 4, 5], ![0, 2, 3, 4, 5], ![0, 1, 3, 4, 5], ![0, 1, 2, 4, 5]]

/-- The sorted vertices of the 4-simplices of the star of `0123`. -/
def vertsBefore : Fin 2 → Fin 5 → Fin 6 := ![![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5]]

/-- The face of the node `n` named by `F`: the image under the reversed sorted vertices (`faceLab`). -/
def labT {N : ℕ} (verts : Fin N → Fin 5 → Fin 6) (n : Fin N) (F : Finset (Fin 5)) : Lab :=
  F.image fun i => verts n (Fin.rev i)

/-- The tetrahedron of the slot `m` of the node `n` (`slotTet`). -/
def tetT {N : ℕ} (verts : Fin N → Fin 5 → Fin 6) (n : Fin N) (m : Fin 5) : Lab :=
  (Finset.univ.image (verts n)).erase (verts n (Fin.rev m))

/-- **The table tree of the star of `45`**: root `12345` (node `0`, orientation `-1`: inverse crossings, plain), the
children `02345`, `01345`, `01245` (nodes `1, 2, 3`, at depth `1`: reflected; orientations `+1, -1, +1`) through the slots
`4, 3, 2` of the root; the child `01345` through the tetrahedron `1345` is the crossed slot. -/
def tab45 : GlueTree 4 where
  J _ _ := 0
  I _ _ := 0
  kind := ![⟨true, false⟩, ⟨false, true⟩, ⟨true, true⟩, ⟨false, true⟩]
  kid n m :=
    match n, m with
    | 0, 4 => some (1, 4, false, false)
    | 0, 3 => some (2, 4, true, true)
    | 0, 2 => some (3, 4, false, false)
    | _, _ => none

/-- **The table tree of the star of `0123`**: root `01234` (node `0`, orientation `-1`), the child `01235` (node `1`,
reflected, orientation `+1`) through the slot `0` of both (uncrossed). -/
def tabBefore : GlueTree 2 where
  J _ _ := 0
  I _ _ := 0
  kind := ![⟨true, false⟩, ⟨false, true⟩]
  kid n m :=
    match n, m with
    | 0, 0 => some (1, 0, false, false)
    | _, _ => none

/-- The glued band word of the table tree of the star of `45`. -/
def word45Tab : BWord Lab := tab45.glueBand (labT verts45) (tetT verts45) 2 0

/-- The glued band word of the table tree of the star of `0123`. -/
def wordBeforeTab : BWord Lab := tabBefore.glueBand (labT vertsBefore) (tetT vertsBefore) 2 0

/-- **`word45c` is the glued band word of the table tree**, generator by generator. -/
theorem word45c_eq_tab : word45Tab = word45c := listBEq_sound (by decide +kernel)

/-- **`wordBeforeC` is the glued band word of the table tree of the before side**, generator by generator. -/
theorem wordBeforeC_eq_tab : wordBeforeTab = wordBeforeC := listBEq_sound (by decide +kernel)

end Lightlike.TV
