import Mathlib
import Lightlike.Diagram.WalkScaled
import Lightlike.Diagram.WalkStepAdm

/-!
# The twist placement of the `σ = 0145` clasp

The after word of the Pachner identity at `σ = 0145` contains a clasp of the bands `c025` (label `6`) and `c024`
(label `5`). Cut at a rung `K` (label `35`) joining them, the after word becomes `wA` (`A_k`; labels as in
`Lightlike.Diagram.PachnerWords`, the head acting last). This file carries `wA` to the drawing `wC00` (`A''_k(-1)`)
in which the rung's two legs cross at both of its ends (two half-twists, `HTRule`) and each leg carries an inverse
curl (`CurlRule`), by named window steps:
* `step_e01` … : interchanges and passes from `wA` to the word `wE17`;
* `step_h1`, `step_h2`: the half-twists from `wP` (`A'_k`) to `wE17`;
* `step_c01` … : from `wC00` to `wP`, the projectors created at the vertex, carried to each curl, the curl removed and
  the projectors absorbed again.
`closedVal_wC00`: at every root angle and for every colouring under which `wA` is admissible with colours at most
`r - 2`, the closed value of `wC00` is that of `wA` times the two curl factors and the two half-twist factors. The
admissibility of every word of the chain is proved from that of `wA`: its vertices are those of `wA` up to the
order of their legs, and its labels are those of `wA`.
-/

namespace Lightlike.TemperleyLieb.Clasp0145

open Lightlike.TV Lightlike.TemperleyLieb

/-- `A_k`: the after word of `σ = 0145` with the clasp of `c025`, `c024` cut at the rung `K = 35`. -/
def wA : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.X 2 false, false), (.X 3 false, false), (.W 1 28, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 1 of the equality chain from `wA`. -/
def wE01 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.X 2 false, false), (.X 3 false, false), (.W 1 28, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 5 false, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 2 of the equality chain from `wA`. -/
def wE02 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.X 2 false, false), (.X 3 false, false), (.W 1 28, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 5 false, false), (.X 3 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 3 of the equality chain from `wA`. -/
def wE03 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.X 2 false, false), (.X 3 false, false), (.W 1 28, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 4 of the equality chain from `wA`. -/
def wE04 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.X 2 false, false), (.W 1 28, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 5 of the equality chain from `wA`. -/
def wE05 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 4 35, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 6 of the equality chain from `wA`. -/
def wE06 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.W 5 35, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 7 of the equality chain from `wA`. -/
def wE07 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.W 5 35, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 8 of the equality chain from `wA`. -/
def wE08 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 5 35, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 9 of the equality chain from `wA`. -/
def wE09 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.W 6 35, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 10 of the equality chain from `wA`. -/
def wE10 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.W 6 35, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 11 of the equality chain from `wA`. -/
def wE11 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.W 6 35, false), (.X 5 false, false), (.X 4 false, false), (.X 6 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 12 of the equality chain from `wA`. -/
def wE12 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.W 6 35, false), (.X 5 false, false), (.X 6 false, false), (.X 4 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 13 of the equality chain from `wA`. -/
def wE13 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.W 5 35, false), (.X 4 false, false), (.X 5 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 14 of the equality chain from `wA`. -/
def wE14 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 4 false, false), (.X 2 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 15 of the equality chain from `wA`. -/
def wE15 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 2 false, false), (.X 4 false, false), (.X 3 false, false), (.V 4 6 5, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 16 of the equality chain from `wA`. -/
def wE16 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 3 false, false), (.X 2 false, false), (.V 3 6 5, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 17 of the equality chain from `wA`. -/
def wE17 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- `A'_k`: `wE17` with the two legs of the rung crossed at each end (two half-twists). -/
def wP : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- `wP` with the half-twist below the dual vertex of the rung removed. -/
def wH : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- `A''_k(-1)`: `wP` with an inverse curl on each leg `c025`, `c024` of the rung's vertex. -/
def wC00 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 4, false), (.X 3 false, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 1 of the chain from `wC00` to `wP`. -/
def wC01 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 4, false), (.X 3 false, false), (.cup 4 6, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 2 of the chain from `wC00` to `wP`. -/
def wC02 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.cup 4 6, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 3 of the chain from `wC00` to `wP`. -/
def wC03 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.jw 3, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 4 of the chain from `wC00` to `wP`. -/
def wC04 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 3, false), (.X 4 true, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 5 of the chain from `wC00` to `wP`. -/
def wC05 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 4, false), (.X 4 true, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 6 of the chain from `wC00` to `wP`. -/
def wC06 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 7 of the chain from `wC00` to `wP`. -/
def wC07 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.jw 5, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 8 of the chain from `wC00` to `wP`. -/
def wC08 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.jw 5, false), (.jw 4, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 9 of the chain from `wC00` to `wP`. -/
def wC09 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.X 4 true, false), (.jw 4, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 10 of the chain from `wC00` to `wP`. -/
def wC10 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 4, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 11 of the chain from `wC00` to `wP`. -/
def wC11 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 5, false), (.jw 4, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 12 of the chain from `wC00` to `wP`. -/
def wC12 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 5, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 13 of the chain from `wC00` to `wP`. -/
def wC13 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.cap 3, false), (.jw 5, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 14 of the chain from `wC00` to `wP`. -/
def wC14 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.jw 3, false), (.cap 3, false), (.cup 4 6, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 15 of the chain from `wC00` to `wP`. -/
def wC15 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 16 of the chain from `wC00` to `wP`. -/
def wC16 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.jw 3, false), (.jw 2, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 17 of the chain from `wC00` to `wP`. -/
def wC17 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 3, false), (.X 2 false, false), (.cup 3 5, false), (.jw 2, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 18 of the chain from `wC00` to `wP`. -/
def wC18 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.cup 3 5, false), (.jw 2, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 19 of the chain from `wC00` to `wP`. -/
def wC19 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.jw 2, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 20 of the chain from `wC00` to `wP`. -/
def wC20 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 2, false), (.X 3 true, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 21 of the chain from `wC00` to `wP`. -/
def wC21 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 3, false), (.X 3 true, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 22 of the chain from `wC00` to `wP`. -/
def wC22 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 23 of the chain from `wC00` to `wP`. -/
def wC23 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.jw 4, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 24 of the chain from `wC00` to `wP`. -/
def wC24 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.jw 4, false), (.jw 3, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 25 of the chain from `wC00` to `wP`. -/
def wC25 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.X 3 true, false), (.jw 3, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 26 of the chain from `wC00` to `wP`. -/
def wC26 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 3, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 27 of the chain from `wC00` to `wP`. -/
def wC27 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 4, false), (.jw 3, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 28 of the chain from `wC00` to `wP`. -/
def wC28 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 4, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 29 of the chain from `wC00` to `wP`. -/
def wC29 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.cap 2, false), (.jw 4, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 30 of the chain from `wC00` to `wP`. -/
def wC30 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.jw 2, false), (.cap 2, false), (.cup 3 5, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 31 of the chain from `wC00` to `wP`. -/
def wC31 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.jw 2, false), (.jw 3, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 32 of the chain from `wC00` to `wP`. -/
def wC32 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.X 2 false, false), (.jw 2, false), (.V 2 5 6, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.X 4 false, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

theorem step_e01 : StepX wA wE01 :=
  StepX.walk (A := wA.take 14) (B := wA.drop 16) (l := [19]) (r := [5])
    (WalkRule.interchange (l := [15, 11, 7, 8]) (l' := [32, 7, 8]) (r := [6, 12]) (r' := [12, 6]) [(.W 0 32, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e02 : StepX wE01 wE02 :=
  StepX.walk (A := wE01.take 15) (B := wE01.drop 17) (l := [19, 15]) (r := [5])
    (WalkRule.interchange (l := [7, 11, 8]) (l' := [11, 7, 8]) (r := [6, 12]) (r' := [12, 6]) [(.X 0 false, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e03 : StepX wE02 wE03 :=
  StepX.walk (A := wE02.take 16) (B := wE02.drop 18) (l := [19, 15, 7]) (r := [5])
    (WalkRule.interchange (l := [8, 11]) (l' := [11, 8]) (r := [6, 12]) (r' := [12, 6]) [(.X 0 false, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e04 : StepX wE03 wE04 :=
  StepX.walk (A := wE03.take 5) (B := wE03.drop 7) (l := [19]) (r := [])
    (WalkRule.interchange (l := [18, 6, 7]) (l' := [28, 7]) (r := [8, 5]) (r' := [5, 8]) [(.W 0 28, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e05 : StepX wE04 wE05 :=
  StepX.walk (A := wE04.take 4) (B := wE04.drop 6) (l := [19]) (r := [8])
    (WalkRule.interchange (l := [18, 6]) (l' := [28]) (r := [7, 5]) (r' := [5, 7]) [(.W 0 28, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e06 : StepX wE05 wE06 :=
  StepX.walk (A := wE05.take 10) (B := wE05.drop 12) (l := [19]) (r := [])
    (WalkRule.interchange (l := [32, 12, 7, 8]) (l' := [18, 7, 8]) (r := [6, 5]) (r' := [35]) [(.W 0 18, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e07 : StepX wE06 wE07 :=
  StepX.walk (A := wE06.take 11) (B := wE06.drop 13) (l := [19, 32]) (r := [])
    (WalkRule.interchange (l := [7, 12, 8]) (l' := [12, 7, 8]) (r := [6, 5]) (r' := [35]) [(.X 0 false, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e08 : StepX wE07 wE08 :=
  StepX.walk (A := wE07.take 12) (B := wE07.drop 14) (l := [19, 32, 7]) (r := [])
    (WalkRule.interchange (l := [8, 12]) (l' := [12, 8]) (r := [6, 5]) (r' := [35]) [(.X 0 false, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e09 : StepX wE08 wE09 :=
  StepX.walk (A := wE08.take 13) (B := wE08.drop 15) (l := [19]) (r := [])
    (WalkRule.interchange (l := [15, 11, 7, 8, 12]) (l' := [32, 7, 8, 12]) (r := [6, 5]) (r' := [35]) [(.W 0 32, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e10 : StepX wE09 wE10 :=
  StepX.walk (A := wE09.take 14) (B := wE09.drop 16) (l := [19, 15]) (r := [])
    (WalkRule.interchange (l := [7, 11, 8, 12]) (l' := [11, 7, 8, 12]) (r := [6, 5]) (r' := [35]) [(.X 0 false, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e11 : StepX wE10 wE11 :=
  StepX.walk (A := wE10.take 15) (B := wE10.drop 17) (l := [19, 15, 7]) (r := [])
    (WalkRule.interchange (l := [8, 11, 12]) (l' := [11, 8, 12]) (r := [6, 5]) (r' := [35]) [(.X 0 false, false)] [(.W 0 35, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e12 : StepX wE11 wE12 :=
  StepX.walk_rev (A := wE11.take 18) (B := wE11.drop 20) (l := [19, 15, 7, 8]) (r := [])
    (WalkRule.interchange (l := [6, 11]) (l' := [11, 6]) (r := [5, 12]) (r' := [12, 5]) [(.X 0 false, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e13 : StepX wE12 wE13 :=
  StepX.pass_rev (A := wE12.take 16) (B := wE12.drop 19) (l := [19, 15, 7, 8, 11]) (r := [])
    (PassRule.down 12 false false [6, 5] [35] [(.W 0 35, false)] rfl) (by decide +kernel) rfl rfl

theorem step_e14 : StepX wE13 wE14 :=
  StepX.pass_rev (A := wE13.take 17) (B := wE13.drop 20) (l := [19, 15, 7, 8]) (r := [12])
    (PassRule.down 11 false false [6, 5] [35] [(.W 0 35, false)] rfl) (by decide +kernel) rfl rfl

theorem step_e15 : StepX wE14 wE15 :=
  StepX.walk (A := wE14.take 6) (B := wE14.drop 8) (l := [19, 18]) (r := [])
    (WalkRule.interchange (l := [7, 6]) (l' := [6, 7]) (r := [8, 5]) (r' := [5, 8]) [(.X 0 false, false)] [(.X 0 false, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_e16 : StepX wE15 wE16 :=
  StepX.pass (A := wE15.take 7) (B := wE15.drop 10) (l := [19, 18, 7]) (r := [])
    (PassRule.up 8 false false [35] [6, 5] [(.V 0 6 5, false)] rfl) (by decide +kernel) rfl rfl

theorem step_e17 : StepX wE16 wE17 :=
  StepX.pass (A := wE16.take 5) (B := wE16.drop 8) (l := [19, 18]) (r := [8])
    (PassRule.up 7 false false [35] [6, 5] [(.V 0 6 5, false)] rfl) (by decide +kernel) rfl rfl

theorem step_h1 : HTStep 6 5 35 false wP wH :=
  ⟨wP.take 17, wP.drop 19, _, _, [19, 15, 7, 8], [6, 5], [11, 12], (HTRule.W (x := 6) (y := 5) (e := 35) (d := false) false),
    by decide +kernel, rfl, rfl⟩

theorem step_h2 : HTStep 5 6 35 false wH wE17 :=
  ⟨wH.take 5, wH.drop 7, _, _, [19, 18], [35], [7, 8], (HTRule.V (x := 5) (y := 6) (e := 35) (d := false) false),
    by decide +kernel, rfl, rfl⟩

theorem step_c01 : StepX wC00 wC01 :=
  StepX.jw_rev (A := wC00.take 12) (B := wC00.drop 13) (l := [19, 18]) (r := [7, 8])
    (JwRule.legV1 5 6 35) (by decide +kernel) rfl rfl

theorem step_c02 : StepX wC01 wC02 :=
  StepX.extra (A := wC01.take 9) (B := wC01.drop 11) (l := [19, 18, 5]) (r := [7, 8])
    (ExtraRule.capRot 6 6 false false) (by decide +kernel) rfl rfl

theorem step_c03 : StepX wC02 wC03 :=
  StepX.walk (A := wC02.take 11) (B := wC02.drop 13) (l := [19, 18, 5]) (r := [7, 8])
    (WalkRule.interchange (l := [6]) (l' := [6]) (r := []) (r' := [6, 6]) [(.jw 0, false)] [(.cup 0 6, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c04 : StepX wC03 wC04 :=
  StepX.walk (A := wC03.take 10) (B := wC03.drop 12) (l := [19, 18, 5]) (r := [7, 8])
    (WalkRule.interchange (l := [6]) (l' := [6]) (r := [6, 6]) (r' := [6, 6]) [(.jw 0, false)] [(.X 0 true, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c05 : StepX wC04 wC05 :=
  StepX.jw_rev (A := wC04.take 9) (B := wC04.drop 11) (l := [19, 18, 5]) (r := [6, 7, 8])
    (JwRule.capSlide 6 6) (by decide +kernel) rfl rfl

theorem step_c06 : StepX wC05 wC06 :=
  StepX.jw_rev (A := wC05.take 10) (B := wC05.drop 12) (l := [19, 18, 5, 6]) (r := [7, 8])
    (JwRule.crossR 6 6 true false) (by decide +kernel) rfl rfl

theorem step_c07 : StepX wC06 wC07 :=
  StepX.jw_rev (A := wC06.take 11) (B := wC06.drop 12) (l := [19, 18, 5, 6, 6]) (r := [7, 8])
    (JwRule.idem 6) (by decide +kernel) rfl rfl

theorem step_c08 : StepX wC07 wC08 :=
  StepX.jw (A := wC07.take 12) (B := wC07.drop 14) (l := [19, 18, 5, 6]) (r := [7, 8])
    (JwRule.cupSlide 6) (by decide +kernel) rfl rfl

theorem step_c09 : StepX wC08 wC09 :=
  StepX.walk (A := wC08.take 11) (B := wC08.drop 13) (l := [19, 18, 5, 6]) (r := [7, 8])
    (WalkRule.interchange (l := [6]) (l' := [6]) (r := [6]) (r' := [6]) [(.jw 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c10 : CurlStep 6 true wC09 wC10 :=
  ⟨wC09.take 10, wC09.drop 14, _, _, [19, 18, 5, 6], [], [7, 8], (CurlRule.cup (ℓ := 6) (d := true) false),
    by decide +kernel, rfl, rfl⟩

theorem step_c11 : StepX wC10 wC11 :=
  StepX.walk_rev (A := wC10.take 10) (B := wC10.drop 12) (l := [19, 18, 5, 6]) (r := [7, 8])
    (WalkRule.interchange (l := [6]) (l' := [6]) (r := [6]) (r' := [6]) [(.jw 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c12 : StepX wC11 wC12 :=
  StepX.jw_rev (A := wC11.take 11) (B := wC11.drop 13) (l := [19, 18, 5, 6]) (r := [7, 8])
    (JwRule.cupSlide 6) (by decide +kernel) rfl rfl

theorem step_c13 : StepX wC12 wC13 :=
  StepX.jw (A := wC12.take 10) (B := wC12.drop 12) (l := [19, 18, 5, 6, 6]) (r := [7, 8])
    (JwRule.idem 6) (by decide +kernel) rfl rfl

theorem step_c14 : StepX wC13 wC14 :=
  StepX.walk_rev (A := wC13.take 9) (B := wC13.drop 11) (l := [19, 18, 5]) (r := [7, 8])
    (WalkRule.interchange (l := [6, 6]) (l' := []) (r := [6]) (r' := [6]) [(.cap 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c15 : StepX wC14 wC15 :=
  StepX.extra (A := wC14.take 10) (B := wC14.drop 12) (l := [19, 18, 5]) (r := [7, 8])
    (ExtraRule.zigL 6) (by decide +kernel) rfl rfl

theorem step_c16 : StepX wC15 wC16 :=
  StepX.jw_rev (A := wC15.take 10) (B := wC15.drop 11) (l := [19, 18]) (r := [7, 8])
    (JwRule.legV0 5 6 35) (by decide +kernel) rfl rfl

theorem step_c17 : StepX wC16 wC17 :=
  StepX.walk (A := wC16.take 9) (B := wC16.drop 11) (l := [19, 18]) (r := [7, 8])
    (WalkRule.interchange (l := [5]) (l' := [5]) (r := [6]) (r' := [6]) [(.jw 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c18 : StepX wC17 wC18 :=
  StepX.extra (A := wC17.take 6) (B := wC17.drop 8) (l := [19, 18]) (r := [6, 7, 8])
    (ExtraRule.capRot 5 5 false false) (by decide +kernel) rfl rfl

theorem step_c19 : StepX wC18 wC19 :=
  StepX.walk (A := wC18.take 8) (B := wC18.drop 10) (l := [19, 18]) (r := [6, 7, 8])
    (WalkRule.interchange (l := [5]) (l' := [5]) (r := []) (r' := [5, 5]) [(.jw 0, false)] [(.cup 0 5, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c20 : StepX wC19 wC20 :=
  StepX.walk (A := wC19.take 7) (B := wC19.drop 9) (l := [19, 18]) (r := [6, 7, 8])
    (WalkRule.interchange (l := [5]) (l' := [5]) (r := [5, 5]) (r' := [5, 5]) [(.jw 0, false)] [(.X 0 true, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c21 : StepX wC20 wC21 :=
  StepX.jw_rev (A := wC20.take 6) (B := wC20.drop 8) (l := [19, 18]) (r := [5, 6, 7, 8])
    (JwRule.capSlide 5 5) (by decide +kernel) rfl rfl

theorem step_c22 : StepX wC21 wC22 :=
  StepX.jw_rev (A := wC21.take 7) (B := wC21.drop 9) (l := [19, 18, 5]) (r := [6, 7, 8])
    (JwRule.crossR 5 5 true false) (by decide +kernel) rfl rfl

theorem step_c23 : StepX wC22 wC23 :=
  StepX.jw_rev (A := wC22.take 8) (B := wC22.drop 9) (l := [19, 18, 5, 5]) (r := [6, 7, 8])
    (JwRule.idem 5) (by decide +kernel) rfl rfl

theorem step_c24 : StepX wC23 wC24 :=
  StepX.jw (A := wC23.take 9) (B := wC23.drop 11) (l := [19, 18, 5]) (r := [6, 7, 8])
    (JwRule.cupSlide 5) (by decide +kernel) rfl rfl

theorem step_c25 : StepX wC24 wC25 :=
  StepX.walk (A := wC24.take 8) (B := wC24.drop 10) (l := [19, 18, 5]) (r := [6, 7, 8])
    (WalkRule.interchange (l := [5]) (l' := [5]) (r := [5]) (r' := [5]) [(.jw 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c26 : CurlStep 5 true wC25 wC26 :=
  ⟨wC25.take 7, wC25.drop 11, _, _, [19, 18, 5], [], [6, 7, 8], (CurlRule.cup (ℓ := 5) (d := true) false),
    by decide +kernel, rfl, rfl⟩

theorem step_c27 : StepX wC26 wC27 :=
  StepX.walk_rev (A := wC26.take 7) (B := wC26.drop 9) (l := [19, 18, 5]) (r := [6, 7, 8])
    (WalkRule.interchange (l := [5]) (l' := [5]) (r := [5]) (r' := [5]) [(.jw 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c28 : StepX wC27 wC28 :=
  StepX.jw_rev (A := wC27.take 8) (B := wC27.drop 10) (l := [19, 18, 5]) (r := [6, 7, 8])
    (JwRule.cupSlide 5) (by decide +kernel) rfl rfl

theorem step_c29 : StepX wC28 wC29 :=
  StepX.jw (A := wC28.take 7) (B := wC28.drop 9) (l := [19, 18, 5, 5]) (r := [6, 7, 8])
    (JwRule.idem 5) (by decide +kernel) rfl rfl

theorem step_c30 : StepX wC29 wC30 :=
  StepX.walk_rev (A := wC29.take 6) (B := wC29.drop 8) (l := [19, 18]) (r := [6, 7, 8])
    (WalkRule.interchange (l := [5, 5]) (l' := []) (r := [5]) (r' := [5]) [(.cap 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_c31 : StepX wC30 wC31 :=
  StepX.extra (A := wC30.take 7) (B := wC30.drop 9) (l := [19, 18]) (r := [6, 7, 8])
    (ExtraRule.zigL 5) (by decide +kernel) rfl rfl

theorem step_c32 : StepX wC31 wC32 :=
  StepX.jw (A := wC31.take 7) (B := wC31.drop 9) (l := [19, 18]) (r := [7, 8])
    (JwRule.legV1 5 6 35) (by decide +kernel) rfl rfl

theorem step_c33 : StepX wC32 wP :=
  StepX.jw (A := wC32.take 6) (B := wC32.drop 8) (l := [19, 18]) (r := [7, 8])
    (JwRule.legV0 5 6 35) (by decide +kernel) rfl rfl

/-- **The twist placement of the 0145 clasp**: the drawing `A''_k(-1)` (`wC00`: half-twists of the rung's legs at
both of its ends and an inverse curl on each leg) and the rung-cut after word `A_k` (`wA`) have proportional closed
values at every root angle, for every colouring under which `wA` is admissible with colours at most `r - 2`; the
factor is the curl factors of the two legs times the half-twist factors at the two ends of the rung. -/
theorem closedVal_wC00 {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : ℕ → ℕ)
    (hA : BWord.AdmFrom ν [] wA.erase ∧ BWord.BoundFrom ν (r - 2) [] wA.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν wC00.erase) =
      curlFac (aHalf θ₀) (ν 6) true * curlFac (aHalf θ₀) (ν 5) true *
        htFac (aHalf θ₀) (ν 6) (ν 5) ((ν 6 + ν 5 - ν 35) / 2) false *
        htFac (aHalf θ₀) (ν 5) (ν 6) ((ν 5 + ν 6 - ν 35) / 2) false *
        closedVal (BWord.eval (aHalf θ₀) ν wA.erase) := by
  have hT0 := BWord.triOK_of_admFrom ν hA.1
  have hT : ∀ v ∈ BWord.vtriples [] wA.erase ++
      (BWord.vtriples [] wA.erase).map (fun v => (v.2.1, v.1, v.2.2)), TriOK ν v := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hT0 v hv
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      exact (hT0 v₀ hv₀).swap
  have hS : ∀ ℓ ∈ wA.erase.flatMap BGenB.labels, ν ℓ ≤ r - 2 := by
    intro ℓ hℓ
    obtain ⟨g, hg, hl⟩ := List.mem_flatMap.mp hℓ
    exact hA.2.labels_le (m := []) (by decide +kernel) g hg ℓ hl
  have adm := fun w => @BWord.adm_bound_of_check ℕ _ _ ν (r - 2) _ hT _ hS w
  have a_wA := adm wA.erase (by decide +kernel) (by decide +kernel)
  have a_wE01 := adm wE01.erase (by decide +kernel) (by decide +kernel)
  have a_wE02 := adm wE02.erase (by decide +kernel) (by decide +kernel)
  have a_wE03 := adm wE03.erase (by decide +kernel) (by decide +kernel)
  have a_wE04 := adm wE04.erase (by decide +kernel) (by decide +kernel)
  have a_wE05 := adm wE05.erase (by decide +kernel) (by decide +kernel)
  have a_wE06 := adm wE06.erase (by decide +kernel) (by decide +kernel)
  have a_wE07 := adm wE07.erase (by decide +kernel) (by decide +kernel)
  have a_wE08 := adm wE08.erase (by decide +kernel) (by decide +kernel)
  have a_wE09 := adm wE09.erase (by decide +kernel) (by decide +kernel)
  have a_wE10 := adm wE10.erase (by decide +kernel) (by decide +kernel)
  have a_wE11 := adm wE11.erase (by decide +kernel) (by decide +kernel)
  have a_wE12 := adm wE12.erase (by decide +kernel) (by decide +kernel)
  have a_wE13 := adm wE13.erase (by decide +kernel) (by decide +kernel)
  have a_wE14 := adm wE14.erase (by decide +kernel) (by decide +kernel)
  have a_wE15 := adm wE15.erase (by decide +kernel) (by decide +kernel)
  have a_wE16 := adm wE16.erase (by decide +kernel) (by decide +kernel)
  have a_wE17 := adm wE17.erase (by decide +kernel) (by decide +kernel)
  have a_wP := adm wP.erase (by decide +kernel) (by decide +kernel)
  have a_wH := adm wH.erase (by decide +kernel) (by decide +kernel)
  have a_wC00 := adm wC00.erase (by decide +kernel) (by decide +kernel)
  have a_wC01 := adm wC01.erase (by decide +kernel) (by decide +kernel)
  have a_wC02 := adm wC02.erase (by decide +kernel) (by decide +kernel)
  have a_wC03 := adm wC03.erase (by decide +kernel) (by decide +kernel)
  have a_wC04 := adm wC04.erase (by decide +kernel) (by decide +kernel)
  have a_wC05 := adm wC05.erase (by decide +kernel) (by decide +kernel)
  have a_wC06 := adm wC06.erase (by decide +kernel) (by decide +kernel)
  have a_wC07 := adm wC07.erase (by decide +kernel) (by decide +kernel)
  have a_wC08 := adm wC08.erase (by decide +kernel) (by decide +kernel)
  have a_wC09 := adm wC09.erase (by decide +kernel) (by decide +kernel)
  have a_wC10 := adm wC10.erase (by decide +kernel) (by decide +kernel)
  have a_wC11 := adm wC11.erase (by decide +kernel) (by decide +kernel)
  have a_wC12 := adm wC12.erase (by decide +kernel) (by decide +kernel)
  have a_wC13 := adm wC13.erase (by decide +kernel) (by decide +kernel)
  have a_wC14 := adm wC14.erase (by decide +kernel) (by decide +kernel)
  have a_wC15 := adm wC15.erase (by decide +kernel) (by decide +kernel)
  have a_wC16 := adm wC16.erase (by decide +kernel) (by decide +kernel)
  have a_wC17 := adm wC17.erase (by decide +kernel) (by decide +kernel)
  have a_wC18 := adm wC18.erase (by decide +kernel) (by decide +kernel)
  have a_wC19 := adm wC19.erase (by decide +kernel) (by decide +kernel)
  have a_wC20 := adm wC20.erase (by decide +kernel) (by decide +kernel)
  have a_wC21 := adm wC21.erase (by decide +kernel) (by decide +kernel)
  have a_wC22 := adm wC22.erase (by decide +kernel) (by decide +kernel)
  have a_wC23 := adm wC23.erase (by decide +kernel) (by decide +kernel)
  have a_wC24 := adm wC24.erase (by decide +kernel) (by decide +kernel)
  have a_wC25 := adm wC25.erase (by decide +kernel) (by decide +kernel)
  have a_wC26 := adm wC26.erase (by decide +kernel) (by decide +kernel)
  have a_wC27 := adm wC27.erase (by decide +kernel) (by decide +kernel)
  have a_wC28 := adm wC28.erase (by decide +kernel) (by decide +kernel)
  have a_wC29 := adm wC29.erase (by decide +kernel) (by decide +kernel)
  have a_wC30 := adm wC30.erase (by decide +kernel) (by decide +kernel)
  have a_wC31 := adm wC31.erase (by decide +kernel) (by decide +kernel)
  have a_wC32 := adm wC32.erase (by decide +kernel) (by decide +kernel)
  rw [step_c01.closedVal_eq hθ₀ hr ν a_wC00 a_wC01,
    step_c02.closedVal_eq hθ₀ hr ν a_wC01 a_wC02,
    step_c03.closedVal_eq hθ₀ hr ν a_wC02 a_wC03,
    step_c04.closedVal_eq hθ₀ hr ν a_wC03 a_wC04,
    step_c05.closedVal_eq hθ₀ hr ν a_wC04 a_wC05,
    step_c06.closedVal_eq hθ₀ hr ν a_wC05 a_wC06,
    step_c07.closedVal_eq hθ₀ hr ν a_wC06 a_wC07,
    step_c08.closedVal_eq hθ₀ hr ν a_wC07 a_wC08,
    step_c09.closedVal_eq hθ₀ hr ν a_wC08 a_wC09,
    step_c10.closedVal_eq hθ₀ hr (by decide +kernel) a_wC09 a_wC10,
    step_c11.closedVal_eq hθ₀ hr ν a_wC10 a_wC11,
    step_c12.closedVal_eq hθ₀ hr ν a_wC11 a_wC12,
    step_c13.closedVal_eq hθ₀ hr ν a_wC12 a_wC13,
    step_c14.closedVal_eq hθ₀ hr ν a_wC13 a_wC14,
    step_c15.closedVal_eq hθ₀ hr ν a_wC14 a_wC15,
    step_c16.closedVal_eq hθ₀ hr ν a_wC15 a_wC16,
    step_c17.closedVal_eq hθ₀ hr ν a_wC16 a_wC17,
    step_c18.closedVal_eq hθ₀ hr ν a_wC17 a_wC18,
    step_c19.closedVal_eq hθ₀ hr ν a_wC18 a_wC19,
    step_c20.closedVal_eq hθ₀ hr ν a_wC19 a_wC20,
    step_c21.closedVal_eq hθ₀ hr ν a_wC20 a_wC21,
    step_c22.closedVal_eq hθ₀ hr ν a_wC21 a_wC22,
    step_c23.closedVal_eq hθ₀ hr ν a_wC22 a_wC23,
    step_c24.closedVal_eq hθ₀ hr ν a_wC23 a_wC24,
    step_c25.closedVal_eq hθ₀ hr ν a_wC24 a_wC25,
    step_c26.closedVal_eq hθ₀ hr (by decide +kernel) a_wC25 a_wC26,
    step_c27.closedVal_eq hθ₀ hr ν a_wC26 a_wC27,
    step_c28.closedVal_eq hθ₀ hr ν a_wC27 a_wC28,
    step_c29.closedVal_eq hθ₀ hr ν a_wC28 a_wC29,
    step_c30.closedVal_eq hθ₀ hr ν a_wC29 a_wC30,
    step_c31.closedVal_eq hθ₀ hr ν a_wC30 a_wC31,
    step_c32.closedVal_eq hθ₀ hr ν a_wC31 a_wC32,
    step_c33.closedVal_eq hθ₀ hr ν a_wC32 a_wP,
    step_h1.closedVal_eq hθ₀ hr (by decide +kernel) a_wP a_wH,
    step_h2.closedVal_eq hθ₀ hr (by decide +kernel) a_wH a_wE17,
    ← step_e17.closedVal_eq hθ₀ hr ν a_wE16 a_wE17,
    ← step_e16.closedVal_eq hθ₀ hr ν a_wE15 a_wE16,
    ← step_e15.closedVal_eq hθ₀ hr ν a_wE14 a_wE15,
    ← step_e14.closedVal_eq hθ₀ hr ν a_wE13 a_wE14,
    ← step_e13.closedVal_eq hθ₀ hr ν a_wE12 a_wE13,
    ← step_e12.closedVal_eq hθ₀ hr ν a_wE11 a_wE12,
    ← step_e11.closedVal_eq hθ₀ hr ν a_wE10 a_wE11,
    ← step_e10.closedVal_eq hθ₀ hr ν a_wE09 a_wE10,
    ← step_e09.closedVal_eq hθ₀ hr ν a_wE08 a_wE09,
    ← step_e08.closedVal_eq hθ₀ hr ν a_wE07 a_wE08,
    ← step_e07.closedVal_eq hθ₀ hr ν a_wE06 a_wE07,
    ← step_e06.closedVal_eq hθ₀ hr ν a_wE05 a_wE06,
    ← step_e05.closedVal_eq hθ₀ hr ν a_wE04 a_wE05,
    ← step_e04.closedVal_eq hθ₀ hr ν a_wE03 a_wE04,
    ← step_e03.closedVal_eq hθ₀ hr ν a_wE02 a_wE03,
    ← step_e02.closedVal_eq hθ₀ hr ν a_wE01 a_wE02,
    ← step_e01.closedVal_eq hθ₀ hr ν a_wA a_wE01]
  ring

end Lightlike.TemperleyLieb.Clasp0145
