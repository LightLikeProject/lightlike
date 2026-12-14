import Mathlib
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandBoxRewrite

/-!
# Parts of a band word on disjoint bands commute

Two parts of a planar drawing that act on disjoint groups of bands can be drawn in either order: a part `u` acting on
the bands `l` and a part `v` acting on the bands `r` on its right give the same operator whether `u` or `v` acts first
(`BWord.eval_farComm`). The operator of `v` is translated past the strands of `l` before `u` acts and past those of the
bands `l'` that `u` leaves after it.

The key fact is that a Temperley–Lieb word from `n` to `m` strands carries a translate `sh n Y` of any operator on the
strands to its right to `sh m Y` (`IsTLWord.comm_sh`, CraneYetterNet15jMarkov.lean); a band word satisfying its
conditions is such a word (`BWord.isTLWord_evalFrom`).

Use beyond any single computation: rearranging the generators of a band word (a far commutation in the sense of the
Temperley–Lieb relations `e_i e_j = e_j e_i`, `|i - j| ≥ 2`, extended to cups, caps, vertices and crossings) before a
local rewrite such as a projector absorption or a vertex turn applies.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

variable {L : Type*} [Inhabited L]

/-- **A band word carries a translate past its bands**: a word `w` from the bands `bs` to `bs'` satisfying its
conditions carries `sh` past the strands of `bs` to `sh` past the strands of `bs'`. -/
theorem BWord.evalFrom_comm_sh (a : kˣ) (ν : L → ℕ) {bs bs' : List L} {w : BWord L}
    (h : BWord.bandsFrom bs w = some bs') (hadm : BWord.AdmFrom ν bs w) (Y : Module.End k (ModelSpace k)) :
    BWord.evalFrom a ν bs w * sh (bandStrands ν bs) Y = sh (bandStrands ν bs') Y * BWord.evalFrom a ν bs w :=
  (BWord.isTLWord_evalFrom a ν bs w h hadm).comm_sh Y

omit [Inhabited L] in
@[simp] theorem BGenB.shiftPos_zero (g : BGenB L) : g.shiftPos 0 = g := by
  cases g <;> simp [BGenB.shiftPos]

omit [Inhabited L] in
@[simp] theorem BWord.shiftPos_zero (w : BWord L) : w.shiftPos 0 = w := by
  simp only [BWord.shiftPos]
  conv_rhs => rw [← List.map_id w]
  congr 1
  funext g
  exact BGenB.shiftPos_zero g

/-- A word on the first bands acts the same with more bands on top. -/
theorem BWord.evalFrom_append_right (a : kˣ) (ν : L → ℕ) (post : List L) {bs bs' : List L} {u : BWord L}
    (h : BWord.bandsFrom bs u = some bs') :
    BWord.evalFrom a ν (bs ++ post) u = BWord.evalFrom a ν bs u := by
  have := BWord.evalFrom_shiftPos a ν [] post h
  simpa [sh_zero_left] using this

section FarComm

variable (a : kˣ) (ν : L → ℕ)

/-- **Far commutation, bands**: `u` on the bands `l` and `v` on the bands `r` on its right, in either order, run from
`l ++ r ++ post` to `l' ++ r' ++ post`. -/
theorem BWord.bandsFrom_farComm (post : List L) {l l' r r' : List L} {u v : BWord L}
    (hu : BWord.bandsFrom l u = some l') (hv : BWord.bandsFrom r v = some r') :
    BWord.bandsFrom (l ++ r ++ post) (v.shiftPos l'.length ++ u) =
      BWord.bandsFrom (l ++ r ++ post) (u ++ v.shiftPos l.length) := by
  have h1 : BWord.bandsFrom (l ++ r ++ post) u = some (l' ++ r ++ post) := by
    simpa using BWord.bandsFrom_shiftPos [] (r ++ post) hu
  have h4 : BWord.bandsFrom (l ++ r' ++ post) u = some (l' ++ r' ++ post) := by
    simpa using BWord.bandsFrom_shiftPos [] (r' ++ post) hu
  rw [BWord.bandsFrom_append, BWord.bandsFrom_append, h1, BWord.bandsFrom_shiftPos l post hv, Option.bind_some,
    Option.bind_some, BWord.bandsFrom_shiftPos l' post hv, h4]

/-- **Far commutation**: a word `u` on the bands `l` and a word `v` on the bands `r` on its right give the same
operator in either order: `v` raised past `l'` after `u`, or `u` after `v` raised past `l`. -/
theorem BWord.evalFrom_farComm (post : List L) {l l' r r' : List L} {u v : BWord L}
    (hu : BWord.bandsFrom l u = some l') (hadm : BWord.AdmFrom ν l u) (hv : BWord.bandsFrom r v = some r') :
    BWord.evalFrom a ν (l ++ r ++ post) (v.shiftPos l'.length ++ u) =
      BWord.evalFrom a ν (l ++ r ++ post) (u ++ v.shiftPos l.length) := by
  have h1 : BWord.bandsFrom (l ++ r ++ post) u = some (l' ++ r ++ post) := by
    simpa using BWord.bandsFrom_shiftPos [] (r ++ post) hu
  have e1 : BWord.evalFrom a ν (l ++ r ++ post) u = BWord.evalFrom a ν l u := by
    simpa using BWord.evalFrom_append_right a ν (r ++ post) hu
  have e2 : BWord.evalFrom a ν (l ++ r' ++ post) u = BWord.evalFrom a ν l u := by
    simpa using BWord.evalFrom_append_right a ν (r' ++ post) hu
  rw [BWord.evalFrom_append a ν _ h1, BWord.evalFrom_append a ν _ (BWord.bandsFrom_shiftPos l post hv),
    BWord.evalFrom_shiftPos a ν l' post hv, BWord.evalFrom_shiftPos a ν l post hv, e1, e2]
  exact (BWord.evalFrom_comm_sh a ν hu hadm _).symm

/-- **Far commutation inside any word.** -/
theorem BWord.eval_farComm (post : List L) {l l' r r' : List L} {u v : BWord L}
    (hu : BWord.bandsFrom l u = some l') (hadm : BWord.AdmFrom ν l u) (hv : BWord.bandsFrom r v = some r')
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l ++ r ++ post)) :
    BWord.eval a ν (A ++ (v.shiftPos l'.length ++ u) ++ B) =
      BWord.eval a ν (A ++ (u ++ v.shiftPos l.length) ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_farComm post hu hv) (BWord.evalFrom_farComm a ν post hu hadm hv) A hB

end FarComm

/-- Non-vacuity: a cup on the bands `[]` and a projector on the band `[1]` commute: both orders run to `[0, 0, 1]`. -/
example : BWord.bandsFrom ([1] : List ℕ) ([BGenB.jw 2] ++ [.cup 0 0]) = some [0, 0, 1] := by decide

end Lightlike.TemperleyLieb
