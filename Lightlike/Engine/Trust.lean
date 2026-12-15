import Lightlike.Engine.Bridges
import Lightlike.TemperleyLieb.HopfLink

/-!
# Trust checks of the engine

Statement card `docs/cards/string-diagram-engine.md`, trust check t3: the engine's evaluation of the loop and of the
Hopf link agrees with the values on main (`closedVal_trace_jw`, `Lightlike/TemperleyLieb/HopfLink.lean`). The checks t1 and t2
(a certificate of at least 50 slices replayed by the kernel, and the same certificate with one crossing sense flipped
rejected) need the certificate of the design check, found outside Lean; they are added with it.

The labels are `Bool`: `false` is the band `m` the loop goes around, `true` the loop's band `b`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {k : Type u} [Field k]

/-- The Hopf link around the band `false`: a cup of the band `true` to its right, the band `false` crossing over it
and back, and the cap. -/
def hopfWord : Word Bool (Sig.empty Bool) :=
  sl 1 (.cup true) ++ sl 0 (.X false true .pos) ++ sl 0 (.X true false .pos) ++ sl 1 (.cap true)

/-- **Control**: with one crossing of the Hopf word flipped, the translation `toGen` of the sense `pos` rejects the
word, while it translates the Hopf word itself. -/
theorem trust_hopf_flip :
    Word.toGen (fun _ => 1) .pos [false]
      (sl 1 (.cup true) ++ sl 0 (.X false true .neg) ++ sl 0 (.X true false .pos) ++ sl 1 (.cap true) :
        Word Bool (Sig.empty Bool)) = none ∧
      (Word.toGen (fun _ => 1) .pos [false] hopfWord).isSome := by
  exact ⟨rfl, rfl⟩

/-- A word with every crossing sense switched (the mirror link of its closure). -/
def Word.flipSenses {L : Type} {S : Sig L} (w : Word L S) : Word L S :=
  w.map fun s => match s.g with
    | .X ℓ m σ => ⟨s.k, .X ℓ m σ.neg'⟩
    | .tw ℓ σ => ⟨s.k, .tw ℓ σ.neg'⟩
    | _ => s

/-- The trefoil: the closure of the braid `σ³` on two strands (two nested cups, three crossings of the left
strands, two caps). -/
def trefoilWord : Word Unit (Sig.empty Unit) :=
  sl 0 (.cup ()) ++ sl 1 (.cup ()) ++ sl 0 (.X () () .pos) ++ sl 0 (.X () () .pos) ++ sl 0 (.X () () .pos) ++
    sl 1 (.cap ()) ++ sl 0 (.cap ())

end Lightlike.Engine
