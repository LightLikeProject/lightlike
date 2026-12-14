import Lightlike.Engine.Bridges
import Lightlike.TemperleyLieb.BandMap

/-!
# Drawing independence for planar networks

Statement card `docs/cards/string-diagram-engine.md`, (a)3: two closed crossing-free words with isomorphic labelled
maps have the same closed value. The labelled map of a word is the map of its band word (`Word.toBand`,
`BWord.map`: darts at the ports of the vertices and projectors, the rotation around each, the pairing through cups
and caps, each dart labelled by its port, its box's kind and the code of its band's label). An isomorphism is given
as data and checked in the kernel (`isoCheck`, `isoCheck_sound`); the free loops, which the map does not see, are
compared by their labels. The label code must be injective, so that equal dart labels mean equal labels.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {k : Type u} [Field k] {L : Type} [DecidableEq L] [Inhabited L] {S : Sig L}

/-- A word is crossing-free: no crossing and no twist. -/
def Word.CrossingFree (w : Word L S) : Prop :=
  ∀ s ∈ w, match s.g with
    | .X _ _ _ | .tw _ _ => False
    | _ => True

/-- **Isomorphic labelled maps**: the band words of `w` and `w'` exist, and `π` is an isomorphism of their maps
(checked by `isoCheck`) under which their free loops have the same labels. -/
def Word.MapIso (code : L → ℕ) (w w' : Word L S) (pi : List ℕ) : Prop :=
  ∃ b b', Word.toBand w = some b ∧ Word.toBand w' = some b' ∧ isoCheck (BWord.map code b) (BWord.map code b') pi = true ∧
    (BWord.freeLoopLabels code b).Perm (BWord.freeLoopLabels code b')

/-- **Drawing independence**: two closed crossing-free words with isomorphic labelled maps, admissible vertices and
colours within the level have the same closed value. -/
theorem closedVal_eval_eq_of_mapIso (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k))
    (hlev : ∀ ℓ, Level a (ν ℓ)) (code : L → ℕ) (hcode : Function.Injective code) {w w' : Word L S}
    (hw : Word.Typed w [] []) (hw' : Word.Typed w' [] []) (hcf : Word.CrossingFree w)
    (hcf' : Word.CrossingFree w') (hadm : Word.VertexAdm ν w) (hadm' : Word.VertexAdm ν w') {pi : List ℕ}
    (hiso : Word.MapIso code w w' pi) :
    closedVal (Word.eval a ν D [] w) = closedVal (Word.eval a ν D [] w') := by
  sorry

section trust

/-- A theta network: the vertex `2 → (0, 1)` and the dual vertex `(0, 1) → 2`, closed by the cup and the cap of `2`
on the left. -/
def thetaA : Word (Fin 3) (Sig.empty (Fin 3)) :=
  sl 0 (.cup 2) ++ sl 0 (.V 0 1 2) ++ sl 0 (.W 0 1 2) ++ sl 0 (.cap 2)

/-- The same theta network drawn with the vertices on the right leg of the cup. -/
def thetaB : Word (Fin 3) (Sig.empty (Fin 3)) :=
  sl 0 (.cup 2) ++ sl 1 (.V 0 1 2) ++ sl 1 (.W 0 1 2) ++ sl 0 (.cap 2)

/-- A dumbbell: two vertices joined by the band `2`, each with a loop (`0` and `1`); six darts, as the theta. -/
def dumbbell : Word (Fin 3) (Sig.empty (Fin 3)) :=
  sl 0 (.cup 2) ++ sl 0 (.V 0 0 2) ++ sl 0 (.cap 0) ++ sl 0 (.V 1 1 2) ++ sl 0 (.cap 1)

/-- **Trust check, acceptance**: the two drawings of the theta network have isomorphic labelled maps (the
isomorphism checked in the kernel). -/
theorem thetaA_mapIso_thetaB : Word.MapIso (fun i : Fin 3 => i.val) thetaA thetaB [0, 1, 2, 3, 4, 5] :=
  ⟨_, _, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- **Trust check, rejection**: the theta network and the dumbbell, with the same number of darts, have no
isomorphism of labelled maps. -/
theorem not_mapIso_theta_dumbbell (pi : List ℕ) : ¬ Word.MapIso (fun i : Fin 3 => i.val) thetaA dumbbell pi := by
  sorry

end trust

end Lightlike.Engine
