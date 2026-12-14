import Lightlike.Engine.Eval

/-!
# Certificate replay

Statement card `docs/cards/string-diagram-engine.md`, (a)4 and (d). A certificate is a list of steps found outside
Lean; `replay` applies them to a word by structural recursion, with decidable equality of words, so that a replay
on concrete words reduces in the kernel (`decide +kernel`, standard axioms). `replay_sound`: a successful replay and
its side conditions give `eval w = c • eval w'`.

**Format** (amends the card's section (d), which allows it). A step names the rule instance itself (`Rule L S`,
whose constructors carry the labels and senses of the card's `args`), the slice index `pos` of the match (the card's
`at`, a Lean keyword), the strand offset `off`, and the direction: forward replaces the left side by the right side,
backward the right side by the left side. Every rule has a single-term right side (`Rule.rhs_eq`), so a step gives
one word and one scalar factor. The scalar (`Scal`) and the side conditions (`Cond`) are recorded symbolically, as
the list of steps' rules, and evaluated at `(a, ν)` only in `replay_sound`: the replay does not depend on the colours.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {L : Type} [DecidableEq L] {S : Sig L}

/-- **The word of a rule's right side** (independent of `a` and `ν`). -/
def Rule.rhsW : Rule L S → Word L S
  | .swap g₁ g₂ d => sl (g₁.src.length + d) g₂ ++ sl 0 g₁
  | .zig _ | .zag _ | .jwAbs _ | .loop _ | .R2 _ _ _ | .twEig _ _ => []
  | .bendVl x y e => sl 0 (.W x e y)
  | .bendVr x y e => sl 0 (.W e y x)
  | .bendW x y e => sl 0 (.cup e) ++ sl 0 (.V y x e)
  | .rotJw ℓ => sl 0 (.jw ℓ)
  | .R3 ℓ m n s₁ s₂ s₃ => sl 1 (.X m n s₃) ++ sl 0 (.X ℓ n s₂) ++ sl 1 (.X ℓ m s₁)
  | .natVl ℓ x y e s => sl 0 (.X ℓ e s) ++ sl 0 (.V x y e)
  | .natVr ℓ x y e s => sl 0 (.X e ℓ s) ++ sl 1 (.V x y e)
  | .natWl ℓ x y e s => sl 1 (.W x y e) ++ sl 0 (.X ℓ e s)
  | .natWr ℓ x y e s => sl 0 (.W x y e) ++ sl 0 (.X e ℓ s)
  | .natJw ℓ m s => sl 0 (.X ℓ m s) ++ sl 0 (.jw m)
  | .natCup _ m _ => sl 0 (.cup m)
  | .natCap _ m _ => sl 0 (.cap m)
  | .legBraidV x y e => sl 0 (.V y x e)
  | .legBraidW x y e => sl 0 (.W y x e)
  | .curl ℓ s => sl 0 (.tw ℓ s)

variable {k : Type u} [Field k]

/-- **The scalar of a rule's right side**. -/
noncomputable def Rule.scal (a : kˣ) (ν : L → ℕ) (r : Rule L S) : k := ((r.rhs a ν).headD (1, [])).1

omit [DecidableEq L] in
/-- Every rule has a single-term right side: the scalar `Rule.scal` times the word `Rule.rhsW`. -/
theorem Rule.rhs_eq (a : kˣ) (ν : L → ℕ) (r : Rule L S) : r.rhs a ν = [(r.scal a ν, r.rhsW)] := by
  cases r with
  | twEig ℓ s => cases s <;> rfl
  | _ => rfl

/-- **A step** of a certificate: a rule instance, the slice index and the strand offset where its side matches,
and the direction (`rev = false`: left side to right side). -/
structure Step (L : Type) (S : Sig L) where
  /-- The rule instance. -/
  rule : Rule L S
  /-- The index of the first matched slice. -/
  pos : ℕ
  /-- The strand offset of the match. -/
  off : ℕ
  /-- Backward (right side to left side). -/
  rev : Bool

/-- The matched side and the replacing side of a step. -/
def Step.sides (s : Step L S) : Word L S × Word L S :=
  if s.rev then (s.rule.rhsW.shiftR s.off, s.rule.lhs.shiftR s.off)
  else (s.rule.lhs.shiftR s.off, s.rule.rhsW.shiftR s.off)

/-- One step on a word: `none` if the step's side does not occur at slice `pos`. -/
def Step.apply (s : Step L S) (w : Word L S) : Option (Word L S) :=
  let (m, r) := s.sides
  if (w.drop s.pos).take m.length = m then some (w.take s.pos ++ r ++ w.drop (s.pos + m.length)) else none

/-- **Replay** a certificate: the steps in order; the result records the steps' rules and directions (the scalar
and the side conditions, symbolically) and the final word. -/
def replay : Word L S → List (Step L S) → Option (List (Rule L S × Bool) × Word L S)
  | w, [] => some ([], w)
  | w, s :: ss => do
    let w₁ ← s.apply w
    let (c, w') ← replay w₁ ss
    pure ((s.rule, s.rev) :: c, w')

/-- **The scalar** of a replay at `(a, ν)`: the product of the steps' factors, inverted for backward steps. -/
noncomputable def scalEval (a : kˣ) (ν : L → ℕ) (c : List (Rule L S × Bool)) : k :=
  (c.map fun p => if p.2 then (p.1.scal a ν)⁻¹ else p.1.scal a ν).prod

/-- **The side conditions** of a replay at `(a, ν)`: each rule's condition, and a nonzero factor for each backward
step. -/
def condsHold (a : kˣ) (ν : L → ℕ) (c : List (Rule L S × Bool)) : Prop :=
  ∀ p ∈ c, p.1.Cond a ν ∧ (p.2 = true → p.1.scal a ν ≠ 0)

/-- **Soundness of replay**: a successful replay of a word typed `X → Y`, under its side conditions, gives
`eval w = c • eval w'`. -/
theorem replay_sound (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D)
    (hlev : ∀ ℓ, Level a (ν ℓ)) {X Y : List L} {w w' : Word L S} {ss : List (Step L S)}
    {c : List (Rule L S × Bool)} (hw : Word.Typed w X Y) (h : replay w ss = some (c, w'))
    (hc : condsHold a ν c) :
    Word.Typed w' X Y ∧ Word.eval a ν D X w = scalEval a ν c • Word.eval a ν D X w' := by
  sorry

end Lightlike.Engine
