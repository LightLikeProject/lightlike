import Lightlike.Engine.Syntax
import Lightlike.TemperleyLieb.BraidTrees

/-!
# The string-diagram engine: rewrite rules

The rules of the statement card (`docs/cards/string-diagram-engine.md`, section (c), Phases 1 and 2), each as a local
left side `Rule.lhs`, a right side `Rule.rhs` (a linear combination of words, with scalars depending on `a` and the
colours `ν`), and a side condition `Rule.Cond` (admissibility of the vertices and the level of the projectors). A rule
is applied inside a larger word by placing it with strands to its left (`Word.shiftR`) and words before and after it
(`Instance` in `FreeRibbon.lean`).

Rules whose content is already implied by `jwAbs` (`jw ℓ ~ identity`, under the projected evaluation) are still
listed, as in the card: `natJw` and `rotJw`.

The card's `mirror` acts on a whole closed word, not locally: `Word.mirror` and the relation `MirrorRel` in
`FreeRibbon.lean`. The braiding of trees (`braid_UL`/`braid_UR` on main) follows from `natVl` and `legBraidV`, as
its proof on main does. The F-move on main is a closed-value identity over `ℂ` at a root of unity
(`closedVal_slot_fmove`), not an operator identity over `k`; it is not a rule here (see the card).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

variable {L : Type} {S : Sig L}

/-- Admissibility of a triple of colours: even sum and the triangle inequalities. -/
def Adm (x y e : ℕ) : Prop := (x + y + e) % 2 = 0 ∧ e ≤ x + y ∧ x ≤ y + e ∧ y ≤ x + e

/-- **The rules** of the engine (card section (c)). The arguments are labels, crossing senses and generators. -/
inductive Rule (L : Type) (S : Sig L)
  /-- Interchange: `g₁` and `g₂` with `d` strands between them commute. -/
  | swap (g₁ g₂ : Gen L S) (d : ℕ)
  /-- The zigzag `(1, cup ℓ)(0, cap ℓ)` is the identity on `[ℓ]`. -/
  | zig (ℓ : L)
  /-- The zigzag `(0, cup ℓ)(1, cap ℓ)` is the identity on `[ℓ]`. -/
  | zag (ℓ : L)
  /-- A closed loop is `Δ_{ν ℓ}` times the empty word. -/
  | loop (ℓ : L)
  /-- The projector is absorbed by the strand: `jw ℓ` is the identity on `[ℓ]`. -/
  | jwAbs (ℓ : L)
  /-- A cap bending the left leg of `V` gives `W`. -/
  | bendVl (x y e : L)
  /-- A cap bending the right leg of `V` gives `W`. -/
  | bendVr (x y e : L)
  /-- Two nested cups bending both legs of `W` give a cup and `V`. -/
  | bendW (x y e : L)
  /-- The projector rotated by 180° (bent by a cup and a cap on each side) is the projector. -/
  | rotJw (ℓ : L)
  /-- Reidemeister II. -/
  | R2 (ℓ m : L) (s : Sense)
  /-- Reidemeister III, for senses that order the three strands by height. -/
  | R3 (ℓ m n : L) (s₁ s₂ s₃ : Sense)
  /-- A strand from the left crossing both legs of `V` crosses its channel. -/
  | natVl (ℓ x y e : L) (s : Sense)
  /-- A strand from the right crossing both legs of `V` crosses its channel. -/
  | natVr (ℓ x y e : L) (s : Sense)
  /-- A strand from the left crossing the channel of `W` crosses both its legs. -/
  | natWl (ℓ x y e : L) (s : Sense)
  /-- A strand from the right crossing the channel of `W` crosses both its legs. -/
  | natWr (ℓ x y e : L) (s : Sense)
  /-- A projector moves through a crossing. -/
  | natJw (ℓ m : L) (s : Sense)
  /-- A strand crossing both legs of a cup passes the cup. -/
  | natCup (ℓ m : L) (s : Sense)
  /-- A strand crossing both legs of a cap passes the cap. -/
  | natCap (ℓ m : L) (s : Sense)
  /-- The crossing of the two legs of `V` is the half-twist eigenvalue times `V` with its legs exchanged. -/
  | legBraidV (x y e : L)
  /-- The crossing of the two legs of `W` is the half-twist eigenvalue times `W` with its legs exchanged. -/
  | legBraidW (x y e : L)
  /-- A curl on a strand is the twist. -/
  | curl (ℓ : L) (s : Sense)
  /-- The twist is its eigenvalue times the identity. -/
  | twEig (ℓ : L) (s : Sense)

section Words

/-- A one-slice word. -/
def sl (k : ℕ) (g : Gen L S) : Word L S := [⟨k, g⟩]

/-- The senses `s₁ s₂ s₃` of the crossings `ℓm`, `ℓn`, `mn` order the strands by height (no cycle `ℓ > m > n > ℓ`
or its reverse). -/
def R3Ok : Sense → Sense → Sense → Prop
  | .pos, .neg, .pos => False
  | .neg, .pos, .neg => False
  | _, _, _ => True

/-- The strands a rule acts on. -/
def Rule.dom : Rule L S → List L
  | .swap g₁ g₂ _ => g₁.src ++ g₂.src
  | .zig ℓ | .zag ℓ | .jwAbs ℓ | .rotJw ℓ | .curl ℓ _ | .twEig ℓ _ => [ℓ]
  | .loop _ => []
  | .bendVl x _ e => [x, e]
  | .bendVr _ y e => [e, y]
  | .bendW _ _ _ => []
  | .R2 ℓ m _ | .natJw ℓ m _ => [ℓ, m]
  | .R3 ℓ m n _ _ _ => [ℓ, m, n]
  | .natVl ℓ _ _ e _ => [ℓ, e]
  | .natVr ℓ _ _ e _ => [e, ℓ]
  | .natWl ℓ x y _ _ => [ℓ, x, y]
  | .natWr ℓ x y _ _ => [x, y, ℓ]
  | .natCup ℓ _ _ => [ℓ]
  | .natCap ℓ m _ => [m, m, ℓ]
  | .legBraidV _ _ e => [e]
  | .legBraidW x y _ => [y, x]

/-- **The left side** of a rule, a word on `Rule.dom` at offset `0`. For `swap`, the `d` strands between the two
generators are not part of `dom`; the rule is placed with `Word.shiftR` and typed in context. -/
def Rule.lhs : Rule L S → Word L S
  | .swap g₁ g₂ d => sl 0 g₁ ++ sl (g₁.tgt.length + d) g₂
  | .zig ℓ => sl 1 (.cup ℓ) ++ sl 0 (.cap ℓ)
  | .zag ℓ => sl 0 (.cup ℓ) ++ sl 1 (.cap ℓ)
  | .loop ℓ => sl 0 (.cup ℓ) ++ sl 0 (.cap ℓ)
  | .jwAbs ℓ => sl 0 (.jw ℓ)
  | .bendVl x y e => sl 1 (.V x y e) ++ sl 0 (.cap x)
  | .bendVr x y e => sl 0 (.V x y e) ++ sl 1 (.cap y)
  | .bendW x y e => sl 0 (.cup y) ++ sl 1 (.cup x) ++ sl 2 (.W x y e)
  | .rotJw ℓ => sl 1 (.cup ℓ) ++ sl 0 (.cap ℓ) ++ sl 0 (.jw ℓ) ++ sl 0 (.cup ℓ) ++ sl 1 (.cap ℓ)
  | .R2 ℓ m s => sl 0 (.X ℓ m s) ++ sl 0 (.X m ℓ s.neg')
  | .R3 ℓ m n s₁ s₂ s₃ => sl 0 (.X ℓ m s₁) ++ sl 1 (.X ℓ n s₂) ++ sl 0 (.X m n s₃)
  | .natVl ℓ x y e s => sl 1 (.V x y e) ++ sl 0 (.X ℓ x s) ++ sl 1 (.X ℓ y s)
  | .natVr ℓ x y e s => sl 0 (.V x y e) ++ sl 1 (.X y ℓ s) ++ sl 0 (.X x ℓ s)
  | .natWl ℓ x y e s => sl 0 (.X ℓ x s) ++ sl 1 (.X ℓ y s) ++ sl 0 (.W x y e)
  | .natWr ℓ x y e s => sl 1 (.X y ℓ s) ++ sl 0 (.X x ℓ s) ++ sl 1 (.W x y e)
  | .natJw ℓ m s => sl 1 (.jw m) ++ sl 0 (.X ℓ m s)
  | .natCup ℓ m s => sl 1 (.cup m) ++ sl 0 (.X ℓ m s) ++ sl 1 (.X ℓ m s)
  | .natCap ℓ m s => sl 1 (.X m ℓ s) ++ sl 0 (.X m ℓ s) ++ sl 1 (.cap m)
  | .legBraidV x y e => sl 0 (.V x y e) ++ sl 0 (.X x y .pos)
  | .legBraidW x y e => sl 0 (.X y x .pos) ++ sl 0 (.W x y e)
  | .curl ℓ s => sl 1 (.cup ℓ) ++ sl 0 (.X ℓ ℓ s) ++ sl 1 (.cap ℓ)
  | .twEig ℓ s => sl 0 (.tw ℓ s)

variable {k : Type*} [Field k]

/-- **The right side** of a rule: a linear combination of words, the scalars depending on `a` and `ν`. -/
noncomputable def Rule.rhs (a : kˣ) (ν : L → ℕ) : Rule L S → List (k × Word L S)
  | .swap g₁ g₂ d => [(1, sl (g₁.src.length + d) g₂ ++ sl 0 g₁)]
  | .zig _ | .zag _ | .jwAbs _ => [(1, [])]
  | .loop ℓ => [(chebD (loopVal (a ^ 2)) (ν ℓ), [])]
  | .bendVl x y e => [(1, sl 0 (.W x e y))]
  | .bendVr x y e => [(1, sl 0 (.W e y x))]
  | .bendW x y e => [(1, sl 0 (.cup e) ++ sl 0 (.V y x e))]
  | .rotJw ℓ => [(1, sl 0 (.jw ℓ))]
  | .R2 _ _ _ => [(1, [])]
  | .R3 ℓ m n s₁ s₂ s₃ => [(1, sl 1 (.X m n s₃) ++ sl 0 (.X ℓ n s₂) ++ sl 1 (.X ℓ m s₁))]
  | .natVl ℓ x y e s => [(1, sl 0 (.X ℓ e s) ++ sl 0 (.V x y e))]
  | .natVr ℓ x y e s => [(1, sl 0 (.X e ℓ s) ++ sl 1 (.V x y e))]
  | .natWl ℓ x y e s => [(1, sl 1 (.W x y e) ++ sl 0 (.X ℓ e s))]
  | .natWr ℓ x y e s => [(1, sl 0 (.W x y e) ++ sl 0 (.X e ℓ s))]
  | .natJw ℓ m s => [(1, sl 0 (.X ℓ m s) ++ sl 0 (.jw m))]
  | .natCup _ m _ => [(1, sl 0 (.cup m))]
  | .natCap _ m _ => [(1, sl 0 (.cap m))]
  | .legBraidV x y e => [(twistEig a (ν x) (ν y) ((ν x + ν y - ν e) / 2), sl 0 (.V y x e))]
  | .legBraidW x y e => [(twistEig a (ν x) (ν y) ((ν x + ν y - ν e) / 2), sl 0 (.W y x e))]
  | .curl ℓ s => [(1, sl 0 (.tw ℓ s))]
  | .twEig ℓ .pos => [(twistScal a (ν ℓ), [])]
  | .twEig ℓ .neg => [((twistScal a (ν ℓ))⁻¹, [])]

/-- **The side condition** of a rule for the colours `ν`: admissibility of its vertices and the level of the
projectors of its strands (`Level a N` with `N` the colours involved, as in the soundness lemmas on main). -/
def Rule.Cond (a : kˣ) (ν : L → ℕ) : Rule L S → Prop
  | .swap _ _ _ | .R2 _ _ _ => True
  | .zig ℓ | .zag ℓ | .loop ℓ | .jwAbs ℓ | .rotJw ℓ | .twEig ℓ _ => Level a (ν ℓ)
  | .curl ℓ _ => Level a (2 * ν ℓ + 2)
  | .R3 _ _ _ s₁ s₂ s₃ => R3Ok s₁ s₂ s₃
  | .bendVl x y e | .bendVr x y e | .bendW x y e | .legBraidV x y e | .legBraidW x y e =>
      Adm (ν x) (ν y) (ν e) ∧ Level a (ν x + ν y + 2)
  | .natVl ℓ x y e _ | .natVr ℓ x y e _ | .natWl ℓ x y e _ | .natWr ℓ x y e _ =>
      Adm (ν x) (ν y) (ν e) ∧ Level a (ν ℓ + ν x + ν y + 2)
  | .natJw ℓ m _ | .natCup ℓ m _ | .natCap ℓ m _ => Level a (ν ℓ + 2 * ν m + 2)

/-- The mirror image of a generator in a vertical line with the crossings switched (the card's `mirror`): the legs
exchanged, each crossing's over-strand changing leg position, so that its sense is kept, and the twists kept; this
is the rotation by `π` about the vertical axis of the drawing plane, an isotopy, as main's `wordRefl` keeps the
sense of `bundleX`. Switching the senses as well would give the mirror link (`trust_trefoil_chiral`). `none` for a
coupon (a signature carries no mirror). -/
def Gen.mirror : Gen L S → Option (Gen L S)
  | .cup ℓ => some (.cup ℓ)
  | .cap ℓ => some (.cap ℓ)
  | .jw ℓ => some (.jw ℓ)
  | .V x y e => some (.V y x e)
  | .W x y e => some (.W y x e)
  | .X ℓ m s => some (.X m ℓ s)
  | .tw ℓ s => some (.tw ℓ s)
  | .coupon _ => none

/-- **The mirror image of a word** acting on the strands `X`: each slice reflected (`k ↦ |X| - k - |src g|`), with
the strands reflected; `none` if a coupon occurs. -/
def Word.mirrorFrom : List L → Word L S → Option (Word L S)
  | _, [] => some []
  | X, s :: w => do
    let g ← s.g.mirror
    let rest ← Word.mirrorFrom (s.apply X) w
    pure (⟨X.length - s.k - s.g.src.length, g⟩ :: rest)

end Words

end Lightlike.Engine
