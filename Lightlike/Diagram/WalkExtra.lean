import Mathlib
import Lightlike.Diagram.LongCompleteness
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandCrossRotate

/-!
# More window moves for walks: cancelling crossings, zigzags and rotations

The walk of `LongCompleteness` (`Walk`, `Walk.closedVal_eq`) rewrites windows of a tagged band word by the rules
`WalkRule`: interchanges, turns, end boxes and passages. This file adds the planar and second Reidemeister moves that
have an evaluation lemma but no walk rule, as window rules at band position `0` (`ExtraRule`):
* `cancel`: two crossings of opposite senses on the same pair of bands cancel (`BWord.evalFrom_crossCancel`);
* `zigR`, `zigL`: a zigzag of a band straightens (`BWord.evalFrom_zigR`, `BWord.evalFrom_zigL`);
* `cupRot`, `capRot`: a crossing next to a cup or a cap turns around it (`BWord.evalFrom_crossCupRot`,
  `BWord.evalFrom_crossCapRot`).
`ExtraStep` applies a rule at any band position of a word, in either direction, and `WalkX` is a chain of walk steps
and extra steps. `WalkX.closedVal_eq`: along such a chain the closed value is unchanged at a root angle, for every
colouring under which every word of the chain is admissible with colours at most `r - 2` (the hypothesis of
`Walk.closedVal_eq`).

Two moves are named slots, not proved here:
* K, a curl on a projected band (the first Reidemeister move, with its twist factor);
* L, the removal of a free projected loop (with its factor `Δ`).
Both change the value by a scalar, so they do not fit a value-preserving chain. The rewriting engine of
`Lightlike/Engine` has both as sound rules of its projected evaluation (`Rule.curl`, `Rule.loop`), but the bridge from
that evaluation to `BWord.eval` between projectors is not proved, so neither is a step of `WalkX`.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **The extra windows**, at band position `0`, with the bands entering them from below. Crossings carry any tags;
the other generators carry `false`. -/
inductive ExtraRule : List L → TWord L → TWord L → Prop
  /-- Two crossings of opposite senses on the bands `x, y` cancel. -/
  | cancel (x y : L) (d t t' : Bool) : ExtraRule [x, y] [(.X 0 (!d), t), (.X 0 d, t')] []
  /-- A zigzag to the right on the band `ℓ` straightens. -/
  | zigR (ℓ : L) : ExtraRule [ℓ] [(.cap 1, false), (.cup 0 ℓ, false)] []
  /-- A zigzag to the left on the band `ℓ` straightens. -/
  | zigL (ℓ : L) : ExtraRule [ℓ] [(.cap 0, false), (.cup 1 ℓ, false)] []
  /-- A crossing above a cup turns around the cup to its other side, changing its sense. -/
  | cupRot (b ℓ : L) (d t : Bool) : ExtraRule [b] [(.X 0 d, t), (.cup 1 ℓ, false)] [(.X 1 (!d), t), (.cup 0 ℓ, false)]
  /-- A crossing below a cap turns around the cap to its other side, changing its sense. -/
  | capRot (b e : L) (d t : Bool) :
      ExtraRule [b, e, b] [(.cap 1, false), (.X 0 d, t)] [(.cap 0, false), (.X 1 (!d), t)]

omit [DecidableEq L] in
/-- A window and its rewrite run from the same bands to the same bands. -/
theorem ExtraRule.bands_spec {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h <;> exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **An extra rule keeps the bands**, at any band position. -/
theorem ExtraRule.bandsFrom_eq {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u') (l r : List L) :
    BWord.bandsFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.bandsFrom_shiftPos l r h1, BWord.bandsFrom_shiftPos l r h2]

omit [DecidableEq L] in
/-- **An extra rule keeps the operator of its window**, with no hypothesis on the colouring. -/
theorem ExtraRule.evalFrom_window {k : Type*} [Field k] {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u')
    (a : kˣ) (ν : L → ℕ) : BWord.evalFrom a ν bs u.erase = BWord.evalFrom a ν bs u'.erase := by
  cases h with
  | cancel x y d t t' =>
    exact BWord.evalFrom_crossCancel a ν (bs := [x, y]) (i := 0) (by simp) d
  | zigR ℓ => exact BWord.evalFrom_zigR a ν [] [] ℓ (i := 0) rfl
  | zigL ℓ => exact BWord.evalFrom_zigL a ν [] [] ℓ (i := 0) rfl
  | cupRot b ℓ d t => exact BWord.evalFrom_crossCupRot a ν [] [] b ℓ d (i := 0) rfl
  | capRot b e d t => exact BWord.evalFrom_crossCapRot a ν [] [] b e b d (i := 0) rfl rfl

omit [DecidableEq L] in
/-- **An extra rule keeps the operator**, at any band position. -/
theorem ExtraRule.evalFrom_eq {k : Type*} [Field k] {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u')
    (a : kˣ) (ν : L → ℕ) (l rr : List L) :
    BWord.evalFrom a ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      BWord.evalFrom a ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l rr h1,
    BWord.evalFrom_shiftPos _ ν l rr h2, h.evalFrom_window a ν]

/-- **One extra step**: a window of `w` at band position `p`, on the bands `l ++ bs ++ r` with `|l| = p`, is rewritten
by an extra rule, in either direction. -/
def ExtraStep (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), (ExtraRule bs u u' ∨ ExtraRule bs u' u) ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

/-- **An extended walk**: finitely many walk steps and extra steps. -/
def WalkX : TWord L → TWord L → Prop :=
  Relation.ReflTransGen fun w w' => (∃ κ, WalkStep κ w w') ∨ ExtraStep w w'

omit [DecidableEq L] in
/-- A walk is an extended walk. -/
theorem Walk.walkX {w w' : TWord L} (h : Walk w w') : WalkX w w' :=
  Relation.ReflTransGen.mono (fun _ _ hs => Or.inl hs) w w' h

omit [DecidableEq L] in
/-- **An extended walk keeps the closed value** at a root angle, for every colouring under which every word reachable
from `w` by the chain is admissible with colours at most `r - 2`. The extra steps need no hypothesis of their own. -/
theorem WalkX.closedVal_eq {w w' : TWord L} (h : WalkX w w') {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) (hadm : ∀ v, WalkX w v → BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hwc : WalkX w c := hab.tail hbc
    refine ih.trans (congrArg closedVal ?_)
    rcases hbc with ⟨κ, A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ | ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩
    · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
      have win : ∀ v : TWord L, WalkX w (A ++ v ++ B) →
          BWord.AdmFrom ν (l ++ bs ++ r') v.erase ∧ BWord.BoundFrom ν (r - 2) (l ++ bs ++ r') v.erase := by
        intro v hv
        obtain ⟨h1, h2⟩ := hadm _ hv
        simp only [TWord.erase_append] at h1 h2
        exact ⟨(h1.append_left hB').of_append, (h2.append_left hB').of_append⟩
      simp only [TWord.erase_append]
      rcases hρ with hρ | hρ
      · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
          (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hab).1 (win _ hab).2) A.erase hB
      · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
          (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hwc).1 (win _ hwc).2) A.erase hB).symm
    · simp only [TWord.erase_append]
      rcases hρ with hρ | hρ
      · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB
      · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB).symm

/-! ### Trust checks -/

omit [DecidableEq L] in
/-- Non-vacuity: a closed loop with a right zigzag is one extra step away from the plain loop. -/
example (ℓ : L) : WalkX ([(.cap 0, false), (.cap 1, false), (.cup 0 ℓ, false), (.cup 0 ℓ, false)] : TWord L)
    [(.cap 0, false), (.cup 0 ℓ, false)] :=
  Relation.ReflTransGen.single (Or.inr ⟨[(.cap 0, false)], [(.cup 0 ℓ, false)], _, _, [], [ℓ], [ℓ],
    Or.inl (ExtraRule.zigR ℓ), rfl, rfl, rfl⟩)

omit [DecidableEq L] in
/-- Non-vacuity: two crossings of opposite senses on the middle bands of two nested loops cancel. -/
example (x : L) : WalkX ([(.cap 0, false), (.cap 2, false), (.X 1 false, false), (.X 1 true, false),
    (.cup 2 x, false), (.cup 0 x, false)] : TWord L) [(.cap 0, false), (.cap 2, false), (.cup 2 x, false),
    (.cup 0 x, false)] :=
  Relation.ReflTransGen.single (Or.inr ⟨[(.cap 0, false), (.cap 2, false)], [(.cup 2 x, false), (.cup 0 x, false)],
    _, _, [x], [x, x], [x], Or.inl (ExtraRule.cancel x x true false false), rfl, rfl, rfl⟩)

omit [DecidableEq L] in
/-- Control: a zigzag rule needs the cap and the cup at the two positions of a zigzag; the window
`[cap 0, cup 0 ℓ]` (a cap closing the loop its cup opened) is no extra window. -/
example (ℓ : L) (bs : List L) : ¬ ExtraRule bs [(.cap 0, false), (.cup 0 ℓ, false)] [] := by
  intro h; cases h

end Lightlike.TemperleyLieb
