import Lightlike.Engine.Eval
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.BandWord

/-!
# Bridges from engine words to the library's words

Statement card `docs/cards/string-diagram-engine.md`, (a)5 and (f).

**Why the bridge has two parts.** The engine's evaluation carries the projectors of the strands (`Word.eval`: a cup
is `jwAt · nestCup`, a word is evaluated after `projOn` of its source; this is what makes the loop and coupon rules
sound). The library's words carry no projectors on cups and caps: `evalWordQ` (numeric generators `Gen`, which have no
projector generator) and `BWord.eval` (band words). The card's literal bridge `eval a ν w = evalWordQ a a (w.toGen ν)`
is therefore false as soon as a colour is at least 2: `bridge_literal_false` evaluates a free loop of colour 2 to
`chebD 2` in the engine and to `δ²` in `evalWordQ`. The bridge is split:
* (i) `evalRaw_eq_evalWordQ`, `evalRaw_eq_bandEval`: the projector-free evaluation `Word.evalRawFrom` of an engine
  word is the evaluation of its translation (`Word.toGen`, `Word.toBand`), with no hypothesis;
* (ii) `eval_eq_evalRaw`: the engine's evaluation is the projector-free one between the projectors of the source and
  the target, for a word with no free loop (`Word.freeLoops`: a closed strand component meeting no vertex, projector or
  coupon) whose vertices are admissible and whose coupons absorb the projectors of their legs.

**Crossing senses.** `evalWordQ a c` gives every crossing the same coefficient `c` (its `X s m n` carries a position
`s`, not a sense), so `Word.toGen ν σ` translates the words whose crossings all have the sense `σ`, with `c = a` for
`pos` and `c = a⁻¹` for `neg`, and is `none` on a word with both senses. Band words carry a sense per crossing
(`BGenB.X i direct`), so `Word.toBand` translates both. Projectors (`jw`), twists and coupons have no `Gen` generator,
so `toGen` is `none` on them; `toBand` is `none` on twists and coupons.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {k : Type u} [Field k] {L : Type} [DecidableEq L] {S : Sig L}

/-- The crossing coefficient of a sense: `a` for `pos`, `a⁻¹` for `neg`. -/
def Sense.coef (a : kˣ) : Sense → k
  | .pos => (a : k)
  | .neg => ((a⁻¹ : kˣ) : k)

/-- **The projector-free operator of a generator**: as `Gen.op`, with the cup `nestCup` and the coupon `D c`. -/
noncomputable def Gen.opRaw (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (g : Gen L S) :
    Module.End k (ModelSpace k) :=
  match g with
  | .cup ℓ => nestCup (a ^ 2) 0 (ν ℓ)
  | .coupon c => D c
  | g => g.op a ν D

/-- **The projector-free evaluation** of a word starting on the strands `X`. -/
noncomputable def Word.evalRawFrom (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) :
    List L → Word L S → Module.End k (ModelSpace k)
  | _, [] => 1
  | X, s :: w => Word.evalRawFrom a ν D (s.apply X) w * sh (colSum ν (X.take s.k)) (s.g.opRaw a ν D)

/-- **The translation into numeric generators** of a word on the strands `X` whose crossings all have the sense `σ`
(in the operator order of `evalWordQ`, the last slice first); `none` on a projector, a twist, a coupon or a crossing
of the other sense. -/
def Word.toGen (ν : L → ℕ) (σ : Sense) : List L → Word L S → Option (List TemperleyLieb.Gen)
  | _, [] => some []
  | X, s :: w => do
    let p := colSum ν (X.take s.k)
    let g ← match s.g with
      | .cup ℓ => some (TemperleyLieb.Gen.cup p (ν ℓ))
      | .cap ℓ => some (TemperleyLieb.Gen.cap p (ν ℓ))
      | .V x y e => some (TemperleyLieb.Gen.V p (ν x) (ν y) ((ν x + ν y - ν e) / 2))
      | .W x y e => some (TemperleyLieb.Gen.W p (ν x) (ν y) ((ν x + ν y - ν e) / 2))
      | .X ℓ m s' => if s' = σ then some (TemperleyLieb.Gen.X p (ν ℓ) (ν m)) else none
      | _ => none
    let rest ← Word.toGen ν σ (s.apply X) w
    pure (rest ++ [g])

/-- **The translation into a band word** (in the order of `BWord`, the last slice first); `none` on a twist or a
coupon. -/
def Word.toBand : Word L S → Option (BWord L)
  | [] => some []
  | s :: w => do
    let g ← match s.g with
      | .cup ℓ => some (BGenB.cup s.k ℓ)
      | .cap _ => some (BGenB.cap s.k)
      | .jw _ => some (BGenB.jw s.k)
      | .V x y _ => some (BGenB.V s.k x y)
      | .W _ _ e => some (BGenB.W s.k e)
      | .X _ _ .pos => some (BGenB.X s.k true)
      | .X _ _ .neg => some (BGenB.X s.k false)
      | _ => none
    let rest ← Word.toBand w
    pure (rest ++ [g])

/-- Mark the strand components `ids` as meeting a vertex. -/
def markComp (st : List (ℕ × Bool)) (ids : List ℕ) : List (ℕ × Bool) :=
  st.map fun p => if p.1 ∈ ids then (p.1, true) else p

/-- The run counting free loops: each strand carries its component and whether the component meets a vertex, a
projector or a coupon; a cap closing a component on itself that meets none is a free loop. `none` if a slice does
not fit. -/
def Word.loopRun : List (ℕ × Bool) → ℕ → Word L S → Option ℕ
  | _, _, [] => some 0
  | st, n, s :: w =>
    let pre := st.take s.k
    let mid := (st.drop s.k).take s.g.src.length
    let post := st.drop (s.k + s.g.src.length)
    if mid.length ≠ s.g.src.length then none else
    match s.g, mid with
    | .cup _, _ => Word.loopRun (pre ++ [(n, false), (n, false)] ++ post) (n + 1) w
    | .cap _, [(p, t₁), (q, t₂)] =>
      if p = q then (Word.loopRun (pre ++ post) n w).map (· + if t₁ then 0 else 1)
      else Word.loopRun ((pre ++ post).map fun r => if r.1 = p ∨ r.1 = q then (p, t₁ || t₂) else r) n w
    | .cap _, _ => none
    | .X _ _ _, _ => Word.loopRun (pre ++ mid.reverse ++ post) n w
    | .tw _ _, _ => Word.loopRun st n w
    | g, _ =>
      let st' := markComp (pre ++ post) (mid.map Prod.fst)
      Word.loopRun (st'.take s.k ++ g.tgt.map (fun _ => (n, true)) ++ st'.drop s.k) (n + 1) w

/-- **The number of free loops** of a word on the strands `X` (whose strands meet the projectors of the source). -/
def Word.freeLoops (X : List L) (w : Word L S) : Option ℕ := Word.loopRun (X.map fun _ => (0, true)) 1 w

/-- The vertices of a word are admissible for the colours `ν`. -/
def Word.VertexAdm (ν : L → ℕ) (w : Word L S) : Prop :=
  ∀ s ∈ w, match s.g with
    | .V x y e | .W x y e => Adm (ν x) (ν y) (ν e)
    | _ => True

/-- The coupons absorb the projectors of their legs. -/
def CouponProj (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) : Prop :=
  ∀ c, projOn a ν (S.tgt c) * D c * projOn a ν (S.src c) = D c

/-- **Bridge (i), numeric generators**: the projector-free evaluation of a word is `evalWordQ` of its translation,
with the crossing coefficient of the sense `σ`. -/
theorem evalRaw_eq_evalWordQ (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (σ : Sense)
    {X : List L} {w : Word L S} {G : List TemperleyLieb.Gen} (h : Word.toGen ν σ X w = some G) :
    Word.evalRawFrom a ν D X w = evalWordQ a (σ.coef a) G := by
  sorry

/-- **Bridge (i), band words**: the projector-free evaluation of a closed word is `BWord.eval` of its translation. -/
theorem evalRaw_eq_bandEval [Inhabited L] (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k))
    {w : Word L S} {b : BWord L} (hw : Word.Typed w [] []) (h : Word.toBand w = some b) :
    Word.evalRawFrom a ν D [] w = BWord.eval a ν b := by
  sorry

/-- **Bridge (ii)**: for a word typed `X → Y` with no free loop, admissible vertices and coupons that absorb the
projectors of their legs, the engine's evaluation is the projector-free one between the projectors of `Y` and `X`. -/
theorem eval_eq_evalRaw (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponProj a ν D)
    (hlev : ∀ ℓ, Level a (ν ℓ)) {X Y : List L} {w : Word L S} (hw : Word.Typed w X Y)
    (hfree : Word.freeLoops X w = some 0) (hadm : Word.VertexAdm ν w) :
    Word.eval a ν D X w = projOn a ν Y * Word.evalRawFrom a ν D X w * projOn a ν X := by
  sorry

section literal

/-- The signature with no coupons. -/
def Sig.empty (L : Type) : Sig L := ⟨Empty, Empty.elim, Empty.elim⟩

/-- A free loop: a cup closed by a cap. -/
def loopWord : Word Unit (Sig.empty Unit) := sl 0 (.cup ()) ++ sl 0 (.cap ())

/-- The parameter `a = 2` over `ℚ`. -/
def aTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- **The card's literal bridge is false**: the free loop of colour 2 translates to the numeric word
`[cap 0 2, cup 0 2]`, whose `evalWordQ` (the loop value `δ²`) differs from the engine's evaluation (`chebD 2`) at
`a = 2`; the loop is a free loop, which the hypothesis of `eval_eq_evalRaw` excludes. -/
theorem bridge_literal_false :
    Word.toGen (fun _ => 2) .pos [] loopWord = some [TemperleyLieb.Gen.cap 0 2, TemperleyLieb.Gen.cup 0 2] ∧
    Word.freeLoops [] loopWord = some 1 ∧
    Word.eval aTwo (fun _ => 2) Empty.elim [] loopWord ≠
      evalWordQ aTwo (aTwo : ℚ) [TemperleyLieb.Gen.cap 0 2, TemperleyLieb.Gen.cup 0 2] := by
  sorry

end literal

end Lightlike.Engine
