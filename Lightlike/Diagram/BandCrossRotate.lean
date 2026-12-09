import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.TemperleyLieb.CrossingRotateCap

/-!
# A crossing turned by a band cup or cap, in band words

A crossing next to a cup or a cap of a band word can be turned around it: the crossing with one leg of the cup (or
cap) becomes the crossing with its other leg, on the other side, with the opposite sense. On the bands
`l₁ ++ …` with the crossing at band position `i = l₁.length` (the head of a word acts last):

* **the cup rotation** (`BWord.evalFrom_crossCupRot`, `BWord.eval_crossCupRot`): on the bands `l₁ ++ b :: l₂`,
  `[X i d, cup (i+1) ℓ]` (the band `b` crosses the left leg of the cup) is `[X (i+1) (!d), cup i ℓ]` (the right leg
  of the cup crosses `b`), from `bundleX_nestCup_rotate` and `bundleX_inv_nestCup_rotate`;
* **the cap rotation** (`BWord.evalFrom_crossCapRot`, `BWord.eval_crossCapRot`): on the bands
  `l₁ ++ b :: e :: b' :: l₂` with `ν b' = ν b`, `[cap (i+1), X i d]` (the band `e` crosses `b`, which the cap then
  closes with `b'`) is `[cap i, X (i+1) (!d)]` (`b'` crosses `e`, then the cap closes `b` with `b'`), from
  `nestCap_bundleX_rotate` and `nestCap_bundleX_inv_rotate`;
* the same moves read backwards (`BWord.eval_crossCupRot'`, `BWord.eval_crossCapRot'`):
  `[X (i+1) d, cup i ℓ]` is `[X i (!d), cup (i+1) ℓ]`, and `[cap i, X (i+1) d]` is `[cap (i+1), X i (!d)]`.

`d = true` is the direct crossing, `d = false` the inverse one. Each move has the same bands on both sides, so it is a
rewrite inside any word (`BWord.eval_rewrite`). There is no hypothesis on the level or on `chebD`: crossings, cups and
caps are exact. Two rotations in a row keep the crossing sense (a half turn).

Use beyond any single computation: before comparing two band-word drawings of one network (spin networks, Turaev–Viro
and Crane–Yetter state sums), either drawing may have its crossings turned around band maxima and minima, anywhere in
the word, with no scalar.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

section Rotations

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-! ### The cup rotation -/

/-- **Cup rotation, bands**: `[X i d, cup (i+1) ℓ]` and `[X (i+1) (!d), cup i ℓ]` have the same bands from
`l₁ ++ b :: l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_crossCupRot (b ℓ : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ b :: l₂) [.X i d, .cup (i + 1) ℓ] =
      BWord.bandsFrom (l₁ ++ b :: l₂) [.X (i + 1) (!d), .cup i ℓ] := by
  subst hi; box_simp

/-- **Cup rotation**: `[X i d, cup (i+1) ℓ]` is `[X (i+1) (!d), cup i ℓ]` on the bands `l₁ ++ b :: l₂`, `i = |l₁|`:
the band `b` crossing the left leg of the cup `ℓ` is the right leg crossing `b`, with the opposite sense. -/
theorem BWord.evalFrom_crossCupRot (b ℓ : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.evalFrom a ν (l₁ ++ b :: l₂) [.X i d, .cup (i + 1) ℓ] =
      BWord.evalFrom a ν (l₁ ++ b :: l₂) [.X (i + 1) (!d), .cup i ℓ] := by
  subst hi
  cases d
  · box_simp; exact bundleX_inv_nestCup_rotate a _ _ _
  · box_simp; exact bundleX_nestCup_rotate a _ _ _

/-! ### The cap rotation -/

/-- **Cap rotation, bands**: `[cap (i+1), X i d]` and `[cap i, X (i+1) (!d)]` have the same bands from
`l₁ ++ b :: e :: b' :: l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_crossCapRot (b e b' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ b :: e :: b' :: l₂) [.cap (i + 1), .X i d] =
      BWord.bandsFrom (l₁ ++ b :: e :: b' :: l₂) [.cap i, .X (i + 1) (!d)] := by
  subst hi; box_simp

/-- **Cap rotation**: `[cap (i+1), X i d]` is `[cap i, X (i+1) (!d)]` on the bands `l₁ ++ b :: e :: b' :: l₂` with
`ν b' = ν b`, `i = |l₁|`: the band `e` crossing `b` before the cap closes `b` with `b'` is `b'` crossing `e` before
the cap closes `b` with `b'`, with the opposite sense. -/
theorem BWord.evalFrom_crossCapRot (b e b' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (hb : ν b' = ν b) :
    BWord.evalFrom a ν (l₁ ++ b :: e :: b' :: l₂) [.cap (i + 1), .X i d] =
      BWord.evalFrom a ν (l₁ ++ b :: e :: b' :: l₂) [.cap i, .X (i + 1) (!d)] := by
  subst hi
  cases d
  · box_simp; rw [hb]; exact nestCap_bundleX_inv_rotate a _ _ _
  · box_simp; rw [hb]; exact nestCap_bundleX_rotate a _ _ _

/-! ### Rewrites inside any word -/

/-- **Cup rotation in any word**: `eval (A ++ [X i d, cup (i+1) ℓ] ++ B) = eval (A ++ [X (i+1) (!d), cup i ℓ] ++ B)`
for every `B` ending on the bands `l₁ ++ b :: l₂`, `i = |l₁|`. -/
theorem BWord.eval_crossCupRot (b ℓ : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ b :: l₂)) :
    BWord.eval a ν (A ++ [.X i d, .cup (i + 1) ℓ] ++ B) = BWord.eval a ν (A ++ [.X (i + 1) (!d), .cup i ℓ] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_crossCupRot l₁ l₂ b ℓ d hi)
    (BWord.evalFrom_crossCupRot a ν l₁ l₂ b ℓ d hi) A hB

/-- **Cup rotation in any word, read backwards**: `[X (i+1) d, cup i ℓ]` is `[X i (!d), cup (i+1) ℓ]`. -/
theorem BWord.eval_crossCupRot' (b ℓ : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ b :: l₂)) :
    BWord.eval a ν (A ++ [.X (i + 1) d, .cup i ℓ] ++ B) = BWord.eval a ν (A ++ [.X i (!d), .cup (i + 1) ℓ] ++ B) := by
  simpa using (BWord.eval_crossCupRot a ν l₁ l₂ b ℓ (!d) hi A hB).symm

/-- **Cap rotation in any word**: `eval (A ++ [cap (i+1), X i d] ++ B) = eval (A ++ [cap i, X (i+1) (!d)] ++ B)` for
every `B` ending on the bands `l₁ ++ b :: e :: b' :: l₂` with `ν b' = ν b`, `i = |l₁|`. -/
theorem BWord.eval_crossCapRot (b e b' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (hb : ν b' = ν b)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ b :: e :: b' :: l₂)) :
    BWord.eval a ν (A ++ [.cap (i + 1), .X i d] ++ B) = BWord.eval a ν (A ++ [.cap i, .X (i + 1) (!d)] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_crossCapRot l₁ l₂ b e b' d hi)
    (BWord.evalFrom_crossCapRot a ν l₁ l₂ b e b' d hi hb) A hB

/-- **Cap rotation in any word, read backwards**: `[cap i, X (i+1) d]` is `[cap (i+1), X i (!d)]`. -/
theorem BWord.eval_crossCapRot' (b e b' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (hb : ν b' = ν b)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ b :: e :: b' :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .X (i + 1) d] ++ B) = BWord.eval a ν (A ++ [.cap (i + 1), .X i (!d)] ++ B) := by
  simpa using (BWord.eval_crossCapRot a ν l₁ l₂ b e b' (!d) hi hb A hB).symm

end Rotations

end Lightlike.TemperleyLieb
