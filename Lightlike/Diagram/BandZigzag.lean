import Mathlib
import Lightlike.Diagram.BandBoxRewrite

/-!
# A zigzag of a band straightens

A cup of a band `ℓ` next to the band `ℓ` itself, followed by a cap joining one leg of the cup to it, is the band `ℓ`
alone (the snake identity of a rainbow, `nestCap_shift_mul_nestCup`, `nestCap_mul_nestCup_shift`), on either side:

* `BWord.eval_zigR`: `[cap (i+1), cup i ℓ]` on the bands `l₁ ++ ℓ :: l₂` is nothing;
* `BWord.eval_zigL`: `[cap i, cup (i+1) ℓ]` on the bands `l₁ ++ ℓ :: l₂` is nothing;

in any word, `i = |l₁|`, with no condition on the widths. Read from right to left, these insert a bend pair on a band.

For: any isotopy of band words that needs a bend where there is none, such as turning a crossing whose legs are not
next to a cup or a cap (`BWord.eval_crossCupRot`, `eval_crossCapRot`), or straightening bends left over by a rewrite.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

section Zigzag

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-- **Zigzag to the right, bands**: `[cap (i+1), cup i ℓ]` leaves the bands `l₁ ++ ℓ :: l₂`. -/
theorem BWord.bandsFrom_zigR (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.cap (i + 1), .cup i ℓ] = BWord.bandsFrom (l₁ ++ ℓ :: l₂) [] := by
  subst hi; box_simp

/-- **Zigzag to the right**: `[cap (i+1), cup i ℓ]` is the identity on the bands `l₁ ++ ℓ :: l₂`. -/
theorem BWord.evalFrom_zigR (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.cap (i + 1), .cup i ℓ] = BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [] := by
  subst hi; box_simp
  exact nestCap_shift_mul_nestCup _ _ _

/-- **Zigzag to the left, bands**: `[cap i, cup (i+1) ℓ]` leaves the bands `l₁ ++ ℓ :: l₂`. -/
theorem BWord.bandsFrom_zigL (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.cap i, .cup (i + 1) ℓ] = BWord.bandsFrom (l₁ ++ ℓ :: l₂) [] := by
  subst hi; box_simp

/-- **Zigzag to the left**: `[cap i, cup (i+1) ℓ]` is the identity on the bands `l₁ ++ ℓ :: l₂`. -/
theorem BWord.evalFrom_zigL (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.cap i, .cup (i + 1) ℓ] = BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [] := by
  subst hi; box_simp
  exact nestCap_mul_nestCup_shift _ _ _

/-- **Zigzag to the right in any word**. -/
theorem BWord.eval_zigR (ℓ : L) {i : ℕ} (hi : l₁.length = i) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ ℓ :: l₂)) :
    BWord.eval a ν (A ++ [.cap (i + 1), .cup i ℓ] ++ B) = BWord.eval a ν (A ++ B) := by
  simpa using BWord.eval_rewrite a ν (BWord.bandsFrom_zigR l₁ l₂ ℓ hi) (BWord.evalFrom_zigR a ν l₁ l₂ ℓ hi) A hB

/-- **Zigzag to the left in any word**. -/
theorem BWord.eval_zigL (ℓ : L) {i : ℕ} (hi : l₁.length = i) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ ℓ :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .cup (i + 1) ℓ] ++ B) = BWord.eval a ν (A ++ B) := by
  simpa using BWord.eval_rewrite a ν (BWord.bandsFrom_zigL l₁ l₂ ℓ hi) (BWord.evalFrom_zigL a ν l₁ l₂ ℓ hi) A hB

end Zigzag

/-- Non-vacuity: a closed band with a zigzag closes, and so does the band without it. -/
example : BWord.bands ([.cap 0, .cap 1, .cup 0 (0 : ℕ), .cup 0 0] : BWord ℕ) = some [] ∧
    BWord.bands ([.cap 0, .cup 0 (0 : ℕ)] : BWord ℕ) = some [] := by decide

end Lightlike.TemperleyLieb
