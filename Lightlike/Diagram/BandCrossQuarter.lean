import Mathlib
import Lightlike.Diagram.BandZigzag
import Lightlike.Diagram.BandCrossRotate
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# A crossing turned a quarter

A crossing of two bands `b`, `e` can be turned a quarter without a bend next to it: a zigzag on its right input
(`BWord.eval_zigR`), the crossing moved past the zigzag's cap (`BWord.evalFrom_crossCapComm`), and the cup rotation
(`BWord.eval_crossCupRot`) give

* `BWord.eval_crossQuarter`: `[X i d]` is `[cap (i+2), X (i+1) (!d), cup i e]` on the bands `l₁ ++ b :: e :: l₂`,
  `i = |l₁|`, in any word, with no condition on the widths.

The crossing sense flips; two quarter turns turn the crossing half way round with its sense kept, three turn it a
quarter the other way. On the way: `bundleX_inv_comm_sh` (an inverse bundle crossing commutes with the operators
translated beyond its strands) and `BWord.evalFrom_crossCapComm` (a crossing and a cap wholly to its right commute).

For: putting two drawings of one network into the same crossing frames before comparing their maps (`BWord.map`
records the port order of every crossing), whatever bends the drawings have next to their crossings.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- **An inverse bundle crossing commutes with the operators translated beyond its strands**: the inverse of
`bundleX_comm_sh`. -/
theorem bundleX_inv_comm_sh (a : kˣ) (s m n : ℕ) {t : ℕ} (ht : s + m + n ≤ t) (Y : Module.End k (ModelSpace k)) :
    bundleX ((a : k)⁻¹) (eA a) s n m * sh t Y = sh t Y * bundleX ((a : k)⁻¹) (eA a) s n m := by
  have hc := bundleX_comm_sh a s m n ht Y
  calc bundleX ((a : k)⁻¹) (eA a) s n m * sh t Y
      = bundleX ((a : k)⁻¹) (eA a) s n m * sh t Y *
          (bundleX (a : k) (eA a) s m n * bundleX ((a : k)⁻¹) (eA a) s n m) := by
        rw [bundleX_mul_inv, mul_one]
    _ = bundleX ((a : k)⁻¹) (eA a) s n m * (bundleX (a : k) (eA a) s m n * sh t Y) *
          bundleX ((a : k)⁻¹) (eA a) s n m := by rw [hc]; simp only [mul_assoc]
    _ = sh t Y * bundleX ((a : k)⁻¹) (eA a) s n m := by
        rw [← mul_assoc, bundleX_inv_mul, one_mul]

section Quarter

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-- **A crossing and a cap to its right, bands**: `[X i d, cap (i+2)]` and `[cap (i+2), X i d]` have the same bands
from `l₁ ++ b :: e :: c :: c' :: l₂`. -/
theorem BWord.bandsFrom_crossCapComm (b e c c' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ b :: e :: c :: c' :: l₂) [.X i d, .cap (i + 2)] =
      BWord.bandsFrom (l₁ ++ b :: e :: c :: c' :: l₂) [.cap (i + 2), .X i d] := by
  subst hi; box_simp

/-- **A crossing and a cap to its right commute**: `[X i d, cap (i+2)]` is `[cap (i+2), X i d]` on the bands
`l₁ ++ b :: e :: c :: c' :: l₂`, `i = |l₁|`. -/
theorem BWord.evalFrom_crossCapComm (b e c c' : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.evalFrom a ν (l₁ ++ b :: e :: c :: c' :: l₂) [.X i d, .cap (i + 2)] =
      BWord.evalFrom a ν (l₁ ++ b :: e :: c :: c' :: l₂) [.cap (i + 2), .X i d] := by
  subst hi
  have hcap : ∀ t, (nestCap (a ^ 2) t (ν c) : Module.End k (ModelSpace k)) = sh t (nestCap (a ^ 2) 0 (ν c)) := by
    intro t; rw [sh_nestCap, zero_add]
  cases d
  · box_simp
    rw [Nat.add_comm (ν e) (ν b), hcap]
    exact bundleX_inv_comm_sh a _ (ν e) (ν b) (by omega) _
  · box_simp
    rw [Nat.add_comm (ν e) (ν b), hcap]
    exact bundleX_comm_sh a _ (ν b) (ν e) (by omega) _

/-- **Quarter turn, bands**: `[X i d]` and `[cap (i+2), X (i+1) (!d), cup i e]` have the same bands from
`l₁ ++ b :: e :: l₂`. -/
theorem BWord.bandsFrom_crossQuarter (b e : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ b :: e :: l₂) [.X i d] =
      BWord.bandsFrom (l₁ ++ b :: e :: l₂) [.cap (i + 2), .X (i + 1) (!d), .cup i e] := by
  subst hi; box_simp

/-- **A crossing turned a quarter**: `[X i d]` is `[cap (i+2), X (i+1) (!d), cup i e]` on the bands
`l₁ ++ b :: e :: l₂`, `i = |l₁|`: a zigzag on the right input, the crossing past its cap, the cup rotation. -/
theorem BWord.evalFrom_crossQuarter (b e : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) [.X i d] =
      BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) [.cap (i + 2), .X (i + 1) (!d), .cup i e] := by
  have hbs : l₁ ++ b :: e :: l₂ = (l₁ ++ [b]) ++ e :: l₂ := by simp
  have hl : (l₁ ++ [b]).length = i + 1 := by simp [hi]
  have hz := BWord.evalFrom_rewrite a ν (BWord.bandsFrom_zigR (l₁ ++ [b]) l₂ e hl)
    (BWord.evalFrom_zigR a ν (l₁ ++ [b]) l₂ e hl) [.X i d]
  rw [← hbs] at hz
  have hu : BWord.bandsFrom (l₁ ++ b :: e :: l₂) [.cup (i + 1) e] = some (l₁ ++ b :: e :: e :: e :: l₂) := by
    subst hi; box_simp
  have hc := BWord.evalFrom_crossCapComm a ν l₁ l₂ b e e e d hi
  have hr := BWord.evalFrom_rewrite a ν (BWord.bandsFrom_crossCupRot l₁ (e :: l₂) b e d hi)
    (BWord.evalFrom_crossCupRot a ν l₁ (e :: l₂) b e d hi) [.cap (i + 2)]
  calc BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) [.X i d]
      = BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) ([.X i d, .cap (i + 2)] ++ [.cup (i + 1) e]) := by
        simpa using hz.symm
    _ = BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) ([.cap (i + 2), .X i d] ++ [.cup (i + 1) e]) := by
        rw [BWord.evalFrom_append a ν _ hu, BWord.evalFrom_append a ν _ hu, hc]
    _ = BWord.evalFrom a ν (l₁ ++ b :: e :: l₂) [.cap (i + 2), .X (i + 1) (!d), .cup i e] := by
        simpa using hr

/-- **A crossing turned a quarter, in any word**: `eval (A ++ [X i d] ++ B) = eval (A ++ [cap (i+2), X (i+1) (!d),
cup i e] ++ B)` for every `B` ending on the bands `l₁ ++ b :: e :: l₂`, `i = |l₁|`. -/
theorem BWord.eval_crossQuarter (b e : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ b :: e :: l₂)) :
    BWord.eval a ν (A ++ [.X i d] ++ B) = BWord.eval a ν (A ++ [.cap (i + 2), .X (i + 1) (!d), .cup i e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_crossQuarter l₁ l₂ b e d hi)
    (BWord.evalFrom_crossQuarter a ν l₁ l₂ b e d hi) A hB

end Quarter

/-- Non-vacuity: a closed crossing `[cap 0, cap 1, X 0 true, cup 1 1, cup 0 0]` and its quarter turn both close. -/
example : BWord.bands ([.cap 0, .cap 1, .X 0 true, .cup 1 1, .cup 0 (0 : ℕ)] : BWord ℕ) = some [] ∧
    BWord.bands ([.cap 0, .cap 1, .cap 2, .X 1 false, .cup 0 1, .cup 1 1, .cup 0 (0 : ℕ)] : BWord ℕ) = some [] := by
  decide

end Lightlike.TemperleyLieb
