import Lightlike.TuraevViro.CraneYetterNet15jPeelFifth
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# The closure of the 15j ladder is the inverse crossing

The operator `net15j₅Open₅` left after the five rungs (`net15j₅Open₄_peel₄`), the crossing of `012` with `I 1` closed by
the caps and cups of the top part, is the inverse bundle crossing `X⁻(0; I 1, 012)` (`net15j₅Open₅_eq`). This is a
Temperley–Lieb identity on all inputs (`closure_bandCross`):

`N*(0, A) · sh_A (N*(0, A) · N*(A, b) · X(A + b; A, b)) · N(0, A) · N(b + A, A + b) = X⁻(0; b, A)`.

The proof: the cup of the band `012` straightens against its cap; the outer `b` cups of the rainbow turn the crossing
into the inverse crossing (`bundleX_nestCup_rotate`); the two remaining caps straighten against the cups.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The closed crossing is the inverse crossing**. -/
theorem closure_bandCross (a : kˣ) (A b : ℕ) :
    nestCap (a ^ 2) 0 A * sh A (nestCap (a ^ 2) 0 A * nestCap (a ^ 2) A b * bandCross a (A + b) A b) *
      nestCup (a ^ 2) 0 A * nestCup (a ^ 2) (b + A) (A + b) =
    (bundleX ((a : k)⁻¹) (eA a) 0 b A : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  have h1 : ∀ Z : Module.End k (ModelSpace k), bundleX (a : k) (eA a) (b + 2 * A) A b * (nestCup q 0 A * Z) =
      nestCup q 0 A * (bundleX (a : k) (eA a) b A b * Z) := fun Z => by
    have := nestCup_comm_sh (k := k) q (s := b) (l := 0) (Nat.zero_le _) (bundleX (a : k) (eA a) 0 A b) A
    rw [sh_bundleX, sh_bundleX] at this
    exact (push_aux this Z).symm
  have h5 : ∀ Z : Module.End k (ModelSpace k), bundleX (a : k) (eA a) b A b * (nestCup q (b + A + b) A * Z) =
      nestCup q (b + A + b) A * (bundleX (a : k) (eA a) b A b * Z) := fun Z => by
    have := bundleX_comm_sh (k := k) a b A b (t := b + A + b) le_rfl (nestCup q 0 A)
    rw [sh_nestCup, zero_add] at this
    exact push_aux this Z
  have h6 : ∀ Z : Module.End k (ModelSpace k), bundleX (a : k) (eA a) b A b * (nestCup q (b + A) b * Z) =
      bundleX ((a : k)⁻¹) (eA a) (b + b) b A * (nestCup q b b * Z) := fun Z => by
    rw [← mul_assoc, bundleX_nestCup_rotate a b A b, mul_assoc]
  have hX : (bundleX ((a : k)⁻¹) (eA a) (b + b) b A : Module.End k (ModelSpace k)) =
      sh (b + b) (bundleX ((a : k)⁻¹) (eA a) 0 b A) := (sh_bundleX_gen a _ _ _ _).symm
  have hslot : (nestCup q (b + A) (A + b) : Module.End k (ModelSpace k)) =
      nestCup q (b + A + b) A * nestCup q (b + A) b := by rw [← nestCup_add, add_comm b A]
  unfold bandCross
  rw [hslot, ← mul_one (nestCup q (b + A) b)]
  simp only [sh_mul, sh_nestCap, sh_bundleX_add, mul_assoc, zero_add]
  rw [show A + (A + b) = b + 2 * A by omega, h1,
    order_cup_cap q (l := 0) (i := A) (r := A + A) (j := b) (by omega),
    snakeT' q (l := 0) (n := A) (m := A) (by omega), show A + A - 2 * A = 0 by omega, h5, h6,
    capP_cup q (l := 0) (i := b) (s := A) (t := b + A + b) (m := A) (Nat.zero_le _) (by omega), hX,
    capP q (l := 0) (i := b) (s := 0) (t := b + b) le_rfl (by omega),
    snakeT q (l := 0) (n := b) (m := b) (by omega), snakeT q (l := 0) (n := A) (m := A) (by omega),
    Lightlike.TemperleyLieb.sh_zero_left, mul_one]

/-- **The closure of the 15j ladder**: `net15j₅Open₅ = X⁻(0; I 1, 012)`. -/
theorem net15j₅Open₅_eq (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15j₅Open₅ a J I : Module.End k (ModelSpace k)) = bundleX ((a : k)⁻¹) (eA a) 0 (I 1) (J {0, 1, 2}) := by
  unfold net15j₅Open₅; exact closure_bandCross a _ _

end Lightlike.TV
