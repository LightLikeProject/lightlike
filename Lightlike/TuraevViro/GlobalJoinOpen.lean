import Lightlike.TuraevViro.Star33Opening

/-!
# Opening a network at a slot in any position

`PassesAt n n' Z`: the operator `Z` maps its first `n` strands to `n'` strands and passes the others
(`Z * sh n Y = sh n' Y * Z`). A creation operator of `m` strands is `PassesAt 0 m` (`passesAt_zero_iff`). The property
is stable under products, shifts and added strands, and holds for rainbows of cups and caps, the trivalent vertices
and the bundle crossings (`passesAt_nestCup`, `passesAt_nestCap`, `passesAt_sh_Vop`, `passesAt_sh_Wop`,
`passesAt_bundleX`).

**The slot moved to the left end** (`sh_mul_eq_rotInv`): for a creation operator `B` of `w` strands and an operator `Z`
on the `n` strands at position `p` (`p + n ≤ w`) with `n'` output strands,
`sh p Z * B = rotInv p (w + n' - n) (Z * rot p B)`: the `p` strands left of the slot are bent to the right end of `B`
(`rot`), `Z` then acts on the first strands, and the bend is undone above it (`rotInv`). Two zigzags, no rotation over
the point at infinity, and nothing about the position `p` beyond `p + n ≤ w`.
-/

open Finset

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **`Z` maps its first `n` strands to `n'` strands and passes the others.** -/
def PassesAt (n n' : ℕ) (Z : Module.End k (ModelSpace k)) : Prop := ∀ Y, Z * sh n Y = sh n' Y * Z

lemma passesAt_zero_iff {m : ℕ} {B : Module.End k (ModelSpace k)} : PassesAt 0 m B ↔ IsCreation m B := by
  simp only [PassesAt, IsCreation, sh_zero_left]

lemma PassesAt.mul {n m l : ℕ} {Z Z' : Module.End k (ModelSpace k)} (h : PassesAt n m Z) (h' : PassesAt m l Z') :
    PassesAt n l (Z' * Z) := by
  intro Y
  rw [mul_assoc, h Y, ← mul_assoc, h' Y, mul_assoc]

lemma PassesAt.add {n n' : ℕ} {Z : Module.End k (ModelSpace k)} (h : PassesAt n n' Z) (t : ℕ) :
    PassesAt (n + t) (n' + t) Z := by
  intro Y
  rw [← sh_sh n t, h, sh_sh]

lemma PassesAt.sh {n n' : ℕ} {Z : Module.End k (ModelSpace k)} (h : PassesAt n n' Z) (p : ℕ) :
    PassesAt (p + n) (p + n') (sh p Z) := by
  intro Y
  rw [← sh_sh p n, ← sh_mul, h, sh_mul, sh_sh]

lemma passesAt_one (n : ℕ) : PassesAt n n (1 : Module.End k (ModelSpace k)) := fun Y => by simp

lemma passesAt_nestCup (q : kˣ) (l i : ℕ) : PassesAt l (l + 2 * i) (nestCup q l i : Module.End k (ModelSpace k)) :=
  fun Y => nestCup_comm_sh q le_rfl Y i

lemma passesAt_nestCap (q : kˣ) (l i : ℕ) : PassesAt (l + 2 * i) l (nestCap q l i : Module.End k (ModelSpace k)) :=
  fun Y => nestCap_comm_sh q le_rfl Y i

lemma passesAt_sh_Vop (q : kˣ) (p : ℕ) {a b e : ℕ} (hea : e ≤ a) (heb : e ≤ b) :
    PassesAt (p + (a + b - 2 * e)) (p + (a + b)) (sh p (Vop q a b e) : Module.End k (ModelSpace k)) :=
  sh_Vop_comm_sh q p hea heb

lemma passesAt_sh_Wop (q : kˣ) (p : ℕ) {a b e : ℕ} (hea : e ≤ a) (heb : e ≤ b) :
    PassesAt (p + (a + b)) (p + (a + b - 2 * e)) (sh p (Wop q a b e) : Module.End k (ModelSpace k)) :=
  sh_Wop_comm_sh q p hea heb

lemma passesAt_bundleX (a : kˣ) (s m n : ℕ) :
    PassesAt (s + m + n) (s + m + n) (bundleX (a : k) (eA a) s m n : Module.End k (ModelSpace k)) :=
  fun Y => bundleX_comm_sh a s m n le_rfl Y

/-- A rainbow of caps at position `w` past an operator on the strands left of it. -/
lemma sh_mul_nestCap {n n' p w : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : PassesAt n n' Z) (hpw : p + n ≤ w)
    (q : kˣ) (i : ℕ) : sh p Z * nestCap q w i = nestCap q (w + n' - n) i * sh p Z := by
  have h := (hZ.sh p) (sh (w - p - n) (nestCap q 0 i))
  rw [sh_sh, sh_sh, show p + n + (w - p - n) = w by omega, sh_nestCap, sh_nestCap, zero_add, zero_add,
    show p + n' + (w - p - n) = w + n' - n by omega] at h
  exact h

/-- **The slot moved to the left end**: an operator `Z` on the `n` strands at position `p` of the output of a creation
operator `B` of `w` strands is `Z` on the first strands of `B` with the `p` strands before it bent to the right end,
the bend undone above `Z`. -/
theorem sh_mul_eq_rotInv (q : kˣ) {n n' p w : ℕ} {Z B : Module.End k (ModelSpace k)} (hZ : PassesAt n n' Z)
    (hB : PassesAt 0 w B) (hpw : p + n ≤ w) :
    sh p Z * B = rotInv q p (w + n' - n) (Z * rot q p B) := by
  have hB' := passesAt_zero_iff.mp hB
  conv_lhs => rw [← rotInv_rot q hB' p (by omega)]
  simp only [rotInv, ← mul_assoc]
  rw [sh_mul_nestCap hZ hpw q p, mul_assoc (nestCap q _ p), ← sh_mul]

/-- **Closed value at a slot in any position**: the closed value of `A * sh p Z * B` is that of `A` on the word with
`Z` acting on the first strands. -/
theorem closedVal_sh_eq_rotInv (q : kˣ) {n n' p w : ℕ} {A Z B : Module.End k (ModelSpace k)} (hZ : PassesAt n n' Z)
    (hB : PassesAt 0 w B) (hpw : p + n ≤ w) :
    closedVal (A * sh p Z * B) = closedVal (A * rotInv q p (w + n' - n) (Z * rot q p B)) := by
  rw [mul_assoc, sh_mul_eq_rotInv q hZ hB hpw]

end Lightlike.TemperleyLieb
