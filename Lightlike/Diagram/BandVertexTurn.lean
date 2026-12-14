import Mathlib
import Lightlike.Diagram.BandBlockPass

/-!
# Vertices turned by a third of a turn in band words

A trivalent vertex of a band word (`BWord`, `BandWord.lean`) is drawn as a vertex `V i x y` (one band in from below,
two out above) or a dual vertex `W i e` (two in, one out); its three legs sit at the ports `0, 1, 2` counterclockwise
(`BandMap.lean`). A single box move of `BandBoxRewrite.lean` bends one leg and changes the kind; it moves every leg
by `0` or `+1` port from `V` to `W`, and by `0` or `+2` ports from `W` to `V`. The two remaining turns need three
moves each, and are proved here once, as identities of `bandsFrom` and `evalFrom` at band position `i = l₁.length`
and as rewrites inside any word:

* **`V` to `W`, two ports on** (`BWord.eval_turnVW`): `[V i e y]` on the bands `l₁ ++ x :: l₂` is
  `[cap i, W (i + 1) x, cup (i + 2) e, cup (i + 1) y]`, the dual vertex joining `y`, `e` into `x`;
* **`W` to `V`, one port on** (`BWord.eval_turnWV`): `[W i e]` on the bands `l₁ ++ x :: y :: l₂` is
  `[cap (i + 1), cap (i + 2), V (i + 1) y x, cup i e]`, the vertex splitting `e` into `y`, `x`.

No scalar. The hypotheses are those of the box moves: parity and the triangle conditions at the vertex, and
`chebD (loopVal (a ^ 2)) j ≠ 0` below the largest of the three widths; no level hypothesis, so both turns hold at a
root of unity for every admissible colouring.

Use beyond any single computation: two drawings of one spin network or state sum (Turaev–Viro, Crane–Yetter) whose
vertices sit at different rotations have different maps (`BWord.map` records the kind and the port of each leg); these
turns, with the single box moves, bring every vertex of one drawing to the rotation of the other.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

section Turns

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-! ### `V` to `W`, two ports on -/

/-- **`V` turned to `W`, bands**: `[cap i, W (i + 1) x, cup (i + 2) e, cup (i + 1) y]` and `[V i e y]` have the same
bands from `l₁ ++ x :: l₂`. -/
theorem BWord.bandsFrom_turnVW (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: l₂) [.cap i, .W (i + 1) x, .cup (i + 2) e, .cup (i + 1) y] =
      BWord.bandsFrom (l₁ ++ x :: l₂) [.V i e y] := by
  subst hi; box_simp

/-- **`V` turned to `W`, two ports on**: the vertex splitting `x` into `e`, `y` is the dual vertex joining `y`, `e`
into `x` with its legs bent, on the bands `l₁ ++ x :: l₂`, `i = |l₁|`: three box moves (`W2`, `V1`, `W2`). -/
theorem BWord.evalFrom_turnVW (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e) (he : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: l₂) [.cap i, .W (i + 1) x, .cup (i + 2) e, .cup (i + 1) y] =
      BWord.evalFrom a ν (l₁ ++ x :: l₂) [.V i e y] := by
  subst hi
  obtain ⟨m, hm⟩ := hp
  have hB : BWord.bandsFrom (l₁ ++ x :: l₂) [.cup (l₁.length + 1) y] = some (l₁ ++ x :: y :: y :: l₂) := by
    box_simp
  have hB' : BWord.bandsFrom (l₁ ++ x :: l₂) [.cup (l₁.length + 1) y] =
      some ((l₁ ++ [x]) ++ y :: y :: l₂) := by rw [hB]; simp
  have hl : (l₁ ++ [x]).length = l₁.length + 1 := by simp
  -- `V i e y` is `W i e` over a cup (`W2`)
  have s1 := BWord.evalFrom_boxW2 a ν l₁ l₂ x y e rfl ⟨m, hm⟩ (by omega) (by omega) (by omega)
    (fun j hj => hd j (lt_max_of_lt_right (lt_max_of_lt_left hj)))
  -- `W i e` is a cap over `V (i + 1) x e` (`V1`)
  have s2 := BWord.evalFrom_rewrite_mid a ν hB (BWord.bandsFrom_boxV1 l₁ (y :: l₂) x e y rfl)
    (BWord.evalFrom_boxV1 a ν l₁ (y :: l₂) x e y rfl ⟨m, by omega⟩ (by omega) (by omega) (by omega)
      (fun j hj => hd j (lt_max_of_lt_left hj))) []
  -- `V (i + 1) x e` is `W (i + 1) x` over a cup (`W2`)
  have s3 := BWord.evalFrom_rewrite_mid a ν hB' (BWord.bandsFrom_boxW2 (l₁ ++ [x]) (y :: l₂) y e x hl)
    (BWord.evalFrom_boxW2 a ν (l₁ ++ [x]) (y :: l₂) y e x hl ⟨m, by omega⟩ (by omega) (by omega) (by omega)
      (fun j hj => hd j (lt_max_of_lt_right (lt_max_of_lt_right hj)))) [.cap l₁.length]
  exact s3.trans (s2.trans s1)

/-! ### `W` to `V`, one port on -/

/-- **`W` turned to `V`, bands**: `[cap (i + 1), cap (i + 2), V (i + 1) y x, cup i e]` and `[W i e]` have the same
bands from `l₁ ++ x :: y :: l₂`. -/
theorem BWord.bandsFrom_turnWV (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.cap (i + 1), .cap (i + 2), .V (i + 1) y x, .cup i e] =
      BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; box_simp

/-- **`W` turned to `V`, one port on**: the dual vertex joining `x`, `y` into `e` is the vertex splitting `e` into `y`,
`x` with its legs bent, on the bands `l₁ ++ x :: y :: l₂`, `i = |l₁|`: three box moves (`V2`, `W1`, `V2`). -/
theorem BWord.evalFrom_turnWV (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e) (he : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.cap (i + 1), .cap (i + 2), .V (i + 1) y x, .cup i e] =
      BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi
  obtain ⟨m, hm⟩ := hp
  have hB2 : BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.cup l₁.length e] = some (l₁ ++ e :: e :: x :: y :: l₂) := by
    box_simp
  have hB2' : BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.cup l₁.length e] =
      some ((l₁ ++ [e]) ++ e :: x :: y :: l₂) := by rw [hB2]; simp
  have hl : (l₁ ++ [e]).length = l₁.length + 1 := by simp
  -- `W i e` is a cap over `V i e y` (`V2`)
  have s1 := BWord.evalFrom_boxV2 a ν l₁ l₂ e y x rfl ⟨m, by omega⟩ (by omega) (by omega) (by omega)
    (fun j hj => hd j (lt_max_of_lt_right (lt_max_of_lt_left hj)))
  -- `V i e y` is `W (i + 1) y` over a cup (`W1`)
  have s2 := BWord.evalFrom_rewrite a ν (BWord.bandsFrom_boxW1 l₁ (y :: l₂) e x y rfl)
    (BWord.evalFrom_boxW1 a ν l₁ (y :: l₂) e x y rfl ⟨m, by omega⟩ (by omega) (by omega) (by omega)
      (fun j hj => hd j (lt_max_of_lt_right (lt_max_of_lt_right hj)))) [.cap (l₁.length + 1)]
  -- `W (i + 1) y` is a cap over `V (i + 1) y x` (`V2`)
  have s3 := BWord.evalFrom_rewrite_mid a ν hB2' (BWord.bandsFrom_boxV2 (l₁ ++ [e]) (y :: l₂) y x e hl)
    (BWord.evalFrom_boxV2 a ν (l₁ ++ [e]) (y :: l₂) y x e hl ⟨m, by omega⟩ (by omega) (by omega) (by omega)
      (fun j hj => hd j (lt_max_of_lt_left hj))) [.cap (l₁.length + 1)]
  exact s3.trans (s2.trans s1)

/-! ### The two turns inside any word -/

theorem BWord.eval_turnVW (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e) (he : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .W (i + 1) x, .cup (i + 2) e, .cup (i + 1) y] ++ B) =
      BWord.eval a ν (A ++ [.V i e y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_turnVW l₁ l₂ x y e hi)
    (BWord.evalFrom_turnVW a ν l₁ l₂ x y e hi hp hx hy he hd) A hB

theorem BWord.eval_turnWV (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e) (he : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: y :: l₂)) :
    BWord.eval a ν (A ++ [.cap (i + 1), .cap (i + 2), .V (i + 1) y x, .cup i e] ++ B) =
      BWord.eval a ν (A ++ [.W i e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_turnWV l₁ l₂ x y e hi)
    (BWord.evalFrom_turnWV a ν l₁ l₂ x y e hi hp hx hy he hd) A hB

end Turns

/-- Non-vacuity: the turned dual vertex on the bands `[1, 1]` runs to the band `[2]`, like the vertex it replaces. -/
example : BWord.bandsFrom ([1, 1] : List ℕ) [.cap 1, .cap 2, .V 1 1 1, .cup 0 2] = some [2] := by decide

/-- Non-vacuity: the turned vertex on the band `[2]` runs to the bands `[1, 1]`, like the vertex it replaces. -/
example : BWord.bandsFrom ([2] : List ℕ) [.cap 0, .W 1 2, .cup 2 1, .cup 1 1] = some [1, 1] := by decide

end Lightlike.TemperleyLieb
