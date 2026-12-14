import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.TemperleyLieb.FusionIdentity

/-!
# Projectors absorbed by vertices in band words

At a trivalent vertex of a spin network, the Jones–Wenzl projectors on its three bands are redundant: the vertex
operators `V_i` and `W_i` of `FusionIdentity.lean` already carry them. This file makes these absorptions rewrites of
band words (`BWord`, `BandWord.lean`), at band position `i = l₁.length` of the bands `l₁ ++ … ++ l₂`:

* **the projector on the merged band** (`BWord.eval_jwAbsorbW`, `BWord.eval_jwAbsorbV`): a projector `jw i` on the
  band that a dual vertex `W i e` produces, or on the band that a vertex `V i x y` splits, is absorbed by the vertex
  (`p W = W`, `V p = V`);
* **the projectors on the two legs** (`BWord.eval_jwAbsorbQV`, `BWord.eval_jwAbsorbWQ`): the projector pair
  `jw i, jw (i + 1)` on the two bands that `V i x y` produces, or on the two bands that `W i e` joins, is absorbed
  (`Q V = V`, `W Q = W`).

Each is an identity of `bandsFrom` and `evalFrom`, and a rewrite `eval (A ++ p ++ B) = eval (A ++ p' ++ B)` inside any
word, with no scalar. The hypotheses are those of the idempotents: `chebD (loopVal (a ^ 2)) j ≠ 0` below the width of the
merged band (`p W = W`, `V p = V`, with parity and the triangle conditions at the vertex) or below the larger leg width
(`Q V = V`, `W Q = W`); no level hypothesis, so all four hold at a root of unity for every admissible colouring.

Use beyond any single computation: two drawings of one spin network or state sum (Turaev–Viro, Crane–Yetter) often
differ by projectors drawn on some vertex bands and not on others; these rewrites remove them before the drawings are
compared.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

section Absorb

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-! ### The projector on the merged band -/

/-- **`p W = W`, bands**: `[jw i, W i e]` and `[W i e]` have the same bands from `l₁ ++ x :: y :: l₂`. -/
theorem BWord.bandsFrom_jwAbsorbW (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.jw i, .W i e] = BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; box_simp

/-- **`p W = W`**: a projector on the band that a dual vertex produces is absorbed, on the bands
`l₁ ++ x :: y :: l₂`, `i = |l₁|` (`jwAt_mul_Wop`). -/
theorem BWord.evalFrom_jwAbsorbW (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν e → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.jw i, .W i e] =
      BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; box_simp
  obtain ⟨m, hm⟩ := hp
  have hp := jwAt_idem (k := k) (a ^ 2) (c := ν e) (N := ν e) le_rfl hd
  have h : jwAt (a ^ 2) 0 (ν e) * Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) =
      Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) := by
    unfold Wop; rw [show ν x + ν y - 2 * ((ν x + ν y - ν e) / 2) = ν e by omega, ← mul_assoc, ← mul_assoc, hp]
  have h' := congrArg (sh (bandStrands ν l₁)) h
  rw [sh_mul, sh_jwAt, zero_add] at h'
  exact h'

/-- **`V p = V`, bands**: `[V i x y, jw i]` and `[V i x y]` have the same bands from `l₁ ++ e :: l₂`. -/
theorem BWord.bandsFrom_jwAbsorbV (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ e :: l₂) [.V i x y, .jw i] = BWord.bandsFrom (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi; box_simp

/-- **`V p = V`**: a projector on the band that a vertex splits is absorbed, on the bands `l₁ ++ e :: l₂`,
`i = |l₁|` (`Vop_mul_jwAt`). -/
theorem BWord.evalFrom_jwAbsorbV (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν e → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ e :: l₂) [.V i x y, .jw i] = BWord.evalFrom a ν (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi; box_simp
  obtain ⟨m, hm⟩ := hp
  have hp := jwAt_idem (k := k) (a ^ 2) (c := ν e) (N := ν e) le_rfl hd
  have h : Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) * jwAt (a ^ 2) 0 (ν e) =
      Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) := by
    unfold Vop; rw [show ν x + ν y - 2 * ((ν x + ν y - ν e) / 2) = ν e by omega, mul_assoc, hp]
  have h' := congrArg (sh (bandStrands ν l₁)) h
  rw [sh_mul, sh_jwAt, zero_add] at h'
  exact h'

/-! ### The projectors on the two legs -/

/-- **`Q V = V`, bands**: `[jw i, jw (i + 1), V i x y]` and `[V i x y]` have the same bands from `l₁ ++ e :: l₂`. -/
theorem BWord.bandsFrom_jwAbsorbQV (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ e :: l₂) [.jw i, .jw (i + 1), .V i x y] =
      BWord.bandsFrom (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi; box_simp

/-- **`Q V = V`**: the projectors on the two legs of a vertex are absorbed, on the bands `l₁ ++ e :: l₂`,
`i = |l₁|` (`Qab_mul_Vop`). -/
theorem BWord.evalFrom_jwAbsorbQV (x y e : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ e :: l₂) [.jw i, .jw (i + 1), .V i x y] =
      BWord.evalFrom a ν (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi; box_simp
  have hQ := Qab_idem (k := k) (a ^ 2) (ν x) (ν y) hd
  have h : Qab (a ^ 2) (ν x) (ν y) * Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) =
      Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) := by
    unfold Vop; rw [← mul_assoc, ← mul_assoc, hQ]
  have h' := congrArg (sh (bandStrands ν l₁)) h
  rw [Qab, sh_mul, sh_mul, sh_jwAt, sh_jwAt, zero_add, add_comm (ν x) (bandStrands ν l₁)] at h'
  simpa only [mul_assoc] using h'

/-- **`W Q = W`, bands**: `[W i e, jw i, jw (i + 1)]` and `[W i e]` have the same bands from
`l₁ ++ x :: y :: l₂`. -/
theorem BWord.bandsFrom_jwAbsorbWQ (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e, .jw i, .jw (i + 1)] =
      BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; box_simp

/-- **`W Q = W`**: the projectors on the two bands that a dual vertex joins are absorbed, on the bands
`l₁ ++ x :: y :: l₂`, `i = |l₁|` (`Wop_mul_Qab`). -/
theorem BWord.evalFrom_jwAbsorbWQ (x y e : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e, .jw i, .jw (i + 1)] =
      BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; box_simp
  have hQ := Qab_idem (k := k) (a ^ 2) (ν x) (ν y) hd
  have h : Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) * Qab (a ^ 2) (ν x) (ν y) =
      Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) := by
    unfold Wop; rw [mul_assoc, hQ]
  have h' := congrArg (sh (bandStrands ν l₁)) h
  rw [Qab, sh_mul, sh_mul, sh_jwAt, sh_jwAt, zero_add, add_comm (ν x) (bandStrands ν l₁)] at h'
  simpa only [mul_assoc] using h'

/-! ### The four absorptions inside any word

For every word `A` on top and every word `B` below ending on the bands of the vertex. The bands stay the same by
`BWord.bands_rewrite` with the `bandsFrom_jwAbsorb…` lemma. -/

theorem BWord.eval_jwAbsorbW (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν e → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: y :: l₂)) :
    BWord.eval a ν (A ++ [.jw i, .W i e] ++ B) = BWord.eval a ν (A ++ [.W i e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbW l₁ l₂ x y e hi)
    (BWord.evalFrom_jwAbsorbW a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_jwAbsorbV (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν e → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ e :: l₂)) :
    BWord.eval a ν (A ++ [.V i x y, .jw i] ++ B) = BWord.eval a ν (A ++ [.V i x y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbV l₁ l₂ x y e hi)
    (BWord.evalFrom_jwAbsorbV a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_jwAbsorbQV (x y e : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ e :: l₂)) :
    BWord.eval a ν (A ++ [.jw i, .jw (i + 1), .V i x y] ++ B) = BWord.eval a ν (A ++ [.V i x y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbQV l₁ l₂ x y e hi)
    (BWord.evalFrom_jwAbsorbQV a ν l₁ l₂ x y e hi hd) A hB

theorem BWord.eval_jwAbsorbWQ (x y e : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: y :: l₂)) :
    BWord.eval a ν (A ++ [.W i e, .jw i, .jw (i + 1)] ++ B) = BWord.eval a ν (A ++ [.W i e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbWQ l₁ l₂ x y e hi)
    (BWord.evalFrom_jwAbsorbWQ a ν l₁ l₂ x y e hi hd) A hB

end Absorb

/-! ### A projector on one leg

A single projector on one leg of a vertex is absorbed as well: the leg projector is idempotent and the two leg
projectors commute, so `p_x V = p_x Q V = Q V = V` and likewise on the other leg and for `W`. -/

section Leg

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-- The projector on the strands `c, …, c + n - 1` is idempotent below the width `n`. -/
lemma jwAt_idem_at (q : kˣ) (c : ℕ) {n : ℕ} (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    jwAt q c n * jwAt q c n = (jwAt q c n : Module.End k (ModelSpace k)) := by
  have h := congrArg (sh c) (jwAt_idem (k := k) q (c := n) (N := n) le_rfl hd)
  rwa [sh_mul, sh_jwAt, zero_add] at h

/-- The two leg projectors of `Q(x, y)` commute. -/
lemma jwAt_leg_comm (q : kˣ) (x y : ℕ) :
    jwAt q x y * jwAt q 0 x = (jwAt q 0 x * jwAt q x y : Module.End k (ModelSpace k)) := by
  have h := jwAt_comm_sh (k := k) q (u := 0) (n := x) (s := x) (by omega) (jwAt q 0 y)
  rw [sh_jwAt, zero_add] at h
  exact h.symm

/-- `p_x V = V` and `p_y V = V`, the operator forms. -/
lemma jwAt_left_mul_Vop (q : kˣ) (x y m : ℕ) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0) :
    jwAt q 0 x * Vop q x y m = (Vop q x y m : Module.End k (ModelSpace k)) ∧
      jwAt q x y * Vop q x y m = (Vop q x y m : Module.End k (ModelSpace k)) := by
  have hx := jwAt_idem_at (k := k) q 0 (n := x) fun j hj => hd j (lt_of_lt_of_le hj (le_max_left _ _))
  have hy := jwAt_idem_at (k := k) q x (n := y) fun j hj => hd j (lt_of_lt_of_le hj (le_max_right _ _))
  have hc := jwAt_leg_comm (k := k) q x y
  have hQ : Qab q x y * Vop q x y m = (Vop q x y m : Module.End k (ModelSpace k)) := by
    unfold Vop; rw [← mul_assoc, ← mul_assoc, Qab_idem q x y hd]
  constructor
  · rw [← hQ, Qab, ← mul_assoc, ← mul_assoc, hx]
  · rw [← hQ, Qab, ← mul_assoc, ← mul_assoc, hc, mul_assoc (jwAt q 0 x) (jwAt q x y) (jwAt q x y), hy]

/-- `W p_x = W` and `W p_y = W`, the operator forms. -/
lemma Wop_mul_jwAt_left (q : kˣ) (x y m : ℕ) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0) :
    Wop q x y m * jwAt q 0 x = (Wop q x y m : Module.End k (ModelSpace k)) ∧
      Wop q x y m * jwAt q x y = (Wop q x y m : Module.End k (ModelSpace k)) := by
  have hx := jwAt_idem_at (k := k) q 0 (n := x) fun j hj => hd j (lt_of_lt_of_le hj (le_max_left _ _))
  have hy := jwAt_idem_at (k := k) q x (n := y) fun j hj => hd j (lt_of_lt_of_le hj (le_max_right _ _))
  have hc := jwAt_leg_comm (k := k) q x y
  have hQ : Wop q x y m * Qab q x y = (Wop q x y m : Module.End k (ModelSpace k)) := by
    unfold Wop; rw [mul_assoc, Qab_idem q x y hd]
  constructor
  · rw [← hQ, Qab, mul_assoc, mul_assoc, hc, ← mul_assoc (jwAt q 0 x), hx]
  · rw [← hQ, Qab, mul_assoc, mul_assoc, hy]

theorem BWord.bandsFrom_jwAbsorbVLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2) :
    BWord.bandsFrom (l₁ ++ e :: l₂) [.jw (i + t), .V i x y] = BWord.bandsFrom (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi; interval_cases t <;> box_simp

/-- **`p V = V` on one leg**: a projector on one of the two bands that a vertex `V i x y` produces (`t = 0` the band
`x`, `t = 1` the band `y`) is absorbed, on the bands `l₁ ++ e :: l₂`, `i = |l₁|`. -/
theorem BWord.evalFrom_jwAbsorbVLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ e :: l₂) [.jw (i + t), .V i x y] =
      BWord.evalFrom a ν (l₁ ++ e :: l₂) [.V i x y] := by
  subst hi
  obtain ⟨h0, h1⟩ := jwAt_left_mul_Vop (k := k) (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) hd
  interval_cases t
  · box_simp
    have h' := congrArg (sh (bandStrands ν l₁)) h0
    rw [sh_mul, sh_jwAt, zero_add] at h'
    simpa using h'
  · box_simp
    have h' := congrArg (sh (bandStrands ν l₁)) h1
    rw [sh_mul, sh_jwAt, add_comm (ν x) (bandStrands ν l₁)] at h'
    simpa using h'

theorem BWord.bandsFrom_jwAbsorbWLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2) :
    BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e, .jw (i + t)] =
      BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi; interval_cases t <;> box_simp

/-- **`W p = W` on one leg**: a projector on one of the two bands that a dual vertex `W i e` joins (`t = 0` the band
`x`, `t = 1` the band `y`) is absorbed, on the bands `l₁ ++ x :: y :: l₂`, `i = |l₁|`. -/
theorem BWord.evalFrom_jwAbsorbWLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e, .jw (i + t)] =
      BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.W i e] := by
  subst hi
  obtain ⟨h0, h1⟩ := Wop_mul_jwAt_left (k := k) (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) hd
  interval_cases t
  · box_simp
    have h' := congrArg (sh (bandStrands ν l₁)) h0
    rw [sh_mul, sh_jwAt, zero_add] at h'
    simpa using h'
  · box_simp
    have h' := congrArg (sh (bandStrands ν l₁)) h1
    rw [sh_mul, sh_jwAt, add_comm (ν x) (bandStrands ν l₁)] at h'
    simpa using h'

/-- **`p V = V` on one leg, inside any word.** -/
theorem BWord.eval_jwAbsorbVLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ e :: l₂)) :
    BWord.eval a ν (A ++ [.jw (i + t), .V i x y] ++ B) = BWord.eval a ν (A ++ [.V i x y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbVLeg l₁ l₂ x y e hi t ht)
    (BWord.evalFrom_jwAbsorbVLeg a ν l₁ l₂ x y e hi t ht hd) A hB

/-- **`W p = W` on one leg, inside any word.** -/
theorem BWord.eval_jwAbsorbWLeg (x y e : L) {i : ℕ} (hi : l₁.length = i) (t : ℕ) (ht : t < 2)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: y :: l₂)) :
    BWord.eval a ν (A ++ [.W i e, .jw (i + t)] ++ B) = BWord.eval a ν (A ++ [.W i e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwAbsorbWLeg l₁ l₂ x y e hi t ht)
    (BWord.evalFrom_jwAbsorbWLeg a ν l₁ l₂ x y e hi t ht hd) A hB

end Leg

/-- Non-vacuity: the two leg projectors and the vertex splitting the band `[2]` fit, with the bands of the vertex. -/
example : BWord.bandsFrom ([2] : List ℕ) [.jw 0, .jw 1, .V 0 1 1] = some [1, 1] := by decide

end Lightlike.TemperleyLieb
