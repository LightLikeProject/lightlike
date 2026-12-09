import Mathlib
import Lightlike.Diagram.BlockPass
import Lightlike.TemperleyLieb.BandBoxSymm

/-!
# Local box moves in band words

A band word (`BWord`, `BandWord.lean`) is a drawing of a network as a list of generators, the head acting last. Two
drawings of one network often differ by a local planar move: a box turned by the band cups and caps around it. This
file makes such moves rewrites of band words:

* **the local rewrite** (`BWord.eval_rewrite`, `BWord.bands_rewrite`): if two pieces `p`, `p'` run from the bands `bs`
  to the same bands with the same operator (`BWord.evalFrom`), then `eval (A ++ p ++ B) = eval (A ++ p' ++ B)` and
  `bands (A ++ p ++ B) = bands (A ++ p' ++ B)` for all words `A` and every `B` ending on `bs`, so a closed word stays
  closed with the same value;
* **the seven box moves** of `BandBoxSymm.lean`, each as an identity of `bandsFrom` and `evalFrom` on the bands
  `l₁ ++ … ++ l₂` with the box at band position `i = l₁.length`, and as a rewrite inside any word:
  the projector turned by a cup on its right or left (`J1`, `J2`), a leg of a vertex bent down (`V1`, `V2`), an input
  leg of a dual vertex bent up (`W1`, `W2`), and the projector pair turned by 180° (`Q`).

Use beyond any single computation: before comparing the maps or values of two band words (spin networks, Turaev–Viro
and Crane–Yetter state sums drawn as words), either word may be rewritten by these local planar moves, anywhere in the
word, with no scalar. The hypotheses are those of the operator identities: `chebD (loopVal (a ^ 2)) j ≠ 0` below the
width of the bent band, and parity and the triangle conditions at a vertex; no level hypothesis.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-! ### The local rewrite -/

/-- Two pieces with the same bands from `bs` keep the same bands under any word `A` on top. -/
theorem BWord.bandsFrom_rewrite {bs : List L} {p p' : BWord L}
    (hb : BWord.bandsFrom bs p = BWord.bandsFrom bs p') (A : BWord L) :
    BWord.bandsFrom bs (A ++ p) = BWord.bandsFrom bs (A ++ p') := by
  rw [BWord.bandsFrom_append, BWord.bandsFrom_append, hb]

/-- Two pieces with the same bands and the same operator from `bs` keep the same operator under any word `A`. -/
theorem BWord.evalFrom_rewrite (a : kˣ) (ν : L → ℕ) {bs : List L} {p p' : BWord L}
    (hb : BWord.bandsFrom bs p = BWord.bandsFrom bs p')
    (he : BWord.evalFrom a ν bs p = BWord.evalFrom a ν bs p') (A : BWord L) :
    BWord.evalFrom a ν bs (A ++ p) = BWord.evalFrom a ν bs (A ++ p') := by
  induction A with
  | nil => simpa using he
  | cons g A ih => simp only [List.cons_append, BWord.evalFrom, ih, BWord.bandsFrom_rewrite hb A]

/-- **The local rewrite keeps the bands**: if `p`, `p'` have the same bands from `bs`, then
`bands (A ++ p ++ B) = bands (A ++ p' ++ B)` for every `B` ending on `bs`; a closed word stays closed. -/
theorem BWord.bands_rewrite {bs : List L} {p p' : BWord L}
    (hb : BWord.bandsFrom bs p = BWord.bandsFrom bs p') (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some bs) :
    BWord.bands (A ++ p ++ B) = BWord.bands (A ++ p' ++ B) := by
  rw [BWord.bands_eq_bandsFrom, BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, BWord.bandsFrom_append,
    ← BWord.bands_eq_bandsFrom, hB, Option.bind_some, Option.bind_some, BWord.bandsFrom_rewrite hb A]

/-- **The local rewrite**: if `p`, `p'` have the same bands and the same operator from `bs`, then
`eval (A ++ p ++ B) = eval (A ++ p' ++ B)` for every word `A` and every `B` ending on `bs`. -/
theorem BWord.eval_rewrite (a : kˣ) (ν : L → ℕ) {bs : List L} {p p' : BWord L}
    (hb : BWord.bandsFrom bs p = BWord.bandsFrom bs p')
    (he : BWord.evalFrom a ν bs p = BWord.evalFrom a ν bs p') (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some bs) :
    BWord.eval a ν (A ++ p ++ B) = BWord.eval a ν (A ++ p' ++ B) := by
  rw [BWord.eval_append a ν (A ++ p) hB, BWord.eval_append a ν (A ++ p') hB, BWord.evalFrom_rewrite a ν hb he A]

/-! ### Bands at position `l₁.length` -/

omit [Inhabited L] in
/-- The band at position `|l₁| + j` of `l₁ ++ r` is the band at `j` of `r`. -/
lemma getD_length_add_append (l₁ r : List L) (j : ℕ) (d : L) :
    (l₁ ++ r).getD (l₁.length + j) d = r.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

omit [Inhabited L] in
/-- The band at position `|l₁|` of `l₁ ++ r` is the first band of `r`. -/
lemma getD_length_append (l₁ r : List L) (d : L) : (l₁ ++ r).getD l₁.length d = r.getD 0 d := by
  simpa using getD_length_add_append l₁ r 0 d

omit [Inhabited L] in
/-- The strands below position `|l₁| + j` of `l₁ ++ r`: those of `l₁`, then those below `j` in `r`. -/
lemma strandsBelow_length_add_append (ν : L → ℕ) (l₁ r : List L) (j : ℕ) :
    strandsBelow ν (l₁ ++ r) (l₁.length + j) = bandStrands ν l₁ + strandsBelow ν r j := by
  simp [strandsBelow, bandStrands, List.take_length_add_append]

omit [Inhabited L] in
/-- The strands below position `|l₁|` of `l₁ ++ r` are those of `l₁`. -/
lemma strandsBelow_length_append (ν : L → ℕ) (l₁ r : List L) :
    strandsBelow ν (l₁ ++ r) l₁.length = bandStrands ν l₁ := by
  simpa [strandsBelow] using strandsBelow_length_add_append ν l₁ r 0

omit [Inhabited L] in
/-- The strands below position `j + 1` of `x :: r`. -/
lemma strandsBelow_cons_succ (ν : L → ℕ) (x : L) (r : List L) (j : ℕ) :
    strandsBelow ν (x :: r) (j + 1) = ν x + strandsBelow ν r j := by
  simp [strandsBelow]

omit [Inhabited L] in
/-- No strands below position `0`. -/
lemma strandsBelow_zero' (ν : L → ℕ) (r : List L) : strandsBelow ν r 0 = 0 := by
  simp [strandsBelow]

/-- The simp set computing a box pattern at band position `l₁.length`. -/
macro "box_simp" : tactic => `(tactic| simp [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op,
  List.take_length_add_append, List.drop_length_add_append, getD_length_add_append, getD_length_append,
  strandsBelow_length_add_append, strandsBelow_length_append, strandsBelow_cons_succ, strandsBelow_zero',
  List.take_left', List.drop_left',
  Nat.add_assoc, Nat.add_lt_add_iff_left])

/-! ### J1, J2: the projector turned by a cup -/

section Boxes

variable (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-- **J1, bands**: `[cap i, jw (i+1), cup (i+1) ℓ]` and `[jw i]` have the same bands from
`l₁ ++ ℓ :: l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_boxJ1 (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.cap i, .jw (i + 1), .cup (i + 1) ℓ] =
      BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.jw i] := by
  subst hi; box_simp

/-- **J1, the projector turned by a cup on its right**: `[cap i, jw (i+1), cup (i+1) ℓ]` is `[jw i]` on the bands
`l₁ ++ ℓ :: l₂`, `i = |l₁|` (`nestCap_jwAt_nestCup_bend_right`). -/
theorem BWord.evalFrom_boxJ1 (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.cap i, .jw (i + 1), .cup (i + 1) ℓ] =
      BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.jw i] := by
  subst hi; box_simp
  rw [← mul_assoc]; exact nestCap_jwAt_nestCup_bend_right _ _ _ hd

/-- **J2, bands**: `[cap (i+1), jw (i+1), cup i ℓ]` and `[jw i]` have the same bands from `l₁ ++ ℓ :: l₂`. -/
theorem BWord.bandsFrom_boxJ2 (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.cap (i + 1), .jw (i + 1), .cup i ℓ] =
      BWord.bandsFrom (l₁ ++ ℓ :: l₂) [.jw i] := by
  subst hi; box_simp

/-- **J2, the projector turned by a cup on its left**: `[cap (i+1), jw (i+1), cup i ℓ]` is `[jw i]` on the bands
`l₁ ++ ℓ :: l₂`, `i = |l₁|` (`nestCap_jwAt_nestCup_bend_left`). -/
theorem BWord.evalFrom_boxJ2 (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.cap (i + 1), .jw (i + 1), .cup i ℓ] =
      BWord.evalFrom a ν (l₁ ++ ℓ :: l₂) [.jw i] := by
  subst hi; box_simp
  rw [← mul_assoc]; exact nestCap_jwAt_nestCup_bend_left _ _ _ hd

/-! ### V1, V2: a leg of a vertex bent down -/

/-- **V1, bands**: `[cap i, V (i+1) x y]` and `[W i y]` have the same bands from `l₁ ++ x :: e :: l₂`. -/
theorem BWord.bandsFrom_boxV1 (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: e :: l₂) [.cap i, .V (i + 1) x y] =
      BWord.bandsFrom (l₁ ++ x :: e :: l₂) [.W i y] := by
  subst hi; box_simp

/-- **V1, the left leg `x` of a vertex bent down**: `[cap i, V (i+1) x y]` is `[W i y]` on the bands
`l₁ ++ x :: e :: l₂`, `i = |l₁|` (`nestCap_sh_Vop_rot_left`). -/
theorem BWord.evalFrom_boxV1 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν x → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: e :: l₂) [.cap i, .V (i + 1) x y] =
      BWord.evalFrom a ν (l₁ ++ x :: e :: l₂) [.W i y] := by
  subst hi; box_simp
  exact nestCap_sh_Vop_rot_left _ _ hp hxy hx hy hd

/-- **V2, bands**: `[cap (i+1), V i x y]` and `[W i x]` have the same bands from `l₁ ++ e :: y :: l₂`. -/
theorem BWord.bandsFrom_boxV2 (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ e :: y :: l₂) [.cap (i + 1), .V i x y] =
      BWord.bandsFrom (l₁ ++ e :: y :: l₂) [.W i x] := by
  subst hi; box_simp

/-- **V2, the right leg `y` of a vertex bent down**: `[cap (i+1), V i x y]` is `[W i x]` on the bands
`l₁ ++ e :: y :: l₂`, `i = |l₁|` (`nestCap_sh_Vop_rot_right`). -/
theorem BWord.evalFrom_boxV2 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν y → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ e :: y :: l₂) [.cap (i + 1), .V i x y] =
      BWord.evalFrom a ν (l₁ ++ e :: y :: l₂) [.W i x] := by
  subst hi; box_simp
  exact nestCap_sh_Vop_rot_right _ _ hp hxy hx hy hd

/-! ### W1, W2: an input leg of a dual vertex bent up -/

/-- **W1, bands**: `[W (i+1) e, cup i x]` and `[V i x e]` have the same bands from `l₁ ++ y :: l₂`. -/
theorem BWord.bandsFrom_boxW1 (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ y :: l₂) [.W (i + 1) e, .cup i x] =
      BWord.bandsFrom (l₁ ++ y :: l₂) [.V i x e] := by
  subst hi; box_simp

/-- **W1, the left input leg `x` of a dual vertex bent up**: `[W (i+1) e, cup i x]` is `[V i x e]` on the bands
`l₁ ++ y :: l₂`, `i = |l₁|` (`sh_Wop_nestCup_rot_left`). -/
theorem BWord.evalFrom_boxW1 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν x → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ y :: l₂) [.W (i + 1) e, .cup i x] =
      BWord.evalFrom a ν (l₁ ++ y :: l₂) [.V i x e] := by
  subst hi; box_simp
  exact sh_Wop_nestCup_rot_left _ _ hp hxy hx hy hd

/-- **W2, bands**: `[W i e, cup (i+1) y]` and `[V i e y]` have the same bands from `l₁ ++ x :: l₂`. -/
theorem BWord.bandsFrom_boxW2 (x y e : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: l₂) [.W i e, .cup (i + 1) y] =
      BWord.bandsFrom (l₁ ++ x :: l₂) [.V i e y] := by
  subst hi; box_simp

/-- **W2, the right input leg `y` of a dual vertex bent up**: `[W i e, cup (i+1) y]` is `[V i e y]` on the bands
`l₁ ++ x :: l₂`, `i = |l₁|` (`sh_Wop_nestCup_rot_right`). -/
theorem BWord.evalFrom_boxW2 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν y → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: l₂) [.W i e, .cup (i + 1) y] =
      BWord.evalFrom a ν (l₁ ++ x :: l₂) [.V i e y] := by
  subst hi; box_simp
  exact sh_Wop_nestCup_rot_right _ _ hp hxy hx hy hd

/-! ### Q: the projector pair turned by 180° -/

/-- **Q, bands**: `[cap i, cap (i+1), jw (i+2), jw (i+3), cup (i+3) x, cup (i+2) y]` and `[jw i, jw (i+1)]` have the
same bands from `l₁ ++ x :: y :: l₂`. -/
theorem BWord.bandsFrom_boxQ (x y : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ x :: y :: l₂)
        [.cap i, .cap (i + 1), .jw (i + 2), .jw (i + 3), .cup (i + 3) x, .cup (i + 2) y] =
      BWord.bandsFrom (l₁ ++ x :: y :: l₂) [.jw i, .jw (i + 1)] := by
  subst hi; box_simp

/-- **Q, the projector pair turned by 180°**: `[cap i, cap (i+1), jw (i+2), jw (i+3), cup (i+3) x, cup (i+2) y]` is
`[jw i, jw (i+1)]` on the bands `l₁ ++ x :: y :: l₂`, `i = |l₁|` (`nestCap_Qab_nestCup_bend`). -/
theorem BWord.evalFrom_boxQ (x y : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ x :: y :: l₂)
        [.cap i, .cap (i + 1), .jw (i + 2), .jw (i + 3), .cup (i + 3) x, .cup (i + 2) y] =
      BWord.evalFrom a ν (l₁ ++ x :: y :: l₂) [.jw i, .jw (i + 1)] := by
  subst hi; box_simp
  have h := nestCap_Qab_nestCup_bend (a ^ 2) (bandStrands ν l₁) (ν x) (ν y) hd
  rw [Qab, sh_mul, sh_jwAt, sh_jwAt, zero_add, add_comm (ν x)] at h
  simp only [mul_assoc, two_mul, add_assoc] at h ⊢
  exact h

/-! ### The seven moves inside any word

For every word `A` on top and every word `B` below ending on the bands of the box. The bands stay the same by
`BWord.bands_rewrite` with the `bandsFrom_box…` lemma. -/

theorem BWord.eval_boxJ1 (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ ℓ :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .jw (i + 1), .cup (i + 1) ℓ] ++ B) = BWord.eval a ν (A ++ [.jw i] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxJ1 l₁ l₂ ℓ hi) (BWord.evalFrom_boxJ1 a ν l₁ l₂ ℓ hi hd) A hB

theorem BWord.eval_boxJ2 (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ ℓ :: l₂)) :
    BWord.eval a ν (A ++ [.cap (i + 1), .jw (i + 1), .cup i ℓ] ++ B) = BWord.eval a ν (A ++ [.jw i] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxJ2 l₁ l₂ ℓ hi) (BWord.evalFrom_boxJ2 a ν l₁ l₂ ℓ hi hd) A hB

theorem BWord.eval_boxV1 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν x → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: e :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .V (i + 1) x y] ++ B) = BWord.eval a ν (A ++ [.W i y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxV1 l₁ l₂ x y e hi)
    (BWord.evalFrom_boxV1 a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_boxV2 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν y → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ e :: y :: l₂)) :
    BWord.eval a ν (A ++ [.cap (i + 1), .V i x y] ++ B) = BWord.eval a ν (A ++ [.W i x] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxV2 l₁ l₂ x y e hi)
    (BWord.evalFrom_boxV2 a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_boxW1 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν x → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ y :: l₂)) :
    BWord.eval a ν (A ++ [.W (i + 1) e, .cup i x] ++ B) = BWord.eval a ν (A ++ [.V i x e] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxW1 l₁ l₂ x y e hi)
    (BWord.evalFrom_boxW1 a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_boxW2 (x y e : L) {i : ℕ} (hi : l₁.length = i) (hp : Even (ν x + ν y + ν e))
    (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν y → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: l₂)) :
    BWord.eval a ν (A ++ [.W i e, .cup (i + 1) y] ++ B) = BWord.eval a ν (A ++ [.V i e y] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxW2 l₁ l₂ x y e hi)
    (BWord.evalFrom_boxW2 a ν l₁ l₂ x y e hi hp hxy hx hy hd) A hB

theorem BWord.eval_boxQ (x y : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some (l₁ ++ x :: y :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .cap (i + 1), .jw (i + 2), .jw (i + 3), .cup (i + 3) x, .cup (i + 2) y] ++ B) =
      BWord.eval a ν (A ++ [.jw i, .jw (i + 1)] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_boxQ l₁ l₂ x y hi) (BWord.evalFrom_boxQ a ν l₁ l₂ x y hi hd) A hB

end Boxes

/-- Non-vacuity: a projector inside a closed loop of one band is turned by a zigzag, and the word stays closed. -/
example (a : kˣ) (ν : L → ℕ) (ℓ : L) (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.eval a ν ([.cap 0] ++ [.cap 0, .jw 1, .cup 1 ℓ] ++ [.cup 0 ℓ]) =
        BWord.eval a ν ([.cap 0] ++ [.jw 0] ++ [.cup 0 ℓ]) ∧
      BWord.bands ([.cap 0] ++ [.cap 0, .jw 1, .cup 1 ℓ] ++ [BGenB.cup 0 ℓ]) = some [] :=
  have hB : BWord.bands [BGenB.cup 0 ℓ] = some ([] ++ ℓ :: [ℓ]) := by simp [BWord.bands, BGenB.bands]
  ⟨BWord.eval_boxJ1 a ν [] [ℓ] ℓ rfl hd [.cap 0] hB,
    (BWord.bands_rewrite (BWord.bandsFrom_boxJ1 [] [ℓ] ℓ rfl) [.cap 0] hB).trans
      (by simp [BWord.bands, BGenB.bands])⟩

end Lightlike.TemperleyLieb
