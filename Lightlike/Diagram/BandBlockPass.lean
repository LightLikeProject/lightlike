import Mathlib
import Lightlike.Diagram.BlockPass
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.TurnChain

/-!
# Band words moved past other bands

Two drawings of one network as band words (`BWord`, the head acting last) often differ by moving a band over or under a
whole part of the drawing. The first step is to place a part of a word on a sub-block of bands: this file raises every
position of a word by `n` bands and shows that the raised word acts on the larger set of bands as the translated
operator, whatever the word contains (cups, caps, projectors, vertices, crossings).

* **The translated crossing with any coefficient** (`sh_cross_eA`, `sh_strandT_eA`, `sh_bundleX_eA`) and **the crossed
  block splits** (`bundleX_add_right_gen`), for the crossing coefficients `crossCoef a d` of both senses.
* **A word moved up** (`BWord.shiftPos`): every position of a word raised by `n` bands. A word run on the bands `bs`,
  raised past the bands `pre` and with the bands `post` on top, has the bands `pre ++ bs' ++ post` and the translated
  operator `sh (strands of pre)` (`BWord.bandsFrom_shiftPos`, `BWord.evalFrom_shiftPos`).

Use beyond any single computation: comparing two drawings of a network (spin networks, Turaev–Viro and Crane–Yetter
state sums drawn as band words) in which one part of the drawing sits on a sub-block of the bands.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-! ### Translation with any crossing coefficient -/

/-- The translated crossing, any coefficient: `sh s (σ_j) = σ_{j + s}`. -/
theorem sh_cross_eA (a : kˣ) (c : k) (s j : ℕ) : sh s (cross c (eA a) j) = cross c (eA a) (j + s) := by
  unfold cross eA
  rw [sh_add, sh_smul, sh_smul, sh_one, sh_modelE]

/-- The translated strand crossing, any coefficient. -/
theorem sh_strandT_eA (a : kˣ) (c : k) (s t : ℕ) :
    ∀ n, sh s (strandT c (eA a) t n) = strandT c (eA a) (t + s) n
  | 0 => by simp [strandT, sh_one]
  | n + 1 => by
    simp only [strandT]
    rw [sh_mul, sh_strandT_eA a c s t n, sh_cross_eA, show t + n + s = t + s + n by ring]

/-- **The translated bundle crossing**, any coefficient: `sh s X(t; m, n) = X(t + s; m, n)`. -/
theorem sh_bundleX_eA (a : kˣ) (c : k) (s t m : ℕ) :
    ∀ n, sh s (bundleX c (eA a) t m n) = bundleX c (eA a) (t + s) m n
  | 0 => by simp [bundleX, sh_one]
  | n + 1 => by
    simp only [bundleX]
    rw [sh_mul, sh_bundleX_eA a c s t m n, sh_strandT_eA, show t + n + s = t + s + n by ring]

/-- **The crossed block splits**, any coefficient and family: `X(s; m, n₁ + n₂) = X(s + n₁; m, n₂) X(s; m, n₁)`. -/
theorem bundleX_add_right_gen {A : Type*} [Ring A] [Algebra k A] (c : k) (e : ℕ → A) (s m n₁ : ℕ) :
    ∀ n₂, bundleX c e s m (n₁ + n₂) = bundleX c e (s + n₁) m n₂ * bundleX c e s m n₁
  | 0 => by simp [bundleX]
  | n₂ + 1 => by
    rw [← add_assoc, bundleX, bundleX_add_right_gen c e s m n₁ n₂, bundleX, mul_assoc,
      show s + (n₁ + n₂) = s + n₁ + n₂ by ring]

/-! ### Words moved up by `n` bands -/

/-- The generator moved up by `n` band positions: every position `i` becomes `n + i`; labels and sense are kept. -/
def BGenB.shiftPos (n : ℕ) : BGenB L → BGenB L
  | .cup i ℓ => .cup (n + i) ℓ
  | .cap i => .cap (n + i)
  | .jw i => .jw (n + i)
  | .V i x y => .V (n + i) x y
  | .W i e => .W (n + i) e
  | .X i d => .X (n + i) d

/-- The word moved up by `n` band positions. -/
def BWord.shiftPos (n : ℕ) (w : BWord L) : BWord L := w.map (BGenB.shiftPos n)

omit [Inhabited L] in
@[simp] theorem BWord.shiftPos_nil (n : ℕ) : BWord.shiftPos n ([] : BWord L) = [] := rfl

omit [Inhabited L] in
@[simp] theorem BWord.shiftPos_cons (n : ℕ) (g : BGenB L) (w : BWord L) :
    BWord.shiftPos n (g :: w) = g.shiftPos n :: BWord.shiftPos n w := rfl

omit [Inhabited L] in
@[simp] theorem BWord.shiftPos_append (n : ℕ) (w u : BWord L) :
    BWord.shiftPos n (w ++ u) = BWord.shiftPos n w ++ BWord.shiftPos n u := List.map_append

omit [Inhabited L] in
lemma frame_take (pre bs post : List L) {i : ℕ} (hi : i ≤ bs.length) :
    (pre ++ bs ++ post).take (pre.length + i) = pre ++ bs.take i := by
  rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length hi]

omit [Inhabited L] in
lemma frame_drop (pre bs post : List L) {i : ℕ} (hi : i ≤ bs.length) :
    (pre ++ bs ++ post).drop (pre.length + i) = bs.drop i ++ post := by
  rw [List.append_assoc, List.drop_length_add_append, List.drop_append_of_le_length hi]

omit [Inhabited L] in
lemma frame_getD (pre bs post : List L) {i : ℕ} (hi : i < bs.length) (d : L) :
    (pre ++ bs ++ post).getD (pre.length + i) d = bs.getD i d := by
  rw [List.append_assoc, getD_length_add_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [Inhabited L] in
lemma frame_strandsBelow (ν : L → ℕ) (pre bs post : List L) {i : ℕ} (hi : i ≤ bs.length) :
    strandsBelow ν (pre ++ bs ++ post) (pre.length + i) = bandStrands ν pre + strandsBelow ν bs i := by
  rw [List.append_assoc, strandsBelow_length_add_append]
  simp [strandsBelow, List.take_append_of_le_length hi]

/-- A generator moved up past the bands `pre`, with the bands `post` on top, has the bands `pre ++ bs' ++ post`. -/
theorem BGenB.bands_shiftPos (pre post : List L) {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs') :
    (g.shiftPos pre.length).bands (pre ++ bs ++ post) = some (pre ++ bs' ++ post) := by
  have hl : (pre ++ bs ++ post).length = pre.length + bs.length + post.length := by simp; omega
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), frame_take _ _ _ hi, frame_drop _ _ _ hi]
    simp
  | cap i =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), frame_take _ _ _ (by omega), Nat.add_assoc, frame_drop _ _ _ (by omega)]
    simp
  | jw i =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  | V i x y =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), frame_take _ _ _ (by omega), Nat.add_assoc, frame_drop _ _ _ (by omega)]
    simp
  | W i e =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), frame_take _ _ _ (by omega), Nat.add_assoc, frame_drop _ _ _ (by omega)]
    simp
  | X i d =>
    simp only [BGenB.bands, BGenB.shiftPos] at h ⊢
    split_ifs at h with hi
    cases h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), frame_take _ _ _ (by omega), Nat.add_assoc, Nat.add_assoc, frame_drop _ _ _ (by omega),
      frame_getD _ _ _ (by omega), frame_getD _ _ _ (by omega)]
    simp

/-- A generator moved up past the bands `pre`, with the bands `post` on top, has the translated operator. -/
theorem BGenB.op_shiftPos (a : kˣ) (ν : L → ℕ) (pre post : List L) {bs bs' : List L} (g : BGenB L)
    (h : g.bands bs = some bs') :
    (g.shiftPos pre.length).op a ν (pre ++ bs ++ post) = sh (bandStrands ν pre) (g.op a ν bs) := by
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ hi, sh_nestCup, Nat.add_comm (bandStrands ν pre)]
  | cap i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ (by omega), frame_getD _ _ _ (by omega), sh_nestCap,
      Nat.add_comm (bandStrands ν pre)]
  | jw i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ (by omega), frame_getD _ _ _ hi, sh_jwAt, Nat.add_comm (bandStrands ν pre)]
  | V i x y =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ (by omega), frame_getD _ _ _ hi, sh_sh]
  | W i e =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ (by omega), Nat.add_assoc, frame_getD _ _ _ (by omega),
      frame_getD _ _ _ (by omega), sh_sh]
  | X i d =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.op, BGenB.shiftPos]
    rw [frame_strandsBelow _ _ _ _ (by omega), Nat.add_assoc, frame_getD _ _ _ (by omega),
      frame_getD _ _ _ (by omega), sh_bundleX_eA, Nat.add_comm (bandStrands ν pre)]

/-- **A word moved up keeps its bands**: if `u` runs from the bands `bs` to `bs'`, then `u` moved up past the bands
`pre`, with the bands `post` on top, runs from `pre ++ bs ++ post` to `pre ++ bs' ++ post`. -/
theorem BWord.bandsFrom_shiftPos (pre post : List L) {bs : List L} :
    ∀ {bs' : List L} {u : BWord L}, BWord.bandsFrom bs u = some bs' →
      BWord.bandsFrom (pre ++ bs ++ post) (u.shiftPos pre.length) = some (pre ++ bs' ++ post)
  | bs', [], h => by
    simp only [BWord.bandsFrom, Option.some.injEq] at h
    subst h; rfl
  | bs', g :: u, h => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨b₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [BWord.shiftPos_cons, BWord.bandsFrom, BWord.bandsFrom_shiftPos pre post h₁, Option.bind_some,
      BGenB.bands_shiftPos pre post g h₂]

/-- **A word moved up has the translated operator**: if `u` runs from the bands `bs`, then `u` moved up past the
bands `pre`, with the bands `post` on top, acts as `sh (strands of pre)` of its operator. -/
theorem BWord.evalFrom_shiftPos (a : kˣ) (ν : L → ℕ) (pre post : List L) {bs : List L} :
    ∀ {bs' : List L} {u : BWord L}, BWord.bandsFrom bs u = some bs' →
      BWord.evalFrom a ν (pre ++ bs ++ post) (u.shiftPos pre.length) =
        sh (bandStrands ν pre) (BWord.evalFrom a ν bs u)
  | _, [], _ => by simp [BWord.evalFrom, sh_one]
  | bs', g :: u, h => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨b₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [BWord.shiftPos_cons, BWord.evalFrom, BWord.evalFrom, BWord.bandsFrom_shiftPos pre post h₁, h₁,
      BWord.evalFrom_shiftPos a ν pre post h₁]
    simp only [Option.map_some, Option.getD_some]
    rw [BGenB.op_shiftPos a ν pre post g h₂, sh_mul]

end Lightlike.TemperleyLieb
