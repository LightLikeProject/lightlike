import Mathlib
import Lightlike.Diagram.BlockPass
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.TurnChain

/-!
# Block passes and cancelling crossings in band words

Two drawings of one network as band words (`BWord`, the head acting last) often differ by moving a band over or under a
whole part of the drawing, or by a pair of opposite crossings of two bands. This file makes both moves rewrites of band
words, inside any word, with no scalar and no hypothesis on the level.

* **A word moved up** (`BWord.shiftPos`): every position of a word raised by `n` bands. A word run on the bands `bs`,
  raised past the bands `pre` and with the bands `post` on top, has the bands `pre ++ bs' ++ post` and the translated
  operator `sh (strands of pre)` (`BWord.bandsFrom_shiftPos`, `BWord.evalFrom_shiftPos`), whatever the word contains.
* **Cancelling crossings** (Reidemeister II, `BWord.evalFrom_crossCancel`, `BWord.eval_crossCancel`):
  `[X i (!d), X i d]` is the identity on any bands, from `X_d · X_{¬d} = 1` (`bundleX_crossCoef_cancel`).
* **One band crossing a run of bands** (`BWord.crossUp`, `BWord.crossDown`): one band crossing the `n` bands next to
  it, all crossings of one sense, is the single bundle crossing of the band with those bands
  (`BWord.evalFrom_crossUp`, `BWord.evalFrom_crossDown`); the downward run undoes the upward run of the opposite sense
  (`BWord.evalFrom_crossDown_crossUp`).
* **A band passes a block** (`BWord.eval_passUp`, `BWord.eval_passDown`): a band crossing all bands of a part `u` of
  the drawing, over all or under all, moves from one side of `u` to the other, whatever `u` contains (cups, caps,
  projectors, vertices, crossings); from the operator block pass (`BWord.bundleX_evalFrom_left`,
  `BWord.bundleX_evalFrom_right`).
* **A run of bands passes a block** (`BWord.eval_passRunUp`, `BWord.eval_passRunDown`): the same for several adjacent
  bands at once (`BWord.crossRunUp`, `BWord.crossRunDown`), one band after the other.
* **Admissibility by a check** (`BWord.admCheck`, `BWord.admFrom_of_admCheck`): the conditions of the block pass
  (`BWord.AdmFrom`) from equal labels at the caps and a list of vertices satisfying the parity and triangle conditions
  (`TriOK`), so the passes apply to words with symbolic colours.

Each move has a form on bands (`bandsFrom_…`, `bands_…`), on a word run from given bands (`evalFrom_…`) and in a
closed word (`eval_…`).

Use beyond any single computation: comparing two drawings of a network (spin networks, Turaev–Viro and Crane–Yetter
state sums drawn as band words) that differ by rerouting a band or a run of bands over or under a part of the drawing,
or by a bigon of two crossings.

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

/-! ### A crossing at a split of the bands -/

omit [Inhabited L] in
@[simp] theorem bandStrands_nil (ν : L → ℕ) : bandStrands ν ([] : List L) = 0 := rfl

omit [Inhabited L] in
@[simp] theorem bandStrands_cons (ν : L → ℕ) (x : L) (r : List L) :
    bandStrands ν (x :: r) = ν x + bandStrands ν r := by
  simp [bandStrands]

omit [Inhabited L] in
@[simp] theorem bandStrands_append (ν : L → ℕ) (l r : List L) :
    bandStrands ν (l ++ r) = bandStrands ν l + bandStrands ν r := by
  simp [bandStrands]

/-- The crossing of the bands `x`, `y` at position `|l₁|` swaps them. -/
theorem BGenB.bands_X_split (l₁ : List L) (x y : L) (r : List L) (d : Bool) :
    (BGenB.X l₁.length d).bands (l₁ ++ x :: y :: r) = some (l₁ ++ y :: x :: r) := by
  box_simp

/-- The crossing of the bands `x`, `y` at position `|l₁|` is the bundle crossing `X_d(strands of l₁; ν x, ν y)`. -/
theorem BGenB.op_X_split (a : kˣ) (ν : L → ℕ) (l₁ : List L) (x y : L) (r : List L) (d : Bool) :
    (BGenB.X l₁.length d).op a ν (l₁ ++ x :: y :: r) =
      bundleX (crossCoef a d) (eA a) (bandStrands ν l₁) (ν x) (ν y) := by
  simp [BGenB.op, crossCoef, strandsBelow_length_append]

/-- One generator on top of a word with known bands. -/
theorem BWord.evalFrom_cons_of (a : kˣ) (ν : L → ℕ) {bs bs₁ : List L} (g : BGenB L) {w : BWord L}
    (h : BWord.bandsFrom bs w = some bs₁) :
    BWord.evalFrom a ν bs (g :: w) = g.op a ν bs₁ * BWord.evalFrom a ν bs w := by
  simp [BWord.evalFrom, h]

/-- **The local rewrite in the middle of a word run from `bs`**: if `B` runs from `bs` to `bs₁` and `p`, `p'` have the
same bands and the same operator from `bs₁`, then `A ++ p ++ B` and `A ++ p' ++ B` have the same operator from `bs`. -/
theorem BWord.evalFrom_rewrite_mid (a : kˣ) (ν : L → ℕ) {bs bs₁ : List L} {p p' B : BWord L}
    (hB : BWord.bandsFrom bs B = some bs₁) (hb : BWord.bandsFrom bs₁ p = BWord.bandsFrom bs₁ p')
    (he : BWord.evalFrom a ν bs₁ p = BWord.evalFrom a ν bs₁ p') (A : BWord L) :
    BWord.evalFrom a ν bs (A ++ p ++ B) = BWord.evalFrom a ν bs (A ++ p' ++ B) := by
  rw [BWord.evalFrom_append a ν (A ++ p) hB, BWord.evalFrom_append a ν (A ++ p') hB,
    BWord.evalFrom_rewrite a ν hb he A]

/-- The bands in the middle of a word run from `bs`, for the local rewrite. -/
theorem BWord.bandsFrom_rewrite_mid {bs bs₁ : List L} {p p' B : BWord L}
    (hB : BWord.bandsFrom bs B = some bs₁) (hb : BWord.bandsFrom bs₁ p = BWord.bandsFrom bs₁ p') (A : BWord L) :
    BWord.bandsFrom bs (A ++ p ++ B) = BWord.bandsFrom bs (A ++ p' ++ B) := by
  rw [BWord.bandsFrom_append, BWord.bandsFrom_append, hB, Option.bind_some, Option.bind_some,
    BWord.bandsFrom_rewrite hb A]

/-! ### Cancelling crossings (Reidemeister II) -/

/-- **Cancelling crossings keep the bands**: `[X i (!d), X i d]` runs from any bands `bs` back to `bs`. -/
theorem BWord.bandsFrom_crossCancel {bs : List L} {i : ℕ} (hi : i + 1 < bs.length) (d : Bool) :
    BWord.bandsFrom bs [.X i (!d), .X i d] = some bs := by
  obtain ⟨l₁, x, y, r, rfl, rfl⟩ : ∃ l₁ x y r, bs = l₁ ++ x :: y :: r ∧ i = l₁.length :=
    ⟨_, _, _, _, bands_split2 hi, by simp only [List.length_take]; omega⟩
  simp only [BWord.bandsFrom, Option.bind_some, BGenB.bands_X_split]

/-- **Cancelling crossings** (Reidemeister II): the crossing of the bands `i`, `i + 1` followed by the crossing of the
opposite sense is the identity, on any bands, with no scalar. -/
theorem BWord.evalFrom_crossCancel (a : kˣ) (ν : L → ℕ) {bs : List L} {i : ℕ} (hi : i + 1 < bs.length) (d : Bool) :
    BWord.evalFrom a ν bs [.X i (!d), .X i d] = 1 := by
  obtain ⟨l₁, x, y, r, rfl, rfl⟩ : ∃ l₁ x y r, bs = l₁ ++ x :: y :: r ∧ i = l₁.length :=
    ⟨_, _, _, _, bands_split2 hi, by simp only [List.length_take]; omega⟩
  simp only [BWord.evalFrom, BWord.bandsFrom, Option.bind_some, Option.map_some, Option.getD_some,
    BGenB.bands_X_split, BGenB.op_X_split, mul_one]
  simpa using bundleX_crossCoef_cancel a (!d) (bandStrands ν l₁) (ν y) (ν x)

/-- **Cancelling crossings in a closed word, bands**: removing `[X i (!d), X i d]` keeps the bands. -/
theorem BWord.bands_crossCancel {bs : List L} {i : ℕ} (hi : i + 1 < bs.length) (d : Bool) (A : BWord L)
    {B : BWord L} (hB : BWord.bands B = some bs) :
    BWord.bands (A ++ [.X i (!d), .X i d] ++ B) = BWord.bands (A ++ B) := by
  simpa using BWord.bands_rewrite (p := [.X i (!d), .X i d]) (p' := [])
    (by rw [BWord.bandsFrom_crossCancel hi]; rfl) A hB

/-- **Cancelling crossings in a closed word** (Reidemeister II): `[X i (!d), X i d]` can be removed from any word,
with no scalar. -/
theorem BWord.eval_crossCancel (a : kˣ) (ν : L → ℕ) {bs : List L} {i : ℕ} (hi : i + 1 < bs.length) (d : Bool)
    (A : BWord L) {B : BWord L} (hB : BWord.bands B = some bs) :
    BWord.eval a ν (A ++ [.X i (!d), .X i d] ++ B) = BWord.eval a ν (A ++ B) := by
  simpa using BWord.eval_rewrite a ν (p := [.X i (!d), .X i d]) (p' := [])
    (by rw [BWord.bandsFrom_crossCancel hi]; rfl) (by rw [BWord.evalFrom_crossCancel a ν hi]; rfl) A hB

/-! ### One band crossing a run of bands -/

/-- The band at position `j` crossing the `n` bands above it, all crossings of sense `d`: `X (j+n-1) ⋯ X (j+1) X j`
(the head acts last), so the band ends at position `j + n`. -/
def BWord.crossUp (j n : ℕ) (d : Bool) : BWord L := ((List.range n).map fun t => BGenB.X (j + t) d).reverse

/-- The band at position `j + n` crossing the `n` bands below it, all crossings of sense `d`:
`X j X (j+1) ⋯ X (j+n-1)` (the head acts last), so the band ends at position `j`. -/
def BWord.crossDown (j n : ℕ) (d : Bool) : BWord L := (List.range n).map fun t => BGenB.X (j + t) d

omit [Inhabited L] in
@[simp] theorem BWord.crossUp_zero (j : ℕ) (d : Bool) : (BWord.crossUp j 0 d : BWord L) = [] := rfl

omit [Inhabited L] in
theorem BWord.crossUp_succ (j n : ℕ) (d : Bool) :
    (BWord.crossUp j (n + 1) d : BWord L) = .X (j + n) d :: BWord.crossUp j n d := by
  simp [BWord.crossUp, List.range_succ]

omit [Inhabited L] in
@[simp] theorem BWord.crossDown_zero (j : ℕ) (d : Bool) : (BWord.crossDown j 0 d : BWord L) = [] := rfl

omit [Inhabited L] in
theorem BWord.crossDown_succ (j n : ℕ) (d : Bool) :
    (BWord.crossDown j (n + 1) d : BWord L) = BWord.crossDown j n d ++ [.X (j + n) d] := by
  simp [BWord.crossDown, List.range_succ]

/-- **A band crossing up keeps the other bands**: from `pre ++ P :: mid ++ post` to `pre ++ mid ++ P :: post`. -/
theorem BWord.bandsFrom_crossUp (pre : List L) (P : L) (d : Bool) (mid post : List L) :
    BWord.bandsFrom (pre ++ P :: mid ++ post) (BWord.crossUp pre.length mid.length d) =
      some (pre ++ mid ++ P :: post) := by
  induction mid using List.reverseRecOn generalizing post with
  | nil => simp [BWord.bandsFrom]
  | append_singleton mid Q ih =>
    have e : pre ++ P :: (mid ++ [Q]) ++ post = pre ++ P :: mid ++ Q :: post := by simp
    rw [List.length_append, List.length_singleton, BWord.crossUp_succ, e, BWord.bandsFrom, ih, Option.bind_some,
      show pre.length + mid.length = (pre ++ mid).length by simp, BGenB.bands_X_split]
    simp

/-- **A band crossing up is one bundle crossing**: the band `P` crossing the bands `mid` above it, all crossings of
sense `d`, is `X_d(strands of pre; ν P, strands of mid)`. -/
theorem BWord.evalFrom_crossUp (a : kˣ) (ν : L → ℕ) (pre : List L) (P : L) (d : Bool) (mid post : List L) :
    BWord.evalFrom a ν (pre ++ P :: mid ++ post) (BWord.crossUp pre.length mid.length d) =
      bundleX (crossCoef a d) (eA a) (bandStrands ν pre) (ν P) (bandStrands ν mid) := by
  induction mid using List.reverseRecOn generalizing post with
  | nil => simp [BWord.evalFrom, bundleX]
  | append_singleton mid Q ih =>
    have e : pre ++ P :: (mid ++ [Q]) ++ post = pre ++ P :: mid ++ Q :: post := by simp
    rw [List.length_append, List.length_singleton, BWord.crossUp_succ, e,
      BWord.evalFrom_cons_of a ν _ (BWord.bandsFrom_crossUp pre P d mid (Q :: post)), ih,
      show pre.length + mid.length = (pre ++ mid).length by simp, BGenB.op_X_split, bandStrands_append,
      bandStrands_append, bandStrands_cons, bandStrands_nil, add_zero, bundleX_add_right_gen]

/-- **A band crossing down keeps the other bands**: from `pre ++ mid ++ P :: post` to `pre ++ P :: mid ++ post`. -/
theorem BWord.bandsFrom_crossDown (pre : List L) (P : L) (d : Bool) (mid post : List L) :
    BWord.bandsFrom (pre ++ mid ++ P :: post) (BWord.crossDown pre.length mid.length d) =
      some (pre ++ P :: mid ++ post) := by
  induction mid using List.reverseRecOn generalizing post with
  | nil => simp [BWord.bandsFrom]
  | append_singleton mid Q ih =>
    have h1 : BWord.bandsFrom (pre ++ (mid ++ [Q]) ++ P :: post) [.X (pre.length + mid.length) d] =
        some (pre ++ mid ++ P :: Q :: post) := by
      rw [show pre ++ (mid ++ [Q]) ++ P :: post = pre ++ mid ++ Q :: P :: post by simp,
        show pre.length + mid.length = (pre ++ mid).length by simp]
      simp only [BWord.bandsFrom, Option.bind_some, BGenB.bands_X_split]
    rw [List.length_append, List.length_singleton, BWord.crossDown_succ, BWord.bandsFrom_append, h1,
      Option.bind_some, ih]
    simp

/-- A band crossing down undoes the same band crossing up with the opposite sense. -/
theorem BWord.evalFrom_crossDown_crossUp (a : kˣ) (ν : L → ℕ) (pre : List L) (P : L) (d : Bool)
    (mid post : List L) :
    BWord.evalFrom a ν (pre ++ P :: mid ++ post)
      (BWord.crossDown pre.length mid.length d ++ BWord.crossUp pre.length mid.length (!d)) = 1 := by
  induction mid using List.reverseRecOn generalizing post with
  | nil => simp [BWord.evalFrom]
  | append_singleton mid Q ih =>
    have e : pre ++ P :: (mid ++ [Q]) ++ post = pre ++ P :: mid ++ Q :: post := by simp
    have hi : pre.length + mid.length + 1 < (pre ++ mid ++ P :: Q :: post).length := by simp; omega
    have hb := BWord.bandsFrom_crossCancel hi (!d)
    have he := BWord.evalFrom_crossCancel a ν hi (!d)
    rw [Bool.not_not] at hb he
    rw [List.length_append, List.length_singleton, BWord.crossDown_succ, BWord.crossUp_succ, e,
      show BWord.crossDown pre.length mid.length d ++ [.X (pre.length + mid.length) d] ++
          (.X (pre.length + mid.length) (!d) :: BWord.crossUp pre.length mid.length (!d)) =
        BWord.crossDown pre.length mid.length d ++ [.X (pre.length + mid.length) d,
          .X (pre.length + mid.length) (!d)] ++ BWord.crossUp pre.length mid.length (!d) by simp,
      BWord.evalFrom_rewrite_mid a ν (p' := []) (BWord.bandsFrom_crossUp pre P (!d) mid (Q :: post))
        (by rw [hb]; rfl) (by rw [he]; rfl), List.append_nil, ih]

/-- **A band crossing down is one bundle crossing**: the band `P` crossing the bands `mid` below it, all crossings of
sense `d`, is `X_d(strands of pre; strands of mid, ν P)`. -/
theorem BWord.evalFrom_crossDown (a : kˣ) (ν : L → ℕ) (pre : List L) (P : L) (d : Bool) (mid post : List L) :
    BWord.evalFrom a ν (pre ++ mid ++ P :: post) (BWord.crossDown pre.length mid.length d) =
      bundleX (crossCoef a d) (eA a) (bandStrands ν pre) (bandStrands ν mid) (ν P) := by
  have hT := BWord.evalFrom_crossDown_crossUp a ν pre P d mid post
  rw [BWord.evalFrom_append a ν _ (BWord.bandsFrom_crossUp pre P (!d) mid post),
    BWord.evalFrom_crossUp] at hT
  have h1 := bundleX_crossCoef_cancel a (!d) (bandStrands ν pre) (ν P) (bandStrands ν mid)
  rw [Bool.not_not] at h1
  calc _ = BWord.evalFrom a ν (pre ++ mid ++ P :: post) (BWord.crossDown pre.length mid.length d) *
        (bundleX (crossCoef a (!d)) (eA a) (bandStrands ν pre) (ν P) (bandStrands ν mid) *
          bundleX (crossCoef a d) (eA a) (bandStrands ν pre) (bandStrands ν mid) (ν P)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, hT, one_mul]

/-! ### A band passes a block -/

/-- **A band passes a block upward, bands**: both sides run from `pre ++ P :: mid ++ post` to
`pre ++ mid' ++ P :: post`. -/
theorem BWord.bandsFrom_passUp (d : Bool) (pre post : List L) (P : L) {mid mid' : List L} {u : BWord L}
    (hu : BWord.bandsFrom mid u = some mid') :
    BWord.bandsFrom (pre ++ P :: mid ++ post)
        (BWord.crossUp pre.length mid'.length d ++ u.shiftPos (pre.length + 1)) =
      BWord.bandsFrom (pre ++ P :: mid ++ post) (u.shiftPos pre.length ++ BWord.crossUp pre.length mid.length d) := by
  have h1 : BWord.bandsFrom (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      some (pre ++ P :: mid' ++ post) := by
    simpa using BWord.bandsFrom_shiftPos (pre ++ [P]) post hu
  rw [BWord.bandsFrom_append, h1, Option.bind_some, BWord.bandsFrom_crossUp, BWord.bandsFrom_append,
    BWord.bandsFrom_crossUp, Option.bind_some, BWord.bandsFrom_shiftPos pre (P :: post) hu]

/-- **A band passes a block upward**: a band `P` crossing all bands of a part `u` of the drawing, all crossings of
sense `d`, can cross before `u` acts or after it; `u` is any admissible band word on the bands `mid` above `P`. -/
theorem BWord.evalFrom_passUp (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post : List L) (P : L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) :
    BWord.evalFrom a ν (pre ++ P :: mid ++ post)
        (BWord.crossUp pre.length mid'.length d ++ u.shiftPos (pre.length + 1)) =
      BWord.evalFrom a ν (pre ++ P :: mid ++ post)
        (u.shiftPos pre.length ++ BWord.crossUp pre.length mid.length d) := by
  have h1 : BWord.bandsFrom (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      some (pre ++ P :: mid' ++ post) := by
    simpa using BWord.bandsFrom_shiftPos (pre ++ [P]) post hu
  have h2 : BWord.evalFrom a ν (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      sh (bandStrands ν pre + ν P) (BWord.evalFrom a ν mid u) := by
    simpa using BWord.evalFrom_shiftPos a ν (pre ++ [P]) post hu
  rw [BWord.evalFrom_append a ν _ h1, h2, BWord.evalFrom_crossUp,
    BWord.evalFrom_append a ν _ (BWord.bandsFrom_crossUp pre P d mid post), BWord.evalFrom_crossUp,
    BWord.evalFrom_shiftPos a ν pre (P :: post) hu]
  have key := congrArg (sh (bandStrands ν pre)) (BWord.bundleX_evalFrom_left a d ν hu hadm (ν P))
  rw [sh_mul, sh_mul, sh_bundleX_eA, sh_bundleX_eA, sh_sh, zero_add] at key
  exact key

/-- **A band passes a block upward in a closed word**: `crossUp |pre| |mid'| d ++ u` raised past `pre` and `P` has the
same operator as `u` raised past `pre` followed by `crossUp |pre| |mid| d`, inside any word. -/
theorem BWord.eval_passUp (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post : List L) (P : L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) (A : BWord L)
    {B : BWord L} (hB : BWord.bands B = some (pre ++ P :: mid ++ post)) :
    BWord.eval a ν (A ++ (BWord.crossUp pre.length mid'.length d ++ u.shiftPos (pre.length + 1)) ++ B) =
      BWord.eval a ν (A ++ (u.shiftPos pre.length ++ BWord.crossUp pre.length mid.length d) ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_passUp d pre post P hu) (BWord.evalFrom_passUp a ν d pre post P hu hadm)
    A hB

/-- **A band passes a block downward, bands**: both sides run from `pre ++ mid ++ P :: post` to
`pre ++ P :: mid' ++ post`. -/
theorem BWord.bandsFrom_passDown (d : Bool) (pre post : List L) (P : L) {mid mid' : List L} {u : BWord L}
    (hu : BWord.bandsFrom mid u = some mid') :
    BWord.bandsFrom (pre ++ mid ++ P :: post) (BWord.crossDown pre.length mid'.length d ++ u.shiftPos pre.length) =
      BWord.bandsFrom (pre ++ mid ++ P :: post)
        (u.shiftPos (pre.length + 1) ++ BWord.crossDown pre.length mid.length d) := by
  have h1 : BWord.bandsFrom (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      some (pre ++ P :: mid' ++ post) := by
    simpa using BWord.bandsFrom_shiftPos (pre ++ [P]) post hu
  rw [BWord.bandsFrom_append, BWord.bandsFrom_shiftPos pre (P :: post) hu, Option.bind_some,
    BWord.bandsFrom_crossDown, BWord.bandsFrom_append, BWord.bandsFrom_crossDown, Option.bind_some, h1]

/-- **A band passes a block downward**: a band `P` crossing all bands of a part `u` of the drawing on the bands `mid`
below it, all crossings of sense `d`, can cross before `u` acts or after it. -/
theorem BWord.evalFrom_passDown (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post : List L) (P : L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) :
    BWord.evalFrom a ν (pre ++ mid ++ P :: post) (BWord.crossDown pre.length mid'.length d ++ u.shiftPos pre.length) =
      BWord.evalFrom a ν (pre ++ mid ++ P :: post)
        (u.shiftPos (pre.length + 1) ++ BWord.crossDown pre.length mid.length d) := by
  have h1 : BWord.bandsFrom (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      some (pre ++ P :: mid' ++ post) := by
    simpa using BWord.bandsFrom_shiftPos (pre ++ [P]) post hu
  have h2 : BWord.evalFrom a ν (pre ++ P :: mid ++ post) (u.shiftPos (pre.length + 1)) =
      sh (bandStrands ν pre + ν P) (BWord.evalFrom a ν mid u) := by
    simpa using BWord.evalFrom_shiftPos a ν (pre ++ [P]) post hu
  rw [BWord.evalFrom_append a ν _ (BWord.bandsFrom_shiftPos pre (P :: post) hu), BWord.evalFrom_crossDown,
    BWord.evalFrom_shiftPos a ν pre (P :: post) hu,
    BWord.evalFrom_append a ν _ (BWord.bandsFrom_crossDown pre P d mid post), h2, BWord.evalFrom_crossDown]
  have key := congrArg (sh (bandStrands ν pre)) (BWord.bundleX_evalFrom_right a d ν hu hadm (ν P))
  rw [sh_mul, sh_mul, sh_bundleX_eA, sh_bundleX_eA, sh_sh, zero_add] at key
  exact key

/-- **A band passes a block downward in a closed word.** -/
theorem BWord.eval_passDown (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post : List L) (P : L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) (A : BWord L)
    {B : BWord L} (hB : BWord.bands B = some (pre ++ mid ++ P :: post)) :
    BWord.eval a ν (A ++ (BWord.crossDown pre.length mid'.length d ++ u.shiftPos pre.length) ++ B) =
      BWord.eval a ν (A ++ (u.shiftPos (pre.length + 1) ++ BWord.crossDown pre.length mid.length d) ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_passDown d pre post P hu)
    (BWord.evalFrom_passDown a ν d pre post P hu hadm) A hB

/-! ### A run of bands passes a block -/

/-- The `p` adjacent bands at positions `j, …, j + p - 1` crossing the `n` bands above them, the top band first, all
crossings of sense `d`; the run ends at positions `j + n, …, j + n + p - 1`. -/
def BWord.crossRunUp (j p n : ℕ) (d : Bool) : BWord L :=
  (List.range p).flatMap fun t => BWord.crossUp (j + t) n d

/-- The `p` adjacent bands at positions `j + n, …, j + n + p - 1` crossing the `n` bands below them, the bottom band
first, all crossings of sense `d`; the run ends at positions `j, …, j + p - 1`. -/
def BWord.crossRunDown (j p n : ℕ) (d : Bool) : BWord L :=
  (List.range p).reverse.flatMap fun t => BWord.crossDown (j + t) n d

omit [Inhabited L] in
@[simp] theorem BWord.crossRunUp_zero (j n : ℕ) (d : Bool) : (BWord.crossRunUp j 0 n d : BWord L) = [] := rfl

omit [Inhabited L] in
theorem BWord.crossRunUp_succ (j p n : ℕ) (d : Bool) :
    (BWord.crossRunUp j (p + 1) n d : BWord L) = BWord.crossUp j n d ++ BWord.crossRunUp (j + 1) p n d := by
  simp only [BWord.crossRunUp, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, add_zero]
  congr 1
  congr 1
  funext t
  congr 1
  omega

omit [Inhabited L] in
@[simp] theorem BWord.crossRunDown_zero (j n : ℕ) (d : Bool) : (BWord.crossRunDown j 0 n d : BWord L) = [] := rfl

omit [Inhabited L] in
theorem BWord.crossRunDown_succ (j p n : ℕ) (d : Bool) :
    (BWord.crossRunDown j (p + 1) n d : BWord L) = BWord.crossDown (j + p) n d ++ BWord.crossRunDown j p n d := by
  simp [BWord.crossRunDown, List.range_succ]

/-- **A run crossing up keeps the other bands**: from `pre ++ Ps ++ mid ++ post` to `pre ++ mid ++ Ps ++ post`. -/
theorem BWord.bandsFrom_crossRunUp (d : Bool) (pre Ps mid post : List L) :
    BWord.bandsFrom (pre ++ Ps ++ mid ++ post) (BWord.crossRunUp pre.length Ps.length mid.length d) =
      some (pre ++ mid ++ Ps ++ post) := by
  induction Ps generalizing pre with
  | nil => simp [BWord.bandsFrom]
  | cons Q Ps ih =>
    have h := ih (pre ++ [Q])
    rw [show (pre ++ [Q]).length = pre.length + 1 by simp,
      show pre ++ [Q] ++ Ps ++ mid ++ post = pre ++ Q :: Ps ++ mid ++ post by simp] at h
    rw [List.length_cons, BWord.crossRunUp_succ, BWord.bandsFrom_append, h, Option.bind_some,
      show pre ++ [Q] ++ mid ++ Ps ++ post = pre ++ Q :: mid ++ (Ps ++ post) by simp, BWord.bandsFrom_crossUp]
    simp

/-- **A run crossing down keeps the other bands**: from `pre ++ mid ++ Ps ++ post` to `pre ++ Ps ++ mid ++ post`. -/
theorem BWord.bandsFrom_crossRunDown (d : Bool) (pre Ps mid post : List L) :
    BWord.bandsFrom (pre ++ mid ++ Ps ++ post) (BWord.crossRunDown pre.length Ps.length mid.length d) =
      some (pre ++ Ps ++ mid ++ post) := by
  induction Ps using List.reverseRecOn generalizing post with
  | nil => simp [BWord.bandsFrom]
  | append_singleton Ps Q ih =>
    rw [List.length_append, List.length_singleton, BWord.crossRunDown_succ, BWord.bandsFrom_append,
      show pre ++ mid ++ (Ps ++ [Q]) ++ post = pre ++ mid ++ Ps ++ Q :: post by simp, ih, Option.bind_some,
      show pre.length + Ps.length = (pre ++ Ps).length by simp, BWord.bandsFrom_crossDown]
    simp

/-- **A run passes a block upward, bands**: both sides run from `pre ++ Ps ++ mid ++ post` to
`pre ++ mid' ++ Ps ++ post`. -/
theorem BWord.bandsFrom_passRunUp (d : Bool) (pre post Ps : List L) {mid mid' : List L} {u : BWord L}
    (hu : BWord.bandsFrom mid u = some mid') :
    BWord.bandsFrom (pre ++ Ps ++ mid ++ post)
        (BWord.crossRunUp pre.length Ps.length mid'.length d ++ u.shiftPos (pre.length + Ps.length)) =
      BWord.bandsFrom (pre ++ Ps ++ mid ++ post)
        (u.shiftPos pre.length ++ BWord.crossRunUp pre.length Ps.length mid.length d) := by
  have h1 := BWord.bandsFrom_shiftPos (pre ++ Ps) post hu
  rw [List.length_append] at h1
  have h2 := BWord.bandsFrom_shiftPos pre (Ps ++ post) hu
  rw [BWord.bandsFrom_append, h1, Option.bind_some, BWord.bandsFrom_crossRunUp, BWord.bandsFrom_append,
    BWord.bandsFrom_crossRunUp, Option.bind_some, List.append_assoc (pre ++ mid), h2, List.append_assoc]

/-- **A run of bands passes a block upward**: the adjacent bands `Ps` crossing all bands of a part `u` of the drawing on
the bands `mid` above them, all crossings of sense `d`, can cross before `u` acts or after it. -/
theorem BWord.evalFrom_passRunUp (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post Ps : List L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) :
    BWord.evalFrom a ν (pre ++ Ps ++ mid ++ post)
        (BWord.crossRunUp pre.length Ps.length mid'.length d ++ u.shiftPos (pre.length + Ps.length)) =
      BWord.evalFrom a ν (pre ++ Ps ++ mid ++ post)
        (u.shiftPos pre.length ++ BWord.crossRunUp pre.length Ps.length mid.length d) := by
  induction Ps generalizing pre with
  | nil => simp
  | cons Q Ps ih =>
    have e : pre ++ Q :: Ps ++ mid ++ post = pre ++ [Q] ++ Ps ++ mid ++ post := by simp
    have hl : (pre ++ [Q]).length = pre.length + 1 := by simp
    have ih' := ih (pre ++ [Q])
    have hb' := BWord.bandsFrom_passRunUp d (pre ++ [Q]) post Ps hu
    rw [hl] at ih' hb'
    have hR : BWord.bandsFrom (pre ++ [Q] ++ Ps ++ mid ++ post)
        (BWord.crossRunUp (pre.length + 1) Ps.length mid.length d) = some (pre ++ Q :: mid ++ (Ps ++ post)) := by
      rw [← hl, BWord.bandsFrom_crossRunUp]; simp
    have hP := BWord.evalFrom_rewrite_mid a ν hR (BWord.bandsFrom_passUp d pre (Ps ++ post) Q hu)
      (BWord.evalFrom_passUp a ν d pre (Ps ++ post) Q hu hadm) []
    simp only [List.nil_append] at hP
    rw [e, List.length_cons, BWord.crossRunUp_succ, BWord.crossRunUp_succ,
      List.append_assoc (BWord.crossUp pre.length mid'.length d),
      show pre.length + (Ps.length + 1) = pre.length + 1 + Ps.length by omega,
      BWord.evalFrom_rewrite a ν hb' ih' (BWord.crossUp pre.length mid'.length d),
      ← List.append_assoc (BWord.crossUp pre.length mid'.length d), hP,
      List.append_assoc (BWord.shiftPos pre.length u)]

/-- **A run of bands passes a block upward in a closed word.** -/
theorem BWord.eval_passRunUp (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post Ps : List L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) (A : BWord L)
    {B : BWord L} (hB : BWord.bands B = some (pre ++ Ps ++ mid ++ post)) :
    BWord.eval a ν
        (A ++ (BWord.crossRunUp pre.length Ps.length mid'.length d ++ u.shiftPos (pre.length + Ps.length)) ++ B) =
      BWord.eval a ν (A ++ (u.shiftPos pre.length ++ BWord.crossRunUp pre.length Ps.length mid.length d) ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_passRunUp d pre post Ps hu)
    (BWord.evalFrom_passRunUp a ν d pre post Ps hu hadm) A hB

/-- **A run passes a block downward, bands**: both sides run from `pre ++ mid ++ Ps ++ post` to
`pre ++ Ps ++ mid' ++ post`. -/
theorem BWord.bandsFrom_passRunDown (d : Bool) (pre post Ps : List L) {mid mid' : List L} {u : BWord L}
    (hu : BWord.bandsFrom mid u = some mid') :
    BWord.bandsFrom (pre ++ mid ++ Ps ++ post)
        (BWord.crossRunDown pre.length Ps.length mid'.length d ++ u.shiftPos pre.length) =
      BWord.bandsFrom (pre ++ mid ++ Ps ++ post)
        (u.shiftPos (pre.length + Ps.length) ++ BWord.crossRunDown pre.length Ps.length mid.length d) := by
  have h1 := BWord.bandsFrom_shiftPos (pre ++ Ps) post hu
  rw [List.length_append] at h1
  have h2 := BWord.bandsFrom_shiftPos pre (Ps ++ post) hu
  have hL : BWord.bandsFrom (pre ++ mid ++ Ps ++ post)
      (BWord.crossRunDown pre.length Ps.length mid'.length d ++ u.shiftPos pre.length) =
        some (pre ++ Ps ++ mid' ++ post) := by
    rw [BWord.bandsFrom_append, show pre ++ mid ++ Ps ++ post = pre ++ mid ++ (Ps ++ post) by simp, h2,
      Option.bind_some, show pre ++ mid' ++ (Ps ++ post) = pre ++ mid' ++ Ps ++ post by simp,
      BWord.bandsFrom_crossRunDown]
  rw [hL, BWord.bandsFrom_append, BWord.bandsFrom_crossRunDown, Option.bind_some, h1]

/-- **A run of bands passes a block downward**: the adjacent bands `Ps` crossing all bands of a part `u` of the drawing
on the bands `mid` below them, all crossings of sense `d`, can cross before `u` acts or after it. -/
theorem BWord.evalFrom_passRunDown (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post Ps : List L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) :
    BWord.evalFrom a ν (pre ++ mid ++ Ps ++ post)
        (BWord.crossRunDown pre.length Ps.length mid'.length d ++ u.shiftPos pre.length) =
      BWord.evalFrom a ν (pre ++ mid ++ Ps ++ post)
        (u.shiftPos (pre.length + Ps.length) ++ BWord.crossRunDown pre.length Ps.length mid.length d) := by
  induction Ps using List.reverseRecOn generalizing post with
  | nil => simp
  | append_singleton Ps Q ih =>
    have e : pre ++ mid ++ (Ps ++ [Q]) ++ post = pre ++ mid ++ Ps ++ Q :: post := by simp
    have hR : BWord.bandsFrom (pre ++ mid ++ Ps ++ Q :: post)
        (BWord.crossRunDown pre.length Ps.length mid.length d) = some ((pre ++ Ps) ++ mid ++ Q :: post) := by
      rw [BWord.bandsFrom_crossRunDown]
    have hP := BWord.evalFrom_rewrite_mid a ν hR (BWord.bandsFrom_passDown d (pre ++ Ps) post Q hu)
      (BWord.evalFrom_passDown a ν d (pre ++ Ps) post Q hu hadm) []
    simp only [List.nil_append, List.length_append] at hP
    rw [e, List.length_append, List.length_singleton, BWord.crossRunDown_succ, BWord.crossRunDown_succ,
      List.append_assoc (BWord.crossDown (pre.length + Ps.length) mid'.length d),
      BWord.evalFrom_rewrite a ν (BWord.bandsFrom_passRunDown d pre (Q :: post) Ps hu)
        (ih (Q :: post)) (BWord.crossDown (pre.length + Ps.length) mid'.length d),
      ← List.append_assoc (BWord.crossDown (pre.length + Ps.length) mid'.length d), hP,
      show pre.length + (Ps.length + 1) = pre.length + Ps.length + 1 by omega,
      List.append_assoc (BWord.shiftPos (pre.length + Ps.length + 1) u)]

/-- **A run of bands passes a block downward in a closed word.** -/
theorem BWord.eval_passRunDown (a : kˣ) (ν : L → ℕ) (d : Bool) (pre post Ps : List L) {mid mid' : List L}
    {u : BWord L} (hu : BWord.bandsFrom mid u = some mid') (hadm : BWord.AdmFrom ν mid u) (A : BWord L)
    {B : BWord L} (hB : BWord.bands B = some (pre ++ mid ++ Ps ++ post)) :
    BWord.eval a ν (A ++ (BWord.crossRunDown pre.length Ps.length mid'.length d ++ u.shiftPos pre.length) ++ B) =
      BWord.eval a ν
        (A ++ (u.shiftPos (pre.length + Ps.length) ++ BWord.crossRunDown pre.length Ps.length mid.length d) ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_passRunDown d pre post Ps hu)
    (BWord.evalFrom_passRunDown a ν d pre post Ps hu hadm) A hB

/-! ### Admissibility by a check -/

section Check

variable [DecidableEq L]

/-- The check of one generator on the bands `bs`: equal labels at a cap, and the vertex of a `V` (band `i` splits into
`x`, `y`: the triple `(x, y, bs_i)`) or of a `W` (bands `i`, `i + 1` fuse into `e`: the triple `(bs_i, bs_{i+1}, e)`)
listed in `T`. -/
def BGenB.admCheck (T : List (L × L × L)) (bs : List L) : BGenB L → Bool
  | .cap i => decide (bs.getD i default = bs.getD (i + 1) default)
  | .V i x y => decide ((x, y, bs.getD i default) ∈ T)
  | .W i e => decide ((bs.getD i default, bs.getD (i + 1) default, e) ∈ T)
  | _ => true

/-- The check of a band word run from the bands `bs`: every generator passes `BGenB.admCheck` on the bands below it. -/
def BWord.admCheck (T : List (L × L × L)) (bs : List L) : BWord L → Bool
  | [] => true
  | g :: w => BWord.admCheck T bs w && match BWord.bandsFrom bs w with
    | none => true
    | some bs' => g.admCheck T bs'

omit [Inhabited L] [DecidableEq L] in
/-- A vertex with the parity and triangle conditions has its number of turned strands. -/
lemma exists_turn_of_triOK {x y e : ℕ} (h : Even (x + y + e) ∧ e ≤ x + y ∧ x ≤ y + e ∧ y ≤ x + e) :
    ∃ f, f ≤ x ∧ f ≤ y ∧ e + 2 * f = x + y := by
  obtain ⟨⟨r, hr⟩, h1, h2, h3⟩ := h
  exact ⟨r - e, by omega, by omega, by omega⟩

/-- A generator passing the check satisfies its conditions, when every listed vertex satisfies the parity and
triangle conditions. -/
theorem BGenB.adm_of_admCheck (ν : L → ℕ) (T : List (L × L × L)) (hT : ∀ v ∈ T, TriOK ν v) {bs : List L}
    (g : BGenB L) (h : g.admCheck T bs = true) : g.Adm ν bs := by
  cases g with
  | cap i =>
    simp only [BGenB.admCheck, decide_eq_true_eq] at h
    simp only [BGenB.Adm, h]
  | V i x y =>
    simp only [BGenB.admCheck, decide_eq_true_eq] at h
    exact exists_turn_of_triOK (hT _ h)
  | W i e =>
    simp only [BGenB.admCheck, decide_eq_true_eq] at h
    exact exists_turn_of_triOK (hT _ h)
  | cup => trivial
  | jw => trivial
  | X => trivial

/-- **Admissibility by a check**: a band word passing `BWord.admCheck T bs` satisfies the conditions of the block
pass (`BWord.AdmFrom`) when every vertex listed in `T` satisfies the parity and triangle conditions; so the passes
apply to words with symbolic colours. -/
theorem BWord.admFrom_of_admCheck (ν : L → ℕ) (T : List (L × L × L)) (hT : ∀ v ∈ T, TriOK ν v) {bs : List L} :
    ∀ {u : BWord L}, BWord.admCheck T bs u = true → BWord.AdmFrom ν bs u
  | [], _ => trivial
  | g :: w, h => by
    simp only [BWord.admCheck, Bool.and_eq_true] at h
    refine ⟨BWord.admFrom_of_admCheck ν T hT h.1, fun bs' hb => ?_⟩
    have h2 := h.2
    rw [hb] at h2
    exact BGenB.adm_of_admCheck ν T hT g h2

end Check

/-! ### Non-vacuity -/

/-- Non-vacuity: a pair of opposite crossings of two cupped bands cancels in a closed word. -/
example (a : kˣ) :
    BWord.eval a (fun n : ℕ => n) ([] ++ [.X 1 (!true), .X 1 true] ++ [.cup 0 1, .cup 0 2]) =
      BWord.eval a (fun n : ℕ => n) ([] ++ [.cup 0 1, .cup 0 2]) :=
  BWord.eval_crossCancel a _ (bs := [1, 1, 2, 2]) (by decide) true [] (by decide)

/-- Non-vacuity: a band of one strand passes a projector on the band above it. -/
example (a : kˣ) :
    BWord.evalFrom a (fun n : ℕ => n) [1, 2] (BWord.crossUp 0 1 true ++ BWord.shiftPos 1 [.jw 0]) =
      BWord.evalFrom a (fun n : ℕ => n) [1, 2] (BWord.shiftPos 0 [.jw 0] ++ BWord.crossUp 0 1 true) :=
  BWord.evalFrom_passUp a _ true [] [] 1 (mid := [2]) (mid' := [2]) (u := [.jw 0]) (by decide)
    (by simp [BWord.AdmFrom, BGenB.Adm])

/-- Non-vacuity: a run of two bands passes a cup closed by its cap on the band below them. -/
example (a : kˣ) :
    BWord.evalFrom a (fun n : ℕ => n) [2, 1, 1]
        (BWord.crossRunDown 0 2 1 false ++ BWord.shiftPos 0 [.cap 1, .cup 1 3]) =
      BWord.evalFrom a (fun n : ℕ => n) [2, 1, 1]
        (BWord.shiftPos 2 [.cap 1, .cup 1 3] ++ BWord.crossRunDown 0 2 1 false) :=
  BWord.evalFrom_passRunDown a _ false [] [] [1, 1] (mid := [2]) (mid' := [2]) (u := [.cap 1, .cup 1 3])
    (by decide)
    (by simp [BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm])

/-- Non-vacuity: a vertex listed with the triangle conditions passes the check. -/
example : BWord.admCheck [((1 : ℕ), 1, 2)] [] [BGenB.V 0 1 1, .cup 0 2] = true := by decide

end Lightlike.TemperleyLieb
