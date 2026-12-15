import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.TemperleyLieb.CrossingRotate
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TuraevViro.Star33BeforeJoin

/-!
# A band passes a node on either side: the side switch and the bent-vertex slide

A band of `c` strands that crosses part of the legs of a sub-diagram `Z` can be redrawn crossing the complementary
legs instead, with the senses of the crossings fixed: the band passes the node on its other side. For a Temperley–Lieb
word `Z` from `n₁ + n₂` to `m` strands (any word: cups, caps, vertices, crossings of its own):

* **the side switch on the inputs** (`sideSwitch_in`): a band crossing the right part `n₂` of the inputs is the band
  crossing the left part `n₁` backwards, `Z` on its right, and the band crossing all the outputs,
  `Z · X_d(n₁; c, n₂) = X_d(0; c, m) · sh_c Z · X_{¬d}(0; n₁, c)`;
* **the side switch on the outputs** (`sideSwitch_out`), the same for a band crossing the right part `m₂` of the
  outputs of a word from `n` to `m₁ + m₂` strands,
  `X_d(m₁; m₂, c) · Z = X_{¬d}(0; c, m₁) · sh_c Z · X_d(0; n, c)`.

With `n₁ = 0` (`m₁ = 0`) these are the block passes `bundleX_mul_word_left`, `bundleX_mul_word_right`.

As band-word rewrites, with the box moves of `BandBoxRewrite.lean`, they give the **bent-vertex slides**: a band
crossing the leg `y` of a vertex whose other leg is bent by a cap (`BWord.evalFrom_bentV2`) or a cup
(`BWord.evalFrom_bentW1`) is the band crossing the other legs of the rotated vertex. The far-end slides of the
crossed bands of the 15j word are instances.

Two band words acting on disjoint bands commute (`BWord.evalFrom_interchange`): a word on the first bands passes a
word on the bands to their right. This is the far commutation used to bring two generators next to each other before
a box move.

For: rewriting the 15j word of the Crane–Yetter state sum at the far end of a crossed band, so that the band can be
freed of its crossings there; any isotopy that moves a band from one side of a node to the other.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-! ### The side switch -/

/-- The crossing of either sense is a Temperley–Lieb coefficient. -/
theorem isTL_crossCoef (a : kˣ) (d : Bool) :
    IsTL (-(crossCoef a d ^ 2 + (crossCoef a d)⁻¹ ^ 2)) (eA (k := k) a) := by
  cases d
  · simpa [crossCoef] using isTL_eA_inv (k := k) a
  · simpa [crossCoef] using isTL_eA (k := k) a

/-- **The side switch on the inputs**: for a word `Z` from `n₁ + n₂` to `m` strands, a band of `c` strands crossing
the right part `n₂` of its inputs (sense `d`) is the band crossing the left part `n₁` backwards (sense `¬d`), then `Z`
on its right, then the band crossing all `m` outputs (sense `d`):
`Z · X_d(n₁; c, n₂) = X_d(0; c, m) · sh_c Z · X_{¬d}(0; n₁, c)`. -/
theorem sideSwitch_in (a : kˣ) (d : Bool) {n₁ n₂ m c : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) (n₁ + n₂) m Z) :
    Z * bundleX (crossCoef a d) (eA a) n₁ c n₂ =
      bundleX (crossCoef a d) (eA a) 0 c m * sh c Z * bundleX (crossCoef a (!d)) (eA a) 0 n₁ c := by
  have hL := bundleX_mul_word_left a d c hZ
  have hA := bundleX_add_right' (A := Module.End k (ModelSpace k)) (crossCoef a d) (eA a) 0 c n₁ n₂
  rw [zero_add] at hA
  have hC := bundleX_crossCoef_cancel (k := k) a d 0 c n₁
  calc Z * bundleX (crossCoef a d) (eA a) n₁ c n₂
      = Z * bundleX (crossCoef a d) (eA a) n₁ c n₂ *
          (bundleX (crossCoef a d) (eA a) 0 c n₁ * bundleX (crossCoef a (!d)) (eA a) 0 n₁ c) := by
        rw [hC, mul_one]
    _ = Z * (bundleX (crossCoef a d) (eA a) n₁ c n₂ * bundleX (crossCoef a d) (eA a) 0 c n₁) *
          bundleX (crossCoef a (!d)) (eA a) 0 n₁ c := by simp only [mul_assoc]
    _ = bundleX (crossCoef a d) (eA a) 0 c m * sh c Z * bundleX (crossCoef a (!d)) (eA a) 0 n₁ c := by
        rw [← hA, ← hL]

/-- **The side switch on the outputs**: for a word `Z` from `n` to `m₁ + m₂` strands, a band of `c` strands crossing
the right part `m₂` of its outputs (sense `d`) is the band crossing all `n` inputs (sense `d`), then `Z` on its right,
then the band crossing the left part `m₁` of the outputs backwards (sense `¬d`):
`X_d(m₁; m₂, c) · Z = X_{¬d}(0; c, m₁) · sh_c Z · X_d(0; n, c)`. -/
theorem sideSwitch_out (a : kˣ) (d : Bool) {n m₁ m₂ c : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n (m₁ + m₂) Z) :
    bundleX (crossCoef a d) (eA a) m₁ m₂ c * Z =
      bundleX (crossCoef a (!d)) (eA a) 0 c m₁ * sh c Z * bundleX (crossCoef a d) (eA a) 0 n c := by
  have hR := bundleX_mul_word_right a d c hZ
  have hS := bundleX_split_at_coef a (isTL_crossCoef a d) 0 m₁ c m₂
  rw [zero_add] at hS
  have hC := bundleX_crossCoef_cancel (k := k) a (!d) 0 c m₁
  rw [Bool.not_not] at hC
  calc bundleX (crossCoef a d) (eA a) m₁ m₂ c * Z
      = (bundleX (crossCoef a (!d)) (eA a) 0 c m₁ * bundleX (crossCoef a d) (eA a) 0 m₁ c) *
          bundleX (crossCoef a d) (eA a) m₁ m₂ c * Z := by rw [hC, one_mul]
    _ = bundleX (crossCoef a (!d)) (eA a) 0 c m₁ *
          (bundleX (crossCoef a d) (eA a) 0 m₁ c * bundleX (crossCoef a d) (eA a) m₁ m₂ c * Z) := by
        simp only [mul_assoc]
    _ = bundleX (crossCoef a (!d)) (eA a) 0 c m₁ * sh c Z * bundleX (crossCoef a d) (eA a) 0 n c := by
        rw [← hS, hR, mul_assoc]

/-- The translate of a bundle crossing of any parameter, at any position. -/
theorem sh_bundleX_pos (a : kˣ) (c : k) (t s m n : ℕ) :
    sh t (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) = bundleX c (eA a) (s + t) m n := by
  rw [← sh_bundleX_gen a c s m n, sh_sh, sh_bundleX_gen, add_comm t s]

/-- The side switch on the inputs, translated by `s` strands. -/
theorem sideSwitch_in_sh (a : kˣ) (d : Bool) (s : ℕ) {n₁ n₂ m c : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) (n₁ + n₂) m Z) :
    sh s Z * bundleX (crossCoef a d) (eA a) (s + n₁) c n₂ =
      bundleX (crossCoef a d) (eA a) s c m * sh (s + c) Z * bundleX (crossCoef a (!d)) (eA a) s n₁ c := by
  have h := congrArg (sh s) (sideSwitch_in a d (c := c) hZ)
  simp only [sh_mul, sh_bundleX_pos, sh_sh, zero_add] at h
  rw [add_comm n₁ s] at h
  exact h

/-! ### The bent-vertex slides as operator identities -/

/-- **A band crossing the right leg of a vertex bent down by a cap** (operator form): on the strands
`[s | e | c | y]`, with `y` bent down, the band `c` crossing the leg `y` is the band crossing the channel `e` backwards,
then the dual vertex `W(e, y → x)` (the rotated vertex) on its right, then the band crossing `x`:
`N*(s + x, y) · sh_s V(x, y) · X_d(s + e; c, y) = X_d(s; c, x) · sh_{s+c} W(e, y) · X_{¬d}(s; e, c)`. -/
theorem bentV2_op (a : kˣ) (d : Bool) (s : ℕ) {x y e c : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < y → chebD (loopVal (a ^ 2)) j ≠ 0) :
    nestCap (a ^ 2) (s + x) y * sh s (Vop (a ^ 2) x y ((x + y - e) / 2)) *
        bundleX (crossCoef a d) (eA a) (s + e) c y =
      bundleX (crossCoef a d) (eA a) s c x * sh (s + c) (Wop (a ^ 2) e y ((e + y - x) / 2)) *
        bundleX (crossCoef a (!d)) (eA a) s e c := by
  rw [nestCap_sh_Vop_rot_right (a ^ 2) s hp hxy hx hy hd]
  obtain ⟨t, ht⟩ := hp
  have hW : IsTLWord (a ^ 2) (e + y) x (Wop (a ^ 2) e y ((e + y - x) / 2)) := by
    have h := isTLWord_sh_Wop (a ^ 2) (p := 0) (x := e) (y := y) (f := (e + y - x) / 2) (m := x)
      (by omega) (by omega) (by omega)
    rw [sh_zero_left, show x + 2 * ((e + y - x) / 2) = e + y by omega] at h
    exact h
  exact sideSwitch_in_sh a d s hW

/-- **A band passes a vertex from its input to both its outputs** (operator form): on the strands `[s | y | c]`, the
band `c` crossing the input `y` of the vertex `V(y → x, e)` crosses both its outputs afterwards:
`sh_{s+c} V(x, e) · X_d(s; y, c) = X_d(s; x, c) · X_d(s + x; e, c) · sh_s V(x, e)`. -/
theorem slideV_op (a : kˣ) (d : Bool) (s : ℕ) {x y e c : ℕ}
    (hf : ∃ f, f ≤ x ∧ f ≤ e ∧ y + 2 * f = x + e) :
    sh (s + c) (Vop (a ^ 2) x e ((x + e - y) / 2)) * bundleX (crossCoef a d) (eA a) s y c =
      bundleX (crossCoef a d) (eA a) s x c * bundleX (crossCoef a d) (eA a) (s + x) e c *
        sh s (Vop (a ^ 2) x e ((x + e - y) / 2)) := by
  obtain ⟨f, hfx, hfe, hfy⟩ := hf
  have hV : IsTLWord (a ^ 2) y (x + e) (Vop (a ^ 2) x e ((x + e - y) / 2)) := by
    have h := isTLWord_sh_Vop (a ^ 2) (p := 0) (x := x) (y := e) (f := (x + e - y) / 2) (m := y)
      (by omega) (by omega) (by omega)
    rw [sh_zero_left, show y + 2 * ((x + e - y) / 2) = x + e by omega] at h
    exact h
  have hR := congrArg (sh s) (bundleX_mul_word_right a d c hV)
  simp only [sh_mul, sh_bundleX_pos, sh_sh, zero_add] at hR
  have hS := bundleX_split_at_coef a (isTL_crossCoef a d) s x c e
  rw [← hR, hS]

/-- **A band crossing the left input of a dual vertex whose other input is bent up by a cup** (operator form): on the
strands `[s | y | c]`, the band `c` crossing the leg `y` of the dual vertex `W(x, y → e)` whose leg `x` comes from a
cup is the band crossing both legs `x`, `e` of the rotated vertex `V(y → x, e)`:
`sh_{s+c+x} W(x, y) · N(s + c, x) · X_d(s; y, c) = X_d(s; x, c) · X_d(s + x; e, c) · sh_s V(x, e)`. -/
theorem bentW1_op (a : kˣ) (d : Bool) (s : ℕ) {x y e c : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < x → chebD (loopVal (a ^ 2)) j ≠ 0) :
    sh (s + c + x) (Wop (a ^ 2) x y ((x + y - e) / 2)) * nestCup (a ^ 2) (s + c) x *
        bundleX (crossCoef a d) (eA a) s y c =
      bundleX (crossCoef a d) (eA a) s x c * bundleX (crossCoef a d) (eA a) (s + x) e c *
        sh s (Vop (a ^ 2) x e ((x + e - y) / 2)) := by
  rw [sh_Wop_nestCup_rot_left (a ^ 2) (s + c) hp hxy hx hy hd]
  obtain ⟨t, ht⟩ := hp
  exact slideV_op a d s ⟨(x + e - y) / 2, by omega, by omega, by omega⟩

/-! ### The bent-vertex slides as band-word rewrites -/

section Slides

variable {L : Type*} [Inhabited L] (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

/-- **BS-V2, bands**: `[cap (i+1), V i x y', X (i+1) d]` and `[X i d, W (i+1) x, X i (¬d)]` have the same bands from
`l₁ ++ e :: c :: y :: l₂`, `i = |l₁|`, when `y'` is `y`. -/
theorem BWord.bandsFrom_bentV2 (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ e :: c :: y :: l₂) [.cap (i + 1), .V i x y, .X (i + 1) d] =
      BWord.bandsFrom (l₁ ++ e :: c :: y :: l₂) [.X i d, .W (i + 1) x, .X i (!d)] := by
  subst hi; box_simp

/-- **BS-V2, the bent-vertex slide at a cap**: on the bands `l₁ ++ e :: c :: y :: l₂`, `i = |l₁|`, the band `c`
crossing the leg `y` of the vertex `V(e → x, y)` whose leg `y` is then bent down by a cap is the band crossing the
channel `e` backwards and then the leg `x` of the rotated vertex `W(e, y → x)`:
`[cap (i+1), V i x y, X (i+1) d] = [X i d, W (i+1) x, X i (¬d)]` (Lean list order). -/
theorem BWord.evalFrom_bentV2 (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i)
    (hp : Even (ν x + ν y + ν e)) (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν y → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ e :: c :: y :: l₂) [.cap (i + 1), .V i x y, .X (i + 1) d] =
      BWord.evalFrom a ν (l₁ ++ e :: c :: y :: l₂) [.X i d, .W (i + 1) x, .X i (!d)] := by
  subst hi; box_simp
  have h := bentV2_op a d (bandStrands ν l₁) (c := ν c) hp hxy hx hy hd
  cases d <;> simpa [crossCoef, strandsBelow_length_append, mul_assoc, add_assoc] using h

/-- **BS-W1, bands**: `[W (i+2) e, cup (i+1) x, X i d]` and `[X i d, X (i+1) d, V i x e]` have the same bands from
`l₁ ++ y :: c :: l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_bentW1 (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ y :: c :: l₂) [.W (i + 2) e, .cup (i + 1) x, .X i d] =
      BWord.bandsFrom (l₁ ++ y :: c :: l₂) [.X i d, .X (i + 1) d, .V i x e] := by
  subst hi; box_simp

/-- **BS-W1, the bent-vertex slide at a cup**: on the bands `l₁ ++ y :: c :: l₂`, `i = |l₁|`, the band `c` crossing
the leg `y` of the dual vertex `W(x, y → e)` whose leg `x` comes from a cup is the band crossing both legs `x`, `e` of
the rotated vertex `V(y → x, e)`: `[W (i+2) e, cup (i+1) x, X i d] = [X i d, X (i+1) d, V i x e]` (Lean list
order). -/
theorem BWord.evalFrom_bentW1 (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i)
    (hp : Even (ν x + ν y + ν e)) (hxy : ν e ≤ ν x + ν y) (hx : ν x ≤ ν y + ν e) (hy : ν y ≤ ν x + ν e)
    (hd : ∀ j, j < ν x → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ y :: c :: l₂) [.W (i + 2) e, .cup (i + 1) x, .X i d] =
      BWord.evalFrom a ν (l₁ ++ y :: c :: l₂) [.X i d, .X (i + 1) d, .V i x e] := by
  subst hi; box_simp
  have h := bentW1_op a d (bandStrands ν l₁) (c := ν c) hp hxy hx hy hd
  cases d <;> simpa [crossCoef, strandsBelow_length_append, mul_assoc, add_assoc] using h

/-- **The vertex slide, bands**: `[V (i+1) x e, X i d]` and `[X i d, X (i+1) d, V i x e]` have the same bands from
`l₁ ++ y :: c :: l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_slideV (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ y :: c :: l₂) [.V (i + 1) x e, .X i d] =
      BWord.bandsFrom (l₁ ++ y :: c :: l₂) [.X i d, .X (i + 1) d, .V i x e] := by
  subst hi; box_simp

/-- **The vertex slide**: on the bands `l₁ ++ y :: c :: l₂`, `i = |l₁|`, the band `c` crossing the input `y` of the
vertex `V(y → x, e)` is the band crossing both its outputs: `[V (i+1) x e, X i d] = [X i d, X (i+1) d, V i x e]`
(Lean list order). The only condition is the triangle condition at the vertex. -/
theorem BWord.evalFrom_slideV (x y e c : L) (d : Bool) {i : ℕ} (hi : l₁.length = i)
    (hf : ∃ f, f ≤ ν x ∧ f ≤ ν e ∧ ν y + 2 * f = ν x + ν e) :
    BWord.evalFrom a ν (l₁ ++ y :: c :: l₂) [.V (i + 1) x e, .X i d] =
      BWord.evalFrom a ν (l₁ ++ y :: c :: l₂) [.X i d, .X (i + 1) d, .V i x e] := by
  subst hi; box_simp
  have h := slideV_op a d (bandStrands ν l₁) (c := ν c) hf
  cases d <;> simpa [crossCoef, strandsBelow_length_append, mul_assoc, add_assoc] using h

end Slides

/-! ### Words on disjoint bands commute -/

section Interchange

variable {L : Type*} [Inhabited L]

/-- A generator moved `t` bands to the right. -/
def BGenB.shiftIdx (t : ℕ) : BGenB L → BGenB L
  | .cup i ℓ => .cup (i + t) ℓ
  | .cap i => .cap (i + t)
  | .jw i => .jw (i + t)
  | .V i x y => .V (i + t) x y
  | .W i e => .W (i + t) e
  | .X i d => .X (i + t) d

/-- A band word moved `t` bands to the right. -/
def BWord.shiftIdx (t : ℕ) (w : BWord L) : BWord L := w.map (BGenB.shiftIdx t)

omit [Inhabited L] in
lemma take_length_add_append' (l₁ r : List L) (j : ℕ) : (l₁ ++ r).take (j + l₁.length) = l₁ ++ r.take j := by
  rw [add_comm]; exact List.take_length_add_append j

omit [Inhabited L] in
lemma drop_length_add_append' (l₁ r : List L) (j : ℕ) : (l₁ ++ r).drop (j + l₁.length) = r.drop j := by
  rw [add_comm]; exact List.drop_length_add_append j

omit [Inhabited L] in
lemma drop_append_add_length (l₁ r : List L) (i j : ℕ) :
    (l₁ ++ r).drop (i + (l₁.length + j)) = r.drop (i + j) := by
  rw [show i + (l₁.length + j) = l₁.length + (i + j) by omega]; exact List.drop_length_add_append _

omit [Inhabited L] in
lemma getElem_append_add_length (l₁ r : List L) (i j : ℕ) (h : i + (l₁.length + j) < (l₁ ++ r).length) :
    (l₁ ++ r)[i + (l₁.length + j)] = r[i + j]'(by simp at h; omega) := by
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

omit [Inhabited L] in
lemma getElem?_append_add_length (l₁ r : List L) (i : ℕ) : (l₁ ++ r)[i + l₁.length]? = r[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

/-- A generator moved past the bands `l₁` acts on the bands `l₂` after them. -/
theorem BGenB.bands_shiftIdx (l₁ l₂ : List L) (g : BGenB L) :
    (g.shiftIdx l₁.length).bands (l₁ ++ l₂) = (g.bands l₂).map (l₁ ++ ·) := by
  cases g <;>
    simp only [BGenB.shiftIdx, BGenB.bands, List.length_append, take_length_add_append',
      drop_length_add_append', show ∀ j, j + 2 + l₁.length = (j + 2) + l₁.length from fun _ => rfl] <;>
    split_ifs <;> first | omega | simp_all [List.append_assoc, getD_length_add_append, add_comm, add_assoc,
      add_left_comm, take_length_add_append', drop_length_add_append', drop_append_add_length,
      getElem_append_add_length, getElem?_append_add_length]

/-- The operator of a generator moved past the bands `l₁` is its operator on `l₂`, moved past the strands of `l₁`. -/
theorem BGenB.op_shiftIdx (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L) (g : BGenB L) :
    (g.shiftIdx l₁.length).op a ν (l₁ ++ l₂) = sh (bandStrands ν l₁) (g.op a ν l₂) := by
  cases g <;>
    simp only [BGenB.shiftIdx, BGenB.op, add_comm _ l₁.length, strandsBelow_length_add_append,
      getD_length_add_append, show ∀ j, l₁.length + j + 1 = l₁.length + (j + 1) from fun _ => rfl,
      sh_nestCup, sh_nestCap, sh_jwAt, sh_sh, sh_bundleX_pos] <;>
    ring_nf

/-- A word moved past the bands `l₁` runs on the bands `l₂` after them. -/
theorem BWord.bandsFrom_shiftIdx (l₁ l₂ : List L) (w : BWord L) :
    BWord.bandsFrom (l₁ ++ l₂) (w.shiftIdx l₁.length) = (BWord.bandsFrom l₂ w).map (l₁ ++ ·) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [BWord.shiftIdx, List.map_cons, BWord.bandsFrom] at ih ⊢
    rw [ih]
    cases BWord.bandsFrom l₂ w with
    | none => rfl
    | some bs => simp [BGenB.bands_shiftIdx]

/-- **A word moved past the bands `l₁` is the word on `l₂` moved past the strands of `l₁`.** -/
theorem BWord.evalFrom_shiftIdx (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L) (w : BWord L) :
    BWord.evalFrom a ν (l₁ ++ l₂) (w.shiftIdx l₁.length) = sh (bandStrands ν l₁) (BWord.evalFrom a ν l₂ w) := by
  induction w with
  | nil => simp [BWord.shiftIdx, BWord.evalFrom, sh_one]
  | cons g w ih =>
    have hb := BWord.bandsFrom_shiftIdx l₁ l₂ w
    simp only [BWord.shiftIdx, List.map_cons, BWord.evalFrom] at ih hb ⊢
    rw [ih, hb, sh_mul]
    cases BWord.bandsFrom l₂ w with
    | none => simp [sh_zero]
    | some bs => simp [BGenB.op_shiftIdx]

/-- A generator that fits the bands `l₁` acts on `l₁ ++ l₂` as on `l₁`, the bands `l₂` untouched. -/
theorem BGenB.bands_append_right {l₁ l₁' : List L} (l₂ : List L) (g : BGenB L) (h : g.bands l₁ = some l₁') :
    g.bands (l₁ ++ l₂) = some (l₁' ++ l₂) := by
  cases g <;> simp only [BGenB.bands] at h ⊢ <;> split_ifs at h with hi <;> cases h <;>
    simp_all [List.take_append_of_le_length, List.drop_append_of_le_length, List.getElem?_append_left,
      show ∀ j, j + 1 < l₁.length → j + 2 ≤ l₁.length from fun _ h => h, List.append_assoc,
      show ∀ j, j + 1 < l₁.length → j ≤ l₁.length from fun _ h => by omega, show ∀ j, j + 1 < l₁.length → j < l₁.length from fun _ h => by omega, show ∀ j, j < l₁.length → j ≤ l₁.length from fun _ h => by omega] <;> omega

/-- The operator of a generator that fits the bands `l₁` does not see the bands `l₂` after them. -/
theorem BGenB.op_append_right (a : kˣ) (ν : L → ℕ) {l₁ l₁' : List L} (l₂ : List L) (g : BGenB L)
    (h : g.bands l₁ = some l₁') : g.op a ν (l₁ ++ l₂) = g.op a ν l₁ := by
  have hs : ∀ i, i ≤ l₁.length → strandsBelow ν (l₁ ++ l₂) i = strandsBelow ν l₁ i := fun i hi => by
    simp [strandsBelow, List.take_append_of_le_length hi]
  cases g <;> simp only [BGenB.bands] at h <;> split_ifs at h with hi <;> cases h <;>
    simp_all [BGenB.op, hs, List.getElem?_append_left,
      show ∀ j, j + 1 < l₁.length → j ≤ l₁.length from fun _ h => by omega, show ∀ j, j + 1 < l₁.length → j < l₁.length from fun _ h => by omega, show ∀ j, j < l₁.length → j ≤ l₁.length from fun _ h => by omega]

/-- A word that runs on the bands `l₁` runs on `l₁ ++ l₂` with the same bands after it and `l₂` untouched. -/
theorem BWord.bandsFrom_append_right {l₁ l₁' : List L} (l₂ : List L) (w : BWord L)
    (h : BWord.bandsFrom l₁ w = some l₁') : BWord.bandsFrom (l₁ ++ l₂) w = some (l₁' ++ l₂) := by
  induction w generalizing l₁' with
  | nil => simp only [BWord.bandsFrom, Option.some.injEq] at h ⊢; rw [h]
  | cons g w ih =>
    simp only [BWord.bandsFrom] at h ⊢
    obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [ih h1, Option.bind_some, BGenB.bands_append_right l₂ g h2]

/-- **A word that runs on the bands `l₁` has the same operator on `l₁ ++ l₂`.** -/
theorem BWord.evalFrom_append_right (a : kˣ) (ν : L → ℕ) {l₁ l₁' : List L} (l₂ : List L) (w : BWord L)
    (h : BWord.bandsFrom l₁ w = some l₁') : BWord.evalFrom a ν (l₁ ++ l₂) w = BWord.evalFrom a ν l₁ w := by
  induction w generalizing l₁' with
  | nil => rfl
  | cons g w ih =>
    simp only [BWord.bandsFrom] at h
    obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [BWord.evalFrom, BWord.bandsFrom_append_right l₂ w h1, h1, Option.map_some, Option.getD_some,
      BGenB.op_append_right a ν l₂ g h2, ih h1]

/-- **Words on disjoint bands commute**: a word `p` running on the bands `l₁` (to `l₁'`, satisfying its conditions)
and a word `r` on the bands `l₂` after them can be applied in either order:
`[r moved past l₁'] ++ [p] = [p] ++ [r moved past l₁]` from the bands `l₁ ++ l₂` (Lean list order, head last). -/
theorem BWord.evalFrom_interchange (a : kˣ) (ν : L → ℕ) {l₁ l₁' l₂ l₂' : List L} {p r : BWord L}
    (hp : BWord.bandsFrom l₁ p = some l₁') (hadm : BWord.AdmFrom ν l₁ p) (hr : BWord.bandsFrom l₂ r = some l₂') :
    BWord.evalFrom a ν (l₁ ++ l₂) (r.shiftIdx l₁'.length ++ p) =
      BWord.evalFrom a ν (l₁ ++ l₂) (p ++ r.shiftIdx l₁.length) := by
  have hp' := BWord.bandsFrom_append_right l₂ p hp
  have hr' : BWord.bandsFrom (l₁ ++ l₂) (r.shiftIdx l₁.length) = some (l₁ ++ l₂') := by
    rw [BWord.bandsFrom_shiftIdx, hr]; rfl
  rw [BWord.evalFrom_append a ν _ hp', BWord.evalFrom_append a ν _ hr', BWord.evalFrom_shiftIdx,
    BWord.evalFrom_shiftIdx, BWord.evalFrom_append_right a ν l₂ p hp,
    BWord.evalFrom_append_right a ν l₂' p hp]
  exact ((BWord.isTLWord_evalFrom a ν l₁ p hp hadm).passesAt _).symm

/-- The bands after the two orders agree. -/
theorem BWord.bandsFrom_interchange {l₁ l₁' l₂ l₂' : List L} {p r : BWord L}
    (hp : BWord.bandsFrom l₁ p = some l₁') (hr : BWord.bandsFrom l₂ r = some l₂') :
    BWord.bandsFrom (l₁ ++ l₂) (r.shiftIdx l₁'.length ++ p) =
      BWord.bandsFrom (l₁ ++ l₂) (p ++ r.shiftIdx l₁.length) := by
  have hp' := BWord.bandsFrom_append_right l₂ p hp
  have hp'' := BWord.bandsFrom_append_right l₂' p hp
  rw [BWord.bandsFrom_append, hp', Option.bind_some, BWord.bandsFrom_shiftIdx, hr, BWord.bandsFrom_append,
    BWord.bandsFrom_shiftIdx, hr]
  simp [hp'']

end Interchange

end Lightlike.TemperleyLieb
