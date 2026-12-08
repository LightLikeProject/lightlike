import Mathlib
import Lightlike.TemperleyLieb.BandWord
import Lightlike.TemperleyLieb.MirrorTree
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TuraevViro.FusionRootGlue

/-!
# A band word seen from behind

Turning the paper over about the vertical axis reflects a drawing left to right: every position is reflected within
the width of its row, the two legs of every vertex change sides, and every crossing keeps its sense (the strand that
was over is still over). For a band word (`BWord`) this is `BWord.behind`, generator by generator (`BGenB.behind`,
which needs only the number of bands below the generator).

The mirror `reflectOp k N` (`Mirror.lean`) reverses the first `N` bits of a basis sequence and flips each of them. It
fixes the matrices of the cup, the cap and `e_i` at the same `q`, so it conjugates each generator of a band word to
its view from behind, crossings with their coefficient (one lemma per generator):
* cups and caps: `reflect_nestCup` (`MirrorTree.lean`), `reflectOp_nestCap`;
* the projector: `reflect_jwAt` (`MirrorTree.lean`);
* the vertices, legs exchanged: `reflectOp_sh_Vop`, `reflectOp_sh_Wop`;
* the crossings, blocks exchanged, for any coefficient of a Temperley–Lieb family (so both senses `a`, `a⁻¹`):
  `reflectOp_cross`, `reflectOp_strandT`, `reflectOp_bundleX`.

On bands: `BGenB.reflectOp_op`, for a generator that fits its bands (`BGenB.Fits`: caps close two bands of one width,
the vertex widths satisfy the parity and triangle conditions, the projectors are defined). By induction over the
word, `reflectOp (N) * BWord.eval w = BWord.eval (BWord.behind w)` for a word ending on bands of `N` strands
(`BWord.reflectOp_eval`); a closed word ends on no band and `reflectOp 0 = 1`, so a closed word and its view from
behind are the same operator (`BWord.eval_behind`) and have the same closed value (`BWord.closedVal_behind`).

Use beyond the present networks: any two drawings of one network whose vertex rotations are mirror images (one is
the other seen from behind) have the same value, so a statement proved for one drawing transfers to the other; the
operator lemmas apply to any word in these generators, open or closed, at any `q` and for either crossing sense.

The hypothesis `BWord.Fits` is discharged by `BWord.fits_of_admissible`: every cap closes two bands with the same
label (`BWord.capsMatch`, a property of the word alone, closed by `decide`), the widths at every vertex satisfy the
parity and triangle conditions (`BWord.Admissible`), and every projector is defined. At a root of unity this is a
colouring admissible within the level (`BWord.fits_of_qAdm`, `BWord.closedVal_behind_of_qAdm`).
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-! ### The conjugation lemmas -/

/-- The mirror of no strand is the identity. -/
lemma reflectOp_zero_eq_one : reflectOp k 0 = 1 := by
  refine model_ext fun σ => ?_
  have : reflect 0 σ = σ := by funext j; simp [reflect]
  simp [this]

/-- **The mirror of a rainbow of caps**: `R_n nestCap_l^i = nestCap_{n-l}^i R_{n+2i}` for `l ≤ n`. -/
theorem reflectOp_nestCap (q : kˣ) {l n : ℕ} (hl : l ≤ n) : ∀ i,
    reflectOp k n * nestCap q l i = nestCap q (n - l) i * reflectOp k (n + 2 * i)
  | 0 => by simp [nestCap]
  | i + 1 => by
    have hc := reflect_capOp (k := k) q (l + i) (n - l + i)
    rw [show l + i + (n - l + i) = n + 2 * i by omega, show n + 2 * i + 2 = n + 2 * (i + 1) by omega] at hc
    simp only [nestCap]
    rw [← mul_assoc, reflectOp_nestCap q hl i, mul_assoc, hc, ← mul_assoc]

/-- **The mirror of a translated vertex**: the legs are exchanged. Here `m` strands enter, and the vertex at `s` opens
the band `x + y - 2f` into the legs `x, y`; the projectors on the three bands are defined. -/
theorem reflectOp_sh_Vop (q : kˣ) {m s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y - 2 * f) ≤ m)
    (hdx : ∀ j, j < x → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < y → chebD (loopVal q) j ≠ 0)
    (hdc : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0) :
    reflectOp k (m + 2 * f) * sh s (Vop q x y f) =
      sh (m - s - (x + y - 2 * f)) (Vop q y x f) * reflectOp k m := by
  set P := m - s - (x + y - 2 * f) with hP
  have r1 := reflect_jwAt (k := k) q s (P + y) x hdx
  rw [show s + (P + y) + x = m + 2 * f by omega] at r1
  have r2 := reflect_jwAt (k := k) q (x + s) P y hdy
  rw [show x + s + P + y = m + 2 * f by omega] at r2
  have r3 := reflect_nestCup (k := k) q (n := m) (l := x - f + s) (by omega) f
  rw [show m - (x - f + s) = y - f + P by omega] at r3
  have r4 := reflect_jwAt (k := k) q s P (x + y - 2 * f) hdc
  rw [show s + P + (x + y - 2 * f) = m by omega] at r4
  have hc := jwAt_comm_far (k := k) q (s := P) (n := y) (s' := y + P) (n' := x) (by omega)
  rw [sh_Vop, sh_Vop, show y + x - 2 * f = x + y - 2 * f by omega]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (jwAt q s x), r1, mul_assoc, ← mul_assoc (reflectOp k _) (jwAt q (x + s) y), r2,
    mul_assoc, ← mul_assoc (reflectOp k _) (nestCup q _ f), r3, mul_assoc, r4, ← mul_assoc (jwAt q (P + y) x),
    show P + y = y + P by ring, ← hc]
  simp only [mul_assoc]

/-- **The mirror of a translated dual vertex**: the legs are exchanged. Here `n + 2f` strands enter and the legs
`x, y` at `s` fuse into the band `x + y - 2f`; the projectors on the three bands are defined. -/
theorem reflectOp_sh_Wop (q : kˣ) {n s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y) ≤ n + 2 * f)
    (hdx : ∀ j, j < x → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < y → chebD (loopVal q) j ≠ 0)
    (hdc : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0) :
    reflectOp k n * sh s (Wop q x y f) =
      sh (n + 2 * f - s - (x + y)) (Wop q y x f) * reflectOp k (n + 2 * f) := by
  set P := n + 2 * f - s - (x + y) with hP
  have r1 := reflect_jwAt (k := k) q s P (x + y - 2 * f) hdc
  rw [show s + P + (x + y - 2 * f) = n by omega] at r1
  have r2 := reflectOp_nestCap (k := k) q (n := n) (l := x - f + s) (by omega) f
  rw [show n - (x - f + s) = y - f + P by omega] at r2
  have r3 := reflect_jwAt (k := k) q s (y + P) x hdx
  rw [show s + (y + P) + x = n + 2 * f by omega] at r3
  have r4 := reflect_jwAt (k := k) q (x + s) P y hdy
  rw [show x + s + P + y = n + 2 * f by omega] at r4
  have hc := jwAt_comm_far (k := k) q (s := P) (n := y) (s' := y + P) (n' := x) (by omega)
  rw [sh_Wop, sh_Wop, show y + x - 2 * f = x + y - 2 * f by omega]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (jwAt q s _), r1, mul_assoc, ← mul_assoc (reflectOp k _) (nestCap q _ f), r2,
    mul_assoc, ← mul_assoc (reflectOp k _) (jwAt q s x), r3, mul_assoc, r4, ← mul_assoc (jwAt q (y + P) x), ← hc]
  simp only [mul_assoc]

/-- **The mirror of a crossing**, with any coefficient: `R_{j+j'+2} (c + c⁻¹ e_j) = (c + c⁻¹ e_{j'}) R_{j+j'+2}`. -/
theorem reflectOp_cross (a : kˣ) (c : k) (j j' : ℕ) :
    reflectOp k (j + j' + 2) * cross c (eA a) j = cross c (eA a) j' * reflectOp k (j + j' + 2) := by
  simp only [cross, eA, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, modelE_reflect]

lemma strandRQ_succ_low (a : kˣ) (c : k) (u : ℕ) :
    ∀ m, (strandRQ a c u (m + 1) : Module.End k (ModelSpace k)) = strandRQ a c (u + 1) m * cross c (eA a) u
  | 0 => by simp [strandRQ]
  | m + 1 => by
    rw [strandRQ, strandRQ_succ_low a c u m, strandRQ, ← mul_assoc, show u + (m + 1) = u + 1 + m by ring]

/-- **The mirror of a strand crossing a block**, with any coefficient. -/
theorem reflectOp_strandT (a : kˣ) (c : k) {N t : ℕ} :
    ∀ m, t + m + 1 ≤ N → reflectOp k N * (strandT c (eA a) t m : Module.End k (ModelSpace k)) =
      strandRQ a c (N - 1 - t - m) m * reflectOp k N
  | 0, _ => by simp [strandT, strandRQ]
  | m + 1, h => by
    have hc := reflectOp_cross (k := k) a c (t + m) (N - 2 - t - m)
    rw [show t + m + (N - 2 - t - m) + 2 = N by omega] at hc
    rw [strandT, ← mul_assoc, reflectOp_strandT a c m (by omega), mul_assoc, hc, ← mul_assoc,
      show N - 1 - t - (m + 1) = N - 2 - t - m by omega, strandRQ_succ_low,
      show N - 2 - t - m + 1 = N - 1 - t - m by omega]

/-- **The mirror of a bundle crossing**, crossings kept in sense: the blocks are exchanged. For any coefficient `c` of
a Temperley–Lieb family, in particular `c = a` (`isTL_eA`) and `c = a⁻¹` (`isTL_eA_inv`). -/
theorem reflectOp_bundleX (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) {N s m : ℕ} :
    ∀ n, s + m + n ≤ N → reflectOp k N * (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) =
      bundleX c (eA a) (N - s - m - n) n m * reflectOp k N
  | 0, _ => by simp [bundleX, bundleX_zero_block_gen]
  | n + 1, h => by
    rw [bundleX, ← mul_assoc, reflectOp_strandT a c m (by omega), mul_assoc, reflectOp_bundleX a hTL n (by omega),
      ← mul_assoc, ← bundleX_one_left_coef, show N - 1 - (s + n) - m = N - s - m - (n + 1) by omega,
      show N - s - m - n = N - s - m - (n + 1) + 1 by omega, ← bundleX_split_at_coef a hTL, add_comm 1 n]

/-! ### Band words -/

variable {L : Type*}

/-- The generator `g` on `n` bands, seen from behind: positions reflected within the `n` bands, the legs of a vertex
exchanged, the sense of a crossing kept. -/
def BGenB.behind (n : ℕ) : BGenB L → BGenB L
  | .cup i ℓ => .cup (n - i) ℓ
  | .cap i => .cap (n - 2 - i)
  | .jw i => .jw (n - 1 - i)
  | .V i x y => .V (n - 1 - i) y x
  | .W i e => .W (n - 2 - i) e
  | .X i d => .X (n - 2 - i) d

/-- The band word seen from behind: positions reflected left to right within its width, the two legs of every
vertex exchanged, every crossing kept in sense (a rotation of the picture about the vertical axis). -/
def BWord.behind [Inhabited L] : BWord L → BWord L
  | [] => []
  | g :: w => g.behind ((BWord.bands w).getD []).length :: BWord.behind w

/-- The projector on `n` strands is the Jones–Wenzl projector: no quantum dimension below `n` vanishes. -/
def JWOk (q : kˣ) (n : ℕ) : Prop := ∀ j, j < n → chebD (loopVal q) j ≠ 0

/-- The widths `x`, `y`, `c` of the three bands at a vertex satisfy the parity and triangle conditions. -/
def BandTriangle (x y c : ℕ) : Prop := Even (x + y + c) ∧ c ≤ x + y ∧ x ≤ y + c ∧ y ≤ x + c

/-- The generator `g` fits the bands `bs` for the widths `ν` at `q = a²`: a cap closes two bands of one width, the
widths at a vertex satisfy the triangle conditions, and every projector the generator uses is defined. -/
def BGenB.Fits [Inhabited L] (a : kˣ) (ν : L → ℕ) (bs : List L) : BGenB L → Prop
  | .cup _ _ => True
  | .cap i => ν (bs.getD i default) = ν (bs.getD (i + 1) default)
  | .jw i => JWOk (a ^ 2) (ν (bs.getD i default))
  | .V i x y => BandTriangle (ν x) (ν y) (ν (bs.getD i default)) ∧ JWOk (a ^ 2) (ν x) ∧ JWOk (a ^ 2) (ν y) ∧
      JWOk (a ^ 2) (ν (bs.getD i default))
  | .W i e => BandTriangle (ν (bs.getD i default)) (ν (bs.getD (i + 1) default)) (ν e) ∧
      JWOk (a ^ 2) (ν (bs.getD i default)) ∧ JWOk (a ^ 2) (ν (bs.getD (i + 1) default)) ∧ JWOk (a ^ 2) (ν e)
  | .X _ _ => True

/-- Every generator of the word fits the bands below it. -/
def BWord.Fits [Inhabited L] (a : kˣ) (ν : L → ℕ) : BWord L → Prop
  | [] => True
  | g :: w => BWord.Fits a ν w ∧ ∀ bs, BWord.bands w = some bs → g.Fits a ν bs

lemma BandTriangle.facts {x y c : ℕ} (h : BandTriangle x y c) :
    (x + y - c) / 2 ≤ x ∧ (x + y - c) / 2 ≤ y ∧ x + y - 2 * ((x + y - c) / 2) = c := by
  obtain ⟨⟨t, ht⟩, h1, h2, h3⟩ := h
  omega

private lemma split_one {bs : List L} {i : ℕ} (h : i < bs.length) : ∃ A b B, bs = A ++ b :: B ∧ A.length = i :=
  ⟨bs.take i, bs[i], bs.drop (i + 1), by rw [← List.drop_eq_getElem_cons h, List.take_append_drop],
    by simp; omega⟩

private lemma split_two {bs : List L} {i : ℕ} (h : i + 1 < bs.length) :
    ∃ A b b' B, bs = A ++ b :: b' :: B ∧ A.length = i := by
  obtain ⟨A, b, C, rfl, rfl⟩ := split_one (bs := bs) (i := i) (by omega)
  rcases C with _ | ⟨b', B⟩
  · simp at h
  · exact ⟨A, b, b', B, rfl, rfl⟩

private lemma strandsBelow_mid (ν : L → ℕ) (A B : List L) : strandsBelow ν (A ++ B) A.length = (A.map ν).sum := by
  simp [strandsBelow]

private lemma strandsBelow_rev_mid (ν : L → ℕ) (A B : List L) :
    strandsBelow ν (B.reverse ++ A) B.length = (B.map ν).sum := by
  simp [strandsBelow]

private lemma getD_mid (A B : List L) (b d : L) : (A ++ b :: B).getD A.length d = b := by simp

private lemma getD_mid_succ (A B : List L) (b b' d : L) : (A ++ b :: b' :: B).getD (A.length + 1) d = b' := by simp

private lemma getD_rev_mid (A B : List L) (b d : L) : (B.reverse ++ b :: A).getD B.length d = b := by
  simp

private lemma getD_rev_mid_succ (A B : List L) (b b' d : L) : (B.reverse ++ b :: b' :: A).getD (B.length + 1) d = b' := by
  simp

private lemma take_rev_mid (A B : List L) : (B.reverse ++ A).take B.length = B.reverse := by
  simp

private lemma drop_rev_mid (A B : List L) : (B.reverse ++ A).drop B.length = A := by
  simp

private lemma drop_rev_mid_one (A B : List L) (b : L) : (B.reverse ++ b :: A).drop (B.length + 1) = A := by
  simpa using List.drop_left (l₁ := B.reverse ++ [b]) (l₂ := A)

private lemma drop_rev_mid_two (A B : List L) (b b' : L) : (B.reverse ++ b :: b' :: A).drop (B.length + 2) = A := by
  simpa using List.drop_left (l₁ := B.reverse ++ [b, b']) (l₂ := A)

private lemma rev_mid (A B : List L) (b : L) : (A ++ b :: B).reverse = B.reverse ++ b :: A.reverse := by simp

private lemma rev_mid_two (A B : List L) (b b' : L) : (A ++ b :: b' :: B).reverse = B.reverse ++ b' :: b :: A.reverse := by
  simp

/-- **The view from behind of a generator, on bands**: for a generator that fits the bands `bs`, the mirror of the
strands intertwines its operator with the operator of its view from behind on the reversed bands, and the bands after
the reflected generator are the reversed bands after the generator. -/
theorem BGenB.reflectOp_op [Inhabited L] (a : kˣ) (ν : L → ℕ) {g : BGenB L} {bs bs' : List L}
    (hg : g.bands bs = some bs') (hfit : g.Fits a ν bs) :
    (g.behind bs.length).bands bs.reverse = some bs'.reverse ∧
      reflectOp k (bs'.map ν).sum * g.op a ν bs =
        (g.behind bs.length).op a ν bs.reverse * reflectOp k (bs.map ν).sum := by
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, B, rfl, rfl⟩ : ∃ A B, bs = A ++ B ∧ A.length = i :=
      ⟨bs.take i, bs.drop i, (List.take_append_drop i bs).symm, by simp; omega⟩
    have hl : (A ++ B).length - A.length = B.length := by simp
    have e0 : List.take A.length (A ++ B) ++ [ℓ, ℓ] ++ List.drop A.length (A ++ B) = A ++ ℓ :: ℓ :: B := by simp
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, e0, List.reverse_append, take_rev_mid, drop_rev_mid,
      strandsBelow_mid, strandsBelow_rev_mid]
    refine ⟨by simp, ?_⟩
    have := reflect_nestCup (k := k) (a ^ 2) (l := (A.map ν).sum) (n := (A.map ν).sum + (B.map ν).sum)
      (by omega) (ν ℓ)
    rw [Nat.add_sub_cancel_left] at this
    convert this using 3
    · simp; ring
    · simp
  | cap i =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, b, b', B, rfl, rfl⟩ := split_two hi
    simp only [BGenB.Fits, getD_mid, getD_mid_succ] at hfit
    have hl : (A ++ b :: b' :: B).length - 2 - A.length = B.length := by simp; omega
    have e0 : List.take A.length (A ++ b :: b' :: B) ++ List.drop (A.length + 2) (A ++ b :: b' :: B) = A ++ B := by
      simp
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, e0, rev_mid_two, getD_mid, getD_rev_mid, strandsBelow_mid,
      strandsBelow_rev_mid, take_rev_mid, drop_rev_mid_two]
    refine ⟨by simp, ?_⟩
    have := reflectOp_nestCap (k := k) (a ^ 2) (l := (A.map ν).sum) (n := (A.map ν).sum + (B.map ν).sum)
      (by omega) (ν b)
    rw [Nat.add_sub_cancel_left] at this
    convert this using 3
    · simp
    · omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  | jw i =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, b, B, rfl, rfl⟩ := split_one hi
    simp only [BGenB.Fits, getD_mid] at hfit
    have hl : (A ++ b :: B).length - 1 - A.length = B.length := by simp
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, rev_mid, getD_mid, getD_rev_mid, strandsBelow_mid,
      strandsBelow_rev_mid]
    refine ⟨by simp, ?_⟩
    have := reflect_jwAt (k := k) (a ^ 2) (A.map ν).sum (B.map ν).sum (ν b) hfit
    convert this using 3
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  | V i x y =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, b, B, rfl, rfl⟩ := split_one hi
    simp only [BGenB.Fits, getD_mid] at hfit
    obtain ⟨htri, hdx, hdy, hdc⟩ := hfit
    obtain ⟨hfx, hfy, hc⟩ := htri.facts
    have hl : (A ++ b :: B).length - 1 - A.length = B.length := by simp
    have e0 : List.take A.length (A ++ b :: B) ++ [x, y] ++ List.drop (A.length + 1) (A ++ b :: B) =
        A ++ x :: y :: B := by simp
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, e0, rev_mid, getD_mid, getD_rev_mid,
      strandsBelow_mid, strandsBelow_rev_mid, take_rev_mid, drop_rev_mid_one]
    refine ⟨by simp, ?_⟩
    rw [show ν y + ν x - ν b = ν x + ν y - ν b by omega]
    set f := (ν x + ν y - ν b) / 2 with hf
    have hdc' : ∀ j, j < ν x + ν y - 2 * f → chebD (loopVal (a ^ 2)) j ≠ 0 := by rw [hc]; exact hdc
    have := reflectOp_sh_Vop (k := k) (a ^ 2) (m := (A.map ν).sum + ν b + (B.map ν).sum) (s := (A.map ν).sum)
      hfx hfy (by omega) hdx hdy hdc'
    rw [show (A.map ν).sum + ν b + (B.map ν).sum - (A.map ν).sum - (ν x + ν y - 2 * f) = (B.map ν).sum by
      omega] at this
    convert this using 3
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  | W i e =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, b, b', B, rfl, rfl⟩ := split_two hi
    simp only [BGenB.Fits, getD_mid, getD_mid_succ] at hfit
    obtain ⟨htri, hdx, hdy, hdc⟩ := hfit
    obtain ⟨hfx, hfy, hc⟩ := htri.facts
    have hl : (A ++ b :: b' :: B).length - 2 - A.length = B.length := by simp; omega
    have e0 : List.take A.length (A ++ b :: b' :: B) ++ [e] ++ List.drop (A.length + 2) (A ++ b :: b' :: B) =
        A ++ e :: B := by simp
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, e0, rev_mid_two, getD_mid, getD_mid_succ,
      getD_rev_mid, getD_rev_mid_succ, strandsBelow_mid, strandsBelow_rev_mid, take_rev_mid, drop_rev_mid_two]
    refine ⟨by simp, ?_⟩
    rw [show ν b' + ν b - ν e = ν b + ν b' - ν e by omega]
    set f := (ν b + ν b' - ν e) / 2 with hf
    have hdc' : ∀ j, j < ν b + ν b' - 2 * f → chebD (loopVal (a ^ 2)) j ≠ 0 := by rw [hc]; exact hdc
    have := reflectOp_sh_Wop (k := k) (a ^ 2) (n := (A.map ν).sum + ν e + (B.map ν).sum) (s := (A.map ν).sum)
      hfx hfy (by omega) hdx hdy hdc'
    rw [show (A.map ν).sum + ν e + (B.map ν).sum + 2 * f - (A.map ν).sum - (ν b + ν b') = (B.map ν).sum by
      omega] at this
    convert this using 3
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  | X i d =>
    simp only [BGenB.bands] at hg
    split_ifs at hg with hi
    obtain rfl := (Option.some.inj hg).symm
    obtain ⟨A, b, b', B, rfl, rfl⟩ := split_two hi
    have hl : (A ++ b :: b' :: B).length - 2 - A.length = B.length := by simp; omega
    simp only [BGenB.behind, BGenB.op, BGenB.bands, hl, rev_mid_two, getD_mid, getD_mid_succ,
      getD_rev_mid, getD_rev_mid_succ, strandsBelow_mid, strandsBelow_rev_mid, take_rev_mid, drop_rev_mid_two]
    refine ⟨by simp, ?_⟩
    have hTL : IsTL (-((if d then (a : k) else (a : k)⁻¹) ^ 2 + (if d then (a : k) else (a : k)⁻¹)⁻¹ ^ 2))
        (eA (k := k) a) := by
      cases d
      · simpa using isTL_eA_inv (k := k) a
      · simpa using isTL_eA (k := k) a
    have := reflectOp_bundleX (k := k) a hTL (N := (A.map ν).sum + ν b + ν b' + (B.map ν).sum)
      (s := (A.map ν).sum) (m := ν b) (ν b') (by omega)
    rw [show (A.map ν).sum + ν b + ν b' + (B.map ν).sum - (A.map ν).sum - ν b - ν b' = (B.map ν).sum by
      omega] at this
    have e0 : List.take A.length (A ++ b :: b' :: B) ++ [b', b] ++ List.drop (A.length + 2) (A ++ b :: b' :: B) =
        A ++ b' :: b :: B := by simp
    convert this using 3
    · rw [e0]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

/-- **The mirror intertwines a band word with its view from behind**: for a fitting word ending on the bands `bs`,
`R_N * eval w = eval (behind w)` with `N` the strands of `bs`, and the view from behind ends on the reversed bands. -/
theorem BWord.reflectOp_eval [Inhabited L] (a : kˣ) (ν : L → ℕ) :
    ∀ (w : BWord L) (bs : List L), BWord.bands w = some bs → BWord.Fits a ν w →
      BWord.bands (BWord.behind w) = some bs.reverse ∧
        reflectOp k (bs.map ν).sum * BWord.eval a ν w = BWord.eval a ν (BWord.behind w)
  | [], bs, h, _ => by
    simp only [BWord.bands, Option.some.injEq] at h
    subst h
    simp [BWord.behind, BWord.bands, BWord.eval, reflectOp_zero_eq_one]
  | g :: w, bs', h, hfit => by
    obtain ⟨hw, hg⟩ := hfit
    rcases hbs : BWord.bands w with _ | bs
    · simp [BWord.bands, hbs] at h
    simp only [BWord.bands, hbs, Option.bind_some] at h
    obtain ⟨ih1, ih2⟩ := BWord.reflectOp_eval a ν w bs hbs hw
    obtain ⟨h1, h2⟩ := BGenB.reflectOp_op (k := k) a ν h (hg bs hbs)
    have hb : BWord.behind (g :: w) = g.behind bs.length :: BWord.behind w := by simp [BWord.behind, hbs]
    rw [hb]
    refine ⟨?_, ?_⟩
    · simp only [BWord.bands, ih1, Option.bind_some, h1]
    · simp only [BWord.eval, hbs, ih1, Option.map_some, Option.getD_some]
      rw [← ih2, ← mul_assoc, h2, mul_assoc]

/-- **A closed band word and its view from behind are the same operator.** -/
theorem BWord.eval_behind [Inhabited L] (a : kˣ) (ν : L → ℕ) (w : BWord L) (hw : BWord.bands w = some [])
    (hfit : BWord.Fits a ν w) : BWord.eval a ν (BWord.behind w) = BWord.eval (k := k) a ν w := by
  have := (BWord.reflectOp_eval (k := k) a ν w [] hw hfit).2
  simpa [reflectOp_zero_eq_one] using this.symm

/-- **A closed band word and its view from behind have the same closed value.** For: comparing two drawings of a
network whose vertex rotations are mirror images; any statement made for one drawing transfers to the other. -/
theorem BWord.closedVal_behind [Inhabited L] (a : kˣ) (ν : L → ℕ) (w : BWord L) (hw : BWord.bands w = some [])
    (hfit : BWord.Fits a ν w) :
    closedVal (BWord.eval a ν (BWord.behind w)) = closedVal (BWord.eval (k := k) a ν w) := by
  rw [BWord.eval_behind a ν w hw hfit]

/-! ## Discharging `BWord.Fits`

`BWord.Fits a ν w` splits into two conditions on the widths, separate from the level, and the level bound:
* `BWord.Admissible ν w`: equal widths at every cap, and the parity and triangle conditions at every vertex, written
  as a vertex argument `f` with `c + 2f = x + y`, `f ≤ x`, `f ≤ y` (`BGenB.Admissible`);
* every projector defined: `JWOk (a ^ 2) (ν ℓ)` for every label, true within the level at a root of unity
  (`jwOk_root`).
`BWord.admissible_of_triads` gives the first from a property of the word alone (`BWord.capsMatch`: every cap closes two
bands with the same label, closed by `decide`) and the triangle conditions on its label triples (`BWord.triads`).
-/

section Fits

variable [Inhabited L]

/-- The widths at the generator `g` on the bands `bs`: equal widths at a cap; at a vertex `V` (band `i` opens into
`x`, `y`) and a dual vertex `W` (bands `i`, `i + 1` fuse into `e`) a vertex argument `f` with the triangle and parity
conditions `c + 2f = x + y`, `f ≤ x`, `f ≤ y`. -/
def BGenB.Admissible (ν : L → ℕ) (bs : List L) : BGenB L → Prop
  | .cap i => ν (bs.getD i default) = ν (bs.getD (i + 1) default)
  | .V i x y => ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν (bs.getD i default) + 2 * f = ν x + ν y
  | .W i e => ∃ f, f ≤ ν (bs.getD i default) ∧ f ≤ ν (bs.getD (i + 1) default) ∧
      ν e + 2 * f = ν (bs.getD i default) + ν (bs.getD (i + 1) default)
  | _ => True

/-- Every generator of the word has admissible widths on the bands below it (`BGenB.Admissible`). -/
def BWord.Admissible (ν : L → ℕ) : BWord L → Prop
  | [] => True
  | g :: w => BWord.Admissible ν w ∧ ∀ bs, BWord.bands w = some bs → g.Admissible ν bs

/-- The vertex argument form of the triangle and parity conditions. -/
lemma bandTriangle_iff_exists {x y c : ℕ} : BandTriangle x y c ↔ ∃ f, f ≤ x ∧ f ≤ y ∧ c + 2 * f = x + y := by
  constructor
  · rintro ⟨⟨t, ht⟩, h1, h2, h3⟩
    exact ⟨(x + y - c) / 2, by omega, by omega, by omega⟩
  · rintro ⟨f, hx, hy, h⟩
    exact ⟨⟨x + y - f, by omega⟩, by omega, by omega, by omega⟩

lemma BGenB.fits_of_admissible (a : kˣ) (ν : L → ℕ) {bs : List L} {g : BGenB L} (hadm : g.Admissible ν bs)
    (hjw : ∀ ℓ, JWOk (a ^ 2) (ν ℓ)) : g.Fits a ν bs := by
  cases g with
  | cap i => exact hadm
  | V i x y => exact ⟨bandTriangle_iff_exists.mpr hadm, hjw _, hjw _, hjw _⟩
  | W i e => exact ⟨bandTriangle_iff_exists.mpr hadm, hjw _, hjw _, hjw _⟩
  | jw i => exact hjw _
  | cup _ _ => trivial
  | X _ _ => trivial

/-- **`BWord.Fits` from admissible widths and defined projectors.** A word with equal widths at every cap and the
parity and triangle conditions at every vertex (`BWord.Admissible`, no condition on `q`), whose projectors are all
defined (the level bound, the only condition on `q`), fits.

For: discharging the hypothesis of `BWord.eval_behind`, `BWord.closedVal_behind` and of any other statement over
fitting band words, at any `q`; at a root of unity `BWord.fits_of_qAdm`. -/
theorem BWord.fits_of_admissible (a : kˣ) (ν : L → ℕ) : ∀ w : BWord L,
    BWord.Admissible ν w → (∀ ℓ, JWOk (a ^ 2) (ν ℓ)) → BWord.Fits a ν w
  | [], _, _ => trivial
  | _ :: w, hadm, hjw =>
    ⟨BWord.fits_of_admissible a ν w hadm.1 hjw, fun bs hbs => BGenB.fits_of_admissible a ν (hadm.2 bs hbs) hjw⟩

/-- The generator `g` on the bands `bs` does not cap two bands of different labels. -/
def BGenB.capsMatch [DecidableEq L] (bs : List L) : BGenB L → Bool
  | .cap i => decide (bs.getD i default = bs.getD (i + 1) default)
  | _ => true

/-- Every cap of the word closes two bands with the same label: a property of the word alone. -/
def BWord.capsMatch [DecidableEq L] : BWord L → Bool
  | [] => true
  | g :: w => BWord.capsMatch w && (BWord.bands w).all fun bs => g.capsMatch bs

/-- The labels at the vertex `g` on the bands `bs`: the two legs and the band they meet in. -/
def BGenB.triads (bs : List L) : BGenB L → List (L × L × L)
  | .V i x y => [(x, y, bs.getD i default)]
  | .W i e => [(bs.getD i default, bs.getD (i + 1) default, e)]
  | _ => []

/-- The label triples at the vertices of the word: the two legs and the band they meet in. -/
def BWord.triads : BWord L → List (L × L × L)
  | [] => []
  | g :: w => ((BWord.bands w).map g.triads).getD [] ++ BWord.triads w

/-- **Admissible widths from the word and its label triples**: caps closing equal labels (`BWord.capsMatch`, decided
on the word, for every colouring at once) and the triangle and parity conditions on the label triples. -/
theorem BWord.admissible_of_triads [DecidableEq L] (ν : L → ℕ) : ∀ w : BWord L, BWord.capsMatch w = true →
    (∀ t ∈ BWord.triads w, BandTriangle (ν t.1) (ν t.2.1) (ν t.2.2)) → BWord.Admissible ν w
  | [], _, _ => trivial
  | g :: w, hc, h => by
    simp only [BWord.capsMatch, Bool.and_eq_true] at hc
    refine ⟨BWord.admissible_of_triads ν w hc.1 fun t ht => h t ?_, fun bs hbs => ?_⟩
    · simp [BWord.triads, ht]
    · have h' : ∀ t ∈ g.triads bs, BandTriangle (ν t.1) (ν t.2.1) (ν t.2.2) := fun t ht =>
        h t (by simp [BWord.triads, hbs, ht])
      have hg := hc.2
      rw [hbs] at hg
      cases g with
      | V i x y => exact bandTriangle_iff_exists.mp (h' _ (List.mem_singleton_self _))
      | W i e => exact bandTriangle_iff_exists.mp (h' _ (List.mem_singleton_self _))
      | cap i =>
        simp only [Option.all_some, BGenB.capsMatch, decide_eq_true_eq] at hg
        simp only [BGenB.Admissible, hg]
      | cup _ _ => trivial
      | jw _ => trivial
      | X _ _ => trivial

/-- At a root of unity `q = e^{± iπ/r}` the projectors on at most `r - 1` strands are defined. -/
lemma jwOk_root {r : ℕ} {θ₀ : ℝ} (hθ : TV.IsRootAngle r θ₀) (hr : 2 ≤ r) {n : ℕ} (hn : n ≤ r - 1) :
    JWOk (TV.qE θ₀) n :=
  fun _ hj => hθ.chebD_ne hr (by omega)

/-- A triple admissible within the level satisfies the parity and triangle conditions, each width `≤ r - 2`. -/
lemma BandTriangle.of_qAdm {r x y c : ℕ} (h : TV.qAdm r x y c) :
    BandTriangle x y c ∧ x ≤ r - 2 ∧ y ≤ r - 2 ∧ c ≤ r - 2 := by
  obtain ⟨⟨hp, h1, h2, h3⟩, hs⟩ := h
  exact ⟨⟨Nat.even_iff.mpr hp, h1, h2, h3⟩, by omega, by omega, by omega⟩

/-- **`BWord.Fits` at a root of unity from a colouring within the level.** At `a ^ 2 = e^{± iπ/r}`, a word whose caps
close equal labels fits every colouring `ν` with colours `≤ r - 2` that is admissible within the level
(`TV.qAdm r`) at the label triple of every vertex.

For: networks of the Turaev–Viro and Crane–Yetter state sums drawn as band words, where the labels are the simplices
carrying colours and the vertex triples are triangles of the colouring. -/
theorem BWord.fits_of_qAdm [DecidableEq L] {r : ℕ} {θ₀ : ℝ} (hθ : TV.IsRootAngle r θ₀) (hr : 2 ≤ r) (a : ℂˣ)
    (ha : a ^ 2 = TV.qE θ₀) (ν : L → ℕ) (w : BWord L) (hc : BWord.capsMatch w = true)
    (hq : ∀ t ∈ BWord.triads w, TV.qAdm r (ν t.1) (ν t.2.1) (ν t.2.2)) (hν : ∀ ℓ, ν ℓ ≤ r - 2) :
    BWord.Fits a ν w :=
  BWord.fits_of_admissible a ν w
    (BWord.admissible_of_triads ν w hc fun t ht => (BandTriangle.of_qAdm (hq t ht)).1)
    fun ℓ => ha ▸ jwOk_root hθ hr (by have := hν ℓ; omega)

/-- **A closed band word and its view from behind have the same closed value at a root of unity**, for a colouring
within the level admissible at every vertex and a word whose caps close equal labels. -/
theorem BWord.closedVal_behind_of_qAdm [DecidableEq L] {r : ℕ} {θ₀ : ℝ} (hθ : TV.IsRootAngle r θ₀) (hr : 2 ≤ r)
    (a : ℂˣ) (ha : a ^ 2 = TV.qE θ₀) (ν : L → ℕ) (w : BWord L) (hw : BWord.bands w = some [])
    (hc : BWord.capsMatch w = true) (hq : ∀ t ∈ BWord.triads w, TV.qAdm r (ν t.1) (ν t.2.1) (ν t.2.2))
    (hν : ∀ ℓ, ν ℓ ≤ r - 2) :
    closedVal (BWord.eval a ν (BWord.behind w)) = closedVal (BWord.eval a ν w) :=
  BWord.closedVal_behind a ν w hw (BWord.fits_of_qAdm hθ hr a ha ν w hc hq hν)

end Fits

/-- Non-vacuity: a cap of two bands of one label passes the cap check; a cap of a band `1` with a band `0` fails it. -/
example : BWord.capsMatch ([.cap 0, .cup 0 (0 : ℕ)] : BWord ℕ) = true ∧
    BWord.capsMatch ([.cap 0, .cap 1, .cup 0 1, .cup 0 (0 : ℕ)] : BWord ℕ) = false := by decide

/-- Non-vacuity: seen from behind, a vertex on the right band of a cup moves to the left band, its legs exchanged. -/
example : BWord.behind ([.V 1 (1 : ℕ) 2, .cup 0 3] : BWord ℕ) = [.V 0 2 1, .cup 0 3] := rfl

end Lightlike.TemperleyLieb
