import Mathlib
import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TemperleyLieb.Reflection

/-!
# Left-right reflection of closed words, crossings kept

The mirror `reflectOp N` reverses the first `N` strands and flips their bits. It intertwines every generator with
its left-right mirror image, crossings kept:
* the crossings (`reflect_crossA`, `reflect_strandT`, `reflect_bundleX`): the blocks of a bundle crossing are
  exchanged; the splitting of a block (`bundleX_split_at`) replaces the braid relations;
* the vertices and dual vertices, legs exchanged (`reflect_sh_Vop`, `reflect_sh_Wop`);
* the rainbows (`reflect_nestCup`, `reflect_nestCap`).

On a word of generators (`List Gen`, with the number of strands tracked by `Gen.out` and `wordOut`), the mirror
image `wordMir` satisfies `reflectOp (out) * W = mirror(W) * reflectOp (in)` (`reflect_evalWord`). A closed word is
therefore equal to its mirror image, `reflectOp 0 = 1` (`evalWord_wordMir_closed`).

For a word `L` on the leftmost `e` strands of a rainbow closure, mirrored inside its own block, the mirror of the whole
closed word puts `L` on the right legs of the rainbow (`wordMir_mir`: the mirror of the mirror is a translate). The
left and right closures agree for an operator that the projector `p_e` absorbs (`closedVal_left_eq_mtr`). Hence
`closedVal_rainbow_hmirror`: the block-mirrored word has the closed value of the word.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The mirror of a crossing**, crossings kept: `R_{j+j'+2} σ_j = σ_{j'} R_{j+j'+2}`. -/
theorem reflect_crossA (a : kˣ) (j j' : ℕ) :
    reflectOp k (j + j' + 2) * crossA a j = crossA a j' * reflectOp k (j + j' + 2) := by
  simp only [crossA, cross, eA, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    modelE_reflect]

lemma strandR_succ_low (a : kˣ) (u : ℕ) :
    ∀ m, (strandR a u (m + 1) : Module.End k (ModelSpace k)) = strandR a (u + 1) m * crossA a u
  | 0 => by simp [strandR]
  | m + 1 => by
    rw [strandR, strandR_succ_low a u m, strandR, ← mul_assoc, show u + (m + 1) = u + 1 + m by ring]

/-- The mirror of a strand crossing a block. -/
theorem reflect_strandT (a : kˣ) {N t : ℕ} :
    ∀ m, t + m + 1 ≤ N → reflectOp k N * (strandT (a : k) (eA a) t m : Module.End k (ModelSpace k)) =
      strandR a (N - 1 - t - m) m * reflectOp k N
  | 0, _ => by simp [strandT, strandR]
  | m + 1, h => by
    have hc := reflect_crossA (k := k) a (t + m) (N - 2 - t - m)
    rw [show t + m + (N - 2 - t - m) + 2 = N by omega] at hc
    rw [strandT, ← mul_assoc, reflect_strandT a m (by omega), mul_assoc, hc, ← mul_assoc,
      show N - 1 - t - (m + 1) = N - 2 - t - m by omega, strandR_succ_low,
      show N - 2 - t - m + 1 = N - 1 - t - m by omega]

/-- **The mirror of a bundle crossing**, crossings kept: the blocks are exchanged. -/
theorem reflect_bundleX (a : kˣ) {N s m : ℕ} :
    ∀ n, s + m + n ≤ N → reflectOp k N * (bundleX (a : k) (eA a) s m n : Module.End k (ModelSpace k)) =
      bundleX (a : k) (eA a) (N - s - m - n) n m * reflectOp k N
  | 0, _ => by simp [bundleX, bundleX_zero_left]
  | n + 1, h => by
    rw [bundleX, ← mul_assoc, reflect_strandT a m (by omega), mul_assoc, reflect_bundleX a n (by omega),
      ← mul_assoc, ← bundleX_one_left, show N - 1 - (s + n) - m = N - s - m - (n + 1) by omega,
      show N - s - m - n = N - s - m - (n + 1) + 1 by omega, ← bundleX_split_at, add_comm 1 n]

/-- **The mirror of a translated vertex**: the legs are exchanged. Here `m` strands enter, the vertex at `s` fuses
nothing and opens the band `c = x + y - 2f` into the legs `x, y`. -/
theorem reflect_sh_Vop (q : kˣ) {m s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y - 2 * f) ≤ m)
    (hd : ∀ j, j < x + y → chebD (loopVal q) j ≠ 0) :
    reflectOp k (m + 2 * f) * sh s (Vop q x y f) =
      sh (m - s - (x + y - 2 * f)) (Vop q y x f) * reflectOp k m := by
  have hdx : ∀ j, j < x → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hdy : ∀ j, j < y → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hdc : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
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
  rw [sh_Vop, sh_Vop, show y + x - 2 * f = x + y - 2 * f by ring]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (jwAt q s x), r1, mul_assoc, ← mul_assoc (reflectOp k _) (jwAt q (x + s) y), r2,
    mul_assoc, ← mul_assoc (reflectOp k _) (nestCup q _ f), r3, mul_assoc, r4, ← mul_assoc (jwAt q (P + y) x),
    show P + y = y + P by ring, ← hc]
  simp only [mul_assoc]

/-- **The mirror of a translated dual vertex**: the legs are exchanged. Here `n + 2f` strands enter and the legs
`x, y` at `s` fuse into the band `x + y - 2f`. -/
theorem reflect_sh_Wop (q : kˣ) {n s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y) ≤ n + 2 * f)
    (hd : ∀ j, j < x + y → chebD (loopVal q) j ≠ 0) :
    reflectOp k n * sh s (Wop q x y f) =
      sh (n + 2 * f - s - (x + y)) (Wop q y x f) * reflectOp k (n + 2 * f) := by
  have hdx : ∀ j, j < x → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hdy : ∀ j, j < y → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hdc : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  set P := n + 2 * f - s - (x + y) with hP
  have r1 := reflect_jwAt (k := k) q s P (x + y - 2 * f) hdc
  rw [show s + P + (x + y - 2 * f) = n by omega] at r1
  have r2 := Lightlike.TV.reflect_nestCap (k := k) q (n := n) (l := x - f + s) (by omega) f
  rw [show n - (x - f + s) = y - f + P by omega] at r2
  have r3 := reflect_jwAt (k := k) q s (y + P) x hdx
  rw [show s + (y + P) + x = n + 2 * f by omega] at r3
  have r4 := reflect_jwAt (k := k) q (x + s) P y hdy
  rw [show x + s + P + y = n + 2 * f by omega] at r4
  have hc := jwAt_comm_far (k := k) q (s := P) (n := y) (s' := y + P) (n' := x) (by omega)
  rw [sh_Wop, sh_Wop, show y + x - 2 * f = x + y - 2 * f by ring]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (jwAt q s _), r1, mul_assoc, ← mul_assoc (reflectOp k _) (nestCap q _ f), r2,
    mul_assoc, ← mul_assoc (reflectOp k _) (jwAt q s x), r3, mul_assoc, r4, ← mul_assoc (jwAt q (y + P) x), ← hc]
  simp only [mul_assoc]

/-! ### Words -/

end Lightlike.TV

namespace Lightlike.TemperleyLieb.Gen

open Lightlike.TV

variable {k : Type*} [Field k]

/-- The number of strands after a generator, from `m` before it. -/
def out (m : ℕ) : Gen → ℕ
  | cup _ i => m + 2 * i
  | cap _ i => m - 2 * i
  | V _ _ _ f => m + 2 * f
  | W _ _ _ f => m - 2 * f
  | X _ _ _ => m

/-- **The left-right mirror of a generator** acting on `m` strands, crossings kept. -/
def mir (m : ℕ) : Gen → Gen
  | cup l i => cup (m - l) i
  | cap l i => cap (m - l - 2 * i) i
  | V s x y f => V (m - s - (x + y - 2 * f)) y x f
  | W s x y f => W (m - s - (x + y)) y x f
  | X s m₁ n₁ => X (m - s - m₁ - n₁) n₁ m₁

/-- The translation of a generator by `t` strands. -/
def shift (t : ℕ) : Gen → Gen
  | cup l i => cup (l + t) i
  | cap l i => cap (l + t) i
  | V s x y f => V (s + t) x y f
  | W s x y f => W (s + t) x y f
  | X s m₁ n₁ => X (s + t) m₁ n₁

/-- A generator fits on `m` strands (and its vertices have nonvanishing quantum integers). -/
def Valid (a : kˣ) (m : ℕ) : Gen → Prop
  | cup l _ => l ≤ m
  | cap l i => l + 2 * i ≤ m
  | V s x y f => f ≤ x ∧ f ≤ y ∧ s + (x + y - 2 * f) ≤ m ∧ ∀ j, j < x + y → chebD (loopVal (a ^ 2)) j ≠ 0
  | W s x y f => f ≤ x ∧ f ≤ y ∧ s + (x + y) ≤ m ∧ ∀ j, j < x + y → chebD (loopVal (a ^ 2)) j ≠ 0
  | X s m₁ n₁ => s + m₁ + n₁ ≤ m

theorem reflect (a : kˣ) {m : ℕ} {g : Gen} (hg : g.Valid (k := k) a m) :
    reflectOp k (g.out m) * g.eval (k := k) a = (g.mir m).eval a * reflectOp k m := by
  cases g with
  | cup l i => exact reflect_nestCup (k := k) (a ^ 2) hg i
  | cap l i =>
    have := Lightlike.TV.reflect_nestCap (k := k) (a ^ 2) (n := m - 2 * i) (l := l) (by simp only [Valid] at hg; omega) i
    simp only [Valid] at hg
    simpa [out, mir, eval, show m - 2 * i + 2 * i = m by omega, show m - 2 * i - l = m - l - 2 * i by omega] using this
  | V s x y f =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    exact reflect_sh_Vop (k := k) (a ^ 2) h1 h2 h3 h4
  | W s x y f =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    have := reflect_sh_Wop (k := k) (a ^ 2) (n := m - 2 * f) (s := s) h1 h2 (by omega) h4
    simpa [out, mir, eval, show m - 2 * f + 2 * f = m by omega] using this
  | X s m₁ n₁ => exact reflect_bundleX (k := k) a n₁ hg

lemma out_mir (m : ℕ) (g : Gen) : (g.mir m).out m = g.out m := by cases g <;> rfl

lemma valid_mir (a : kˣ) {m : ℕ} {g : Gen} (hg : g.Valid (k := k) a m) : (g.mir m).Valid (k := k) a m := by
  cases g with
  | cup l i => simp only [mir, Valid]; omega
  | cap l i => simp only [mir, Valid] at hg ⊢; omega
  | V s x y f =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    exact ⟨h2, h1, by omega, fun j hj => h4 j (by omega)⟩
  | W s x y f =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    exact ⟨h2, h1, by omega, fun j hj => h4 j (by omega)⟩
  | X s m₁ n₁ => simp only [mir, Valid] at hg ⊢; omega

lemma valid_mono (a : kˣ) {m m' : ℕ} (hm : m ≤ m') {g : Gen} (hg : g.Valid (k := k) a m) :
    g.Valid (k := k) a m' := by
  cases g with
  | cup l i => simp only [Valid] at hg ⊢; omega
  | cap l i => simp only [Valid] at hg ⊢; omega
  | V s x y f => obtain ⟨h1, h2, h3, h4⟩ := hg; exact ⟨h1, h2, by omega, h4⟩
  | W s x y f => obtain ⟨h1, h2, h3, h4⟩ := hg; exact ⟨h1, h2, by omega, h4⟩
  | X s m₁ n₁ => simp only [Valid] at hg ⊢; omega

lemma out_add (a : kˣ) {m : ℕ} (t : ℕ) {g : Gen} (hg : g.Valid (k := k) a m) : g.out (m + t) = g.out m + t := by
  cases g with
  | cup l i => simp only [out]; omega
  | cap l i => simp only [Valid] at hg; simp only [out]; omega
  | V s x y f => simp only [out]; omega
  | W s x y f => obtain ⟨h1, h2, h3, -⟩ := hg; simp only [out]; omega
  | X s m₁ n₁ => rfl

lemma mir_mir (a : kˣ) {m : ℕ} (t : ℕ) {g : Gen} (hg : g.Valid (k := k) a m) :
    (g.mir m).mir (m + t) = g.shift t := by
  cases g with
  | cup l i => simp only [Valid] at hg; simp only [mir, shift, Gen.cup.injEq, and_true]; omega
  | cap l i => simp only [Valid] at hg; simp only [mir, shift, Gen.cap.injEq, and_true]; omega
  | V s x y f =>
    obtain ⟨h1, h2, h3, -⟩ := hg
    simp only [mir, shift, Gen.V.injEq, and_true]; omega
  | W s x y f =>
    obtain ⟨h1, h2, h3, -⟩ := hg
    simp only [mir, shift, Gen.W.injEq, and_true]; omega
  | X s m₁ n₁ =>
    simp only [Valid] at hg
    simp only [mir, shift, Gen.X.injEq, and_true]; omega

lemma eval_shift (a : kˣ) (t : ℕ) (g : Gen) : (g.shift t).eval (k := k) a = sh t (g.eval a) := by
  cases g <;> simp [shift, eval, sh_nestCup, sh_nestCap, sh_sh, sh_bundleX_add, add_comm]

end Lightlike.TemperleyLieb.Gen

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The number of strands after a word, from `n` before it. -/
def wordOut (n : ℕ) : List Gen → ℕ
  | [] => n
  | g :: L => g.out (wordOut n L)

/-- **The left-right mirror of a word** on `n` strands, crossings kept. -/
def wordMir (n : ℕ) : List Gen → List Gen
  | [] => []
  | g :: L => g.mir (wordOut n L) :: wordMir n L

/-- A word fits on its strands. -/
def WordValid (a : kˣ) (n : ℕ) : List Gen → Prop
  | [] => True
  | g :: L => g.Valid (k := k) a (wordOut n L) ∧ WordValid a n L

/-- **The mirror intertwines a word with its left-right mirror.** -/
theorem reflect_evalWord (a : kˣ) (n : ℕ) :
    ∀ L : List Gen, WordValid (k := k) a n L →
      reflectOp k (wordOut n L) * evalWord (k := k) a L = evalWord a (wordMir n L) * reflectOp k n
  | [], _ => by simp [wordOut, wordMir, evalWord]
  | g :: L, ⟨hg, hL⟩ => by
    have ih := reflect_evalWord a n L hL
    show reflectOp k (g.out (wordOut n L)) * (g.eval a * evalWord a L) =
      (g.mir (wordOut n L)).eval a * evalWord a (wordMir n L) * reflectOp k n
    rw [← mul_assoc, Gen.reflect a hg, mul_assoc, ih, ← mul_assoc]

/-- **A closed word is its own left-right mirror.** -/
theorem evalWord_wordMir_closed (a : kˣ) {L : List Gen} (hL : WordValid (k := k) a 0 L) (h0 : wordOut 0 L = 0) :
    evalWord (k := k) a (wordMir 0 L) = evalWord a L := by
  have := reflect_evalWord (k := k) a 0 L hL
  rwa [h0, reflectOp_zero, one_mul, mul_one, eq_comm] at this

lemma wordOut_mir (n : ℕ) : ∀ L : List Gen, wordOut n (wordMir n L) = wordOut n L
  | [] => rfl
  | g :: L => by simp only [wordMir, wordOut, wordOut_mir n L, Gen.out_mir]

lemma wordOut_add (a : kˣ) (n t : ℕ) :
    ∀ L : List Gen, WordValid (k := k) a n L → wordOut (n + t) L = wordOut n L + t
  | [], _ => rfl
  | g :: L, ⟨hg, hL⟩ => by
    simp only [wordOut]; rw [wordOut_add a n t L hL, Gen.out_add a t hg]

lemma wordValid_mir_self (a : kˣ) (n : ℕ) :
    ∀ L : List Gen, WordValid (k := k) a n L → WordValid (k := k) a n (wordMir n L)
  | [], _ => trivial
  | g :: L, ⟨hg, hL⟩ => ⟨by rw [wordOut_mir]; exact Gen.valid_mir a hg, wordValid_mir_self a n L hL⟩

lemma wordValid_mir (a : kˣ) (n t : ℕ) :
    ∀ L : List Gen, WordValid (k := k) a n L → WordValid (k := k) a (n + t) (wordMir n L)
  | [], _ => trivial
  | g :: L, ⟨hg, hL⟩ => by
    refine ⟨?_, wordValid_mir a n t L hL⟩
    rw [wordOut_add a n t _ (wordValid_mir_self a n L hL), wordOut_mir]
    exact Gen.valid_mono a (by omega) (Gen.valid_mir a hg)

/-- The mirror of the mirror is the translate. -/
lemma wordMir_mir (a : kˣ) (n t : ℕ) :
    ∀ L : List Gen, WordValid (k := k) a n L → wordMir (n + t) (wordMir n L) = L.map (Gen.shift t)
  | [], _ => rfl
  | g :: L, ⟨hg, hL⟩ => by
    simp only [wordMir, List.map_cons]
    rw [wordOut_add a n t _ (wordValid_mir_self a n L hL), wordOut_mir, Gen.mir_mir a t hg,
      wordMir_mir a n t L hL]

lemma evalWord_map_shift (a : kˣ) (t : ℕ) :
    ∀ L : List Gen, evalWord (k := k) a (L.map (Gen.shift t)) = sh t (evalWord a L)
  | [] => by simp [evalWord, sh_one]
  | g :: L => by
    show (g.shift t).eval a * evalWord a (L.map (Gen.shift t)) = sh t (g.eval a * evalWord a L)
    rw [Gen.eval_shift, evalWord_map_shift a t L, sh_mul]

lemma wordOut_append (n : ℕ) (g₀ : Gen) :
    ∀ M : List Gen, wordOut n (M ++ [g₀]) = wordOut (g₀.out n) M
  | [] => rfl
  | g :: M => by simp only [List.cons_append, wordOut, wordOut_append n g₀ M]

lemma wordMir_append (n : ℕ) (g₀ : Gen) :
    ∀ M : List Gen, wordMir n (M ++ [g₀]) = wordMir (g₀.out n) M ++ [g₀.mir n]
  | [] => rfl
  | g :: M => by simp only [List.cons_append, wordMir, wordOut_append, wordMir_append n g₀ M]

lemma wordValid_append (a : kˣ) (n : ℕ) (g₀ : Gen) (h₀ : g₀.Valid (k := k) a n) :
    ∀ M : List Gen, WordValid (k := k) a (g₀.out n) M → WordValid (k := k) a n (M ++ [g₀])
  | [], _ => ⟨h₀, trivial⟩
  | g :: M, ⟨hg, hM⟩ => ⟨by rw [show M.append [g₀] = M ++ [g₀] from rfl, wordOut_append]; exact hg,
      wordValid_append a n g₀ h₀ M hM⟩

lemma evalWord_frame (a : kˣ) (g g' : Gen) (M : List Gen) :
    evalWord (k := k) a (g :: (M ++ [g'])) = g.eval a * (evalWord a M * g'.eval a) := by
  simp [evalWord, List.prod_append]

/-- **Left-right reflection invariance of a rainbow-closed word**, crossings kept: the word `L` on the leftmost `e`
strands, mirrored inside its block, has the closed value of `L`. Hypotheses: `L` fits, keeps `e` strands, is a
Temperley–Lieb element absorbed by the projector `p_e`. -/
theorem closedVal_rainbow_hmirror (a : kˣ) (e : ℕ) {L : List Gen} (hL : WordValid (k := k) a e L)
    (he : wordOut e L = e) (hd : ∀ j, j < e → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hO : evalWord (k := k) a L ∈ CSub (a ^ 2) (e - 1)) (hp : jwAt (a ^ 2) 0 e * evalWord a L = evalWord a L) :
    closedVal (nestCap (a ^ 2) 0 e * evalWord (k := k) a (wordMir e L) * nestCup (a ^ 2) 0 e) =
      closedVal (nestCap (a ^ 2) 0 e * evalWord a L * nestCup (a ^ 2) 0 e) := by
  have hM := wordValid_mir (k := k) a e e L hL
  have hOut : wordOut (e + e) (wordMir e L) = e + e := by
    rw [wordOut_add a e e _ (wordValid_mir_self a e L hL), wordOut_mir, he]
  have hF : WordValid (k := k) a 0 (Gen.cap 0 e :: (wordMir e L ++ [Gen.cup 0 e])) := by
    refine ⟨?_, wordValid_append a 0 (Gen.cup 0 e) (show (0 : ℕ) ≤ 0 from le_rfl) _ ?_⟩
    · rw [wordOut_append]; simp only [Gen.out, Gen.Valid, zero_add, two_mul]; rw [hOut]
    · simpa [Gen.out, two_mul] using hM
  have h0 : wordOut 0 (Gen.cap 0 e :: (wordMir e L ++ [Gen.cup 0 e])) = 0 := by
    simp only [wordOut, wordOut_append, Gen.out, zero_add, two_mul]; rw [hOut]; simp
  have hc := evalWord_wordMir_closed (k := k) a hF h0
  simp only [wordMir, wordMir_append, wordOut_append, Gen.out, Gen.mir, zero_add, two_mul] at hc
  rw [hOut, wordMir_mir a e e L hL] at hc
  simp only [Nat.sub_zero, Nat.sub_self] at hc
  rw [evalWord_frame, evalWord_frame, evalWord_map_shift] at hc
  simp only [Gen.eval] at hc
  rw [mul_assoc, ← hc, ← mul_assoc, closedVal_left_eq_mtr (a ^ 2) hd hO hp, mtr]

end Lightlike.TV
