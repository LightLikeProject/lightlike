import Mathlib
import Lightlike.TemperleyLieb.StrandExpansion
import Lightlike.TemperleyLieb.StrandLocal

/-!
# Strand words valid on a number of strands

`validW n t` follows the number of open strands through a strand word from `n` (the head acting last): a cup at
`i` needs `i ≤` the strands, a cap at `p` needs `p + 1 <` the strands. The strand graph run succeeds exactly when
the word is valid, and ends on the same number of strands (`gRunFrom_isSome_of_validW`). Concatenations of valid
words are valid (`validW_append`).

Beyond QU2: validity of strand words on given numbers of strands, for any expansion of a network generator.
-/

namespace Lightlike.TemperleyLieb

/-- The number of open strands after a strand word applied to `n` strands, or `none` when a generator does not fit. -/
def validW : ℕ → List SGen → Option ℕ
  | n, [] => some n
  | n, g :: t => (validW n t).bind fun m => match g with
    | .cup i => if i ≤ m then some (m + 2) else none
    | .cap p => if p + 1 < m then some (m - 2) else none

/-- Validity of a concatenation: the part applied first, then the rest. -/
lemma validW_append (n : ℕ) (t u : List SGen) : validW n (t ++ u) = (validW n u).bind fun m => validW m t := by
  induction t with
  | nil => simp [validW]
  | cons g t ih =>
    simp only [List.cons_append, validW, ih, Option.bind_assoc]

/-- **A valid word runs on the strand graph**, from any state with the right number of open strands, and ends on
the strands `validW` says. -/
theorem gRunFrom_isSome_of_validW (j : ℕ) : ∀ (t : List SGen) (st : GState) (m : ℕ),
    validW st.len t = some m → ∃ st', gRunFrom j t st = some st' ∧ st'.len = m
  | [], st, m, h => by
    simp only [validW, Option.some.injEq] at h
    exact ⟨st, rfl, h⟩
  | g :: t, st, m, h => by
    simp only [validW, Option.bind_eq_some_iff] at h
    obtain ⟨m0, h0, hg⟩ := h
    obtain ⟨st0, hst0, hl0⟩ := gRunFrom_isSome_of_validW j t st m0 h0
    cases g with
    | cup i =>
      simp only at hg
      split_ifs at hg with hi
      simp only [Option.some.injEq] at hg
      refine ⟨_, by rw [gRunFrom, hst0, Option.bind_some, gStep, ite_pos' (by omega)], by simp; omega⟩
    | cap p =>
      simp only at hg
      split_ifs at hg with hp
      simp only [Option.some.injEq] at hg
      refine ⟨_, by rw [gRunFrom, hst0, Option.bind_some, gStep, ite_pos' (by omega)], by simp; omega⟩

/-- Every word of a combination is valid from `n` to `m` strands. -/
def SPoly.Valid {k : Type*} (n m : ℕ) (P : SPoly k) : Prop := ∀ x ∈ P, validW n x.2 = some m

/-- Products of valid combinations are valid. -/
lemma SPoly.Valid.mul {k : Type*} [Field k] {n p m : ℕ} {P Q : SPoly k} (hP : SPoly.Valid p m P)
    (hQ : SPoly.Valid n p Q) : SPoly.Valid n m (SPoly.mul P Q) := by
  intro x hx
  simp only [SPoly.mul, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [validW_append, hQ z hz, Option.bind_some, hP y hy]

/-- A word valid on `n` strands is valid on more, with as many extra strands at the end. -/
lemma validW_add (d : ℕ) : ∀ (t : List SGen) (n m : ℕ), validW n t = some m → validW (n + d) t = some (m + d)
  | [], n, m, h => by simp only [validW, Option.some.injEq] at h ⊢; omega
  | g :: t, n, m, h => by
    simp only [validW, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m0, h0, hg⟩ := h
    refine ⟨m0 + d, validW_add d t n m0 h0, ?_⟩
    cases g with
    | cup i => simp only at hg ⊢; split_ifs at hg ⊢ with h1 h2 <;> simp_all <;> omega
    | cap p => simp only at hg ⊢; split_ifs at hg ⊢ with h1 h2 <;> simp_all <;> omega

/-- Valid combinations stay valid on more strands. -/
lemma SPoly.Valid.add {k : Type*} {n m : ℕ} {P : SPoly k} (h : SPoly.Valid n m P) (d : ℕ) :
    SPoly.Valid (n + d) (m + d) P := fun x hx => validW_add d x.2 n m (h x hx)

/-- **The Jones–Wenzl expansion is valid**: every word of `jwExp q s n` is valid on `N ≥ s + n` strands, from `N`
to `N`. -/
theorem jwExp_valid {k : Type*} [Field k] (q : kˣ) (s : ℕ) : ∀ n N, s + n ≤ N → SPoly.Valid N N (jwExp (k := k) q s n)
  | 0, N, _ => by intro x hx; simp [jwExp] at hx; subst hx; rfl
  | 1, N, _ => by intro x hx; simp [jwExp] at hx; subst hx; rfl
  | n + 2, N, hN => by
    have ih := jwExp_valid q s (n + 1) N (by omega)
    have he : SPoly.Valid N N ([(1, [SGen.cup (n + s), SGen.cap (n + s)])] : SPoly k) := by
      intro x hx; simp at hx; subst hx
      simp only [validW, Option.bind_some]
      rw [ite_pos' (by omega), Option.bind_some, ite_pos' (by omega)]
      congr 1; omega
    intro x hx
    simp only [jwExp, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · simp only [SPoly.smul, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (ih.mul (he.mul ih)) y hy

/-- Nested cups at the junction `l ≤ N` are valid from `N` to `N + 2 i` strands. -/
lemma nestCupW_valid (l : ℕ) : ∀ i N, l ≤ N → validW N (nestCupW l i) = some (N + 2 * i)
  | 0, N, _ => by simp [nestCupW, validW]
  | i + 1, N, h => by
    simp only [nestCupW, validW, nestCupW_valid l i N h, Option.bind_some]
    rw [ite_pos' (by omega)]; congr 1

/-- Nested caps at the junction `l` are valid from `N ≥ l + 2 i` to `N - 2 i` strands. -/
lemma nestCapW_valid (l : ℕ) : ∀ i N, l + 2 * i ≤ N → validW N (nestCapW l i) = some (N - 2 * i)
  | 0, N, _ => by simp [nestCapW, validW]
  | i + 1, N, h => by
    rw [nestCapW, validW_append]
    simp only [validW, Option.bind_some]
    rw [ite_pos' (by omega), Option.bind_some, nestCapW_valid l i (N - 2) (by omega)]
    congr 1; omega

/-- A single word with coefficient one is a valid combination exactly when it is valid. -/
lemma SPoly.valid_single {k : Type*} [One k] {n m : ℕ} {t : List SGen} (h : validW n t = some m) :
    SPoly.Valid n m ([((1 : k), t)] : SPoly k) := by
  intro x hx; simp at hx; subst hx; exact h

/-- **The vertex expansion is valid** for an admissible vertex (`i ≤ a`, `i ≤ b`): from `a + b - 2 i` strands to
`a + b`. -/
theorem VopExp_valid {k : Type*} [Field k] (q : kˣ) {a b i : ℕ} (ha : i ≤ a) (hb : i ≤ b) :
    SPoly.Valid (a + b - 2 * i) (a + b) (VopExp (k := k) q a b i) := by
  have h1 := jwExp_valid (k := k) q 0 a (a + b) (by omega)
  have h2 := jwExp_valid (k := k) q a b (a + b) le_rfl
  have h3 : SPoly.Valid (a + b - 2 * i) (a + b) ([((1 : k), nestCupW (a - i) i)] : SPoly k) :=
    SPoly.valid_single (by rw [nestCupW_valid _ _ _ (by omega)]; congr 1; omega)
  have h4 := jwExp_valid (k := k) q 0 (a + b - 2 * i) (a + b - 2 * i) (by omega)
  exact (h1.mul h2).mul (h3.mul h4)

/-- **The dual vertex expansion is valid** for an admissible vertex: from `a + b` strands to `a + b - 2 i`. -/
theorem WopExp_valid {k : Type*} [Field k] (q : kˣ) {a b i : ℕ} (ha : i ≤ a) (hb : i ≤ b) :
    SPoly.Valid (a + b) (a + b - 2 * i) (WopExp (k := k) q a b i) := by
  have h1 := jwExp_valid (k := k) q 0 (a + b - 2 * i) (a + b - 2 * i) (by omega)
  have h2 : SPoly.Valid (a + b) (a + b - 2 * i) ([((1 : k), nestCapW (a - i) i)] : SPoly k) :=
    SPoly.valid_single (by rw [nestCapW_valid _ _ _ (by omega)])
  have h3 := jwExp_valid (k := k) q 0 a (a + b) (by omega)
  have h4 := jwExp_valid (k := k) q a b (a + b) le_rfl
  exact (h1.mul h2).mul (h3.mul h4)

/-- A crossing expansion at `i` is valid on `N > i + 1` strands. -/
lemma crossExp_valid {k : Type*} [Field k] (c : k) {i N : ℕ} (h : i + 1 < N) :
    SPoly.Valid N N (crossExp c i) := by
  intro x hx
  simp only [crossExp, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rfl
  · simp only [validW, Option.bind_some]
    rw [ite_pos' h, Option.bind_some, ite_pos' (by omega)]; congr 1; omega

/-- A strand crossing `T(s, m)` is valid on `N ≥ s + m + 1` strands. -/
lemma strandTExp_valid {k : Type*} [Field k] (c : k) (s : ℕ) : ∀ m N, s + m + 1 ≤ N →
    SPoly.Valid N N (strandTExp c s m)
  | 0, N, _ => by intro x hx; simp [strandTExp] at hx; subst hx; rfl
  | m + 1, N, h => (strandTExp_valid c s m N (by omega)).mul (crossExp_valid c (by omega))

/-- **The bundle crossing expansion is valid**: `X(0; m, n)` on `m + n` strands. -/
theorem bundleXExp_valid {k : Type*} [Field k] (c : k) (m : ℕ) : ∀ n,
    SPoly.Valid (m + n) (m + n) (bundleXExp c 0 m n)
  | 0 => by intro x hx; simp [bundleXExp] at hx; subst hx; rfl
  | n + 1 => by
    have ih := (bundleXExp_valid c m n).add 1
    exact (strandTExp_valid c (0 + n) m (m + (n + 1)) (by omega)).mul (by simpa [Nat.add_assoc] using ih)

end Lightlike.TemperleyLieb
