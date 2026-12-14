import Lightlike.RandomGeometry.RandomMatrix.WignerMoments

/-!
# Wigner's theorem by moments: the word expansion (statements)

The route of Anderson, Guionnet and Zeitouni, §2.1.3 (the proof of Lemma 2.1.6), split into
statements. A closed word of length `k` on `N` letters is a map `w : Fin k → Fin N`, read cyclically;
its edges are the unordered pairs `{w t, w (t + 1)}`.

* `ExpMomentWordExpansion`: `m_k^N = N^{-1-k/2} Σ_w E Π_t ξ(w t, w (t+1))`, with `ξ` the unscaled
  entries (`WignerEntries.entry`);
* `WordWeightVanishes`: a word with an edge used exactly once has expectation `0`;
* `WordWeightBounded`: the expectations are bounded uniformly in the word, for each `k`;
* `VertexBound`, `VertexBoundEq`: a word whose edges are all used at least twice has at most
  `k/2 + 1` letters, with equality only for tree words (`IsTreeWord`);
* `TreeWordWeight`: a tree word has expectation `1`;
* `CardTreeWords`: there are `Cat(m) · N (N − 1) ⋯ (N − m)` tree words of length `2m` (`m ≥ 1`).

Together they give `WignerMomentsConverge`; the assembly is a later piece. Numerical check (Python, outside the repository): the
count of `CardTreeWords` for `m = 1, 2, 3` and `N ≤ 5`, and the bound and equality case of
`VertexBound` for `k ≤ 7`, by enumeration.
-/

open MeasureTheory Finset

namespace Lightlike.RandomGeometry.Wigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace WignerEntries

variable (W : WignerEntries μ)

/-- The unscaled entry `ξ(i, j)`: `Z i j` above the diagonal, `Z j i` below it, `Y i` on it. -/
def entry (i j : ℕ) (ω : Ω) : ℝ := if i < j then W.Z i j ω else if j < i then W.Z j i ω else W.Y i ω

/-- The expectation of a closed word: `E Π_t ξ(w t, w (t + 1))`, indices read cyclically. -/
noncomputable def wordWeight {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  ∫ ω, ∏ t : Fin k, W.entry (w t) (w (finRotate k t)) ω ∂μ

end WignerEntries

/-- The number of times a closed word uses the unordered edge `e`. -/
def edgeCount {k : ℕ} (w : Fin k → ℕ) (e : Sym2 ℕ) : ℕ :=
  #{t : Fin k | s(w t, w (finRotate k t)) = e}

/-- The number of distinct letters of a word. -/
def numLetters {k : ℕ} (w : Fin k → ℕ) : ℕ := #(univ.image w)

/-- A **tree word** of length `2m`: no edge is a loop, every edge it uses is used exactly twice, and it
has `m + 1` letters (so its graph is a tree with `m` edges, each walked once in each direction). -/
def IsTreeWord {m : ℕ} (w : Fin (2 * m) → ℕ) : Prop :=
  (∀ t, w t ≠ w (finRotate (2 * m) t)) ∧ (∀ e, edgeCount w e = 0 ∨ edgeCount w e = 2) ∧
    numLetters w = m + 1

/-- **The word expansion** (AGZ (2.1.10)–(2.1.11)): `m_k^N = N^{-1-k/2} Σ_w E Π_t ξ(w t, w (t+1))`,
over the closed words `w : Fin k → Fin N`, for `k ≥ 1` (at `k = 0` the trace is `N` and there is one
empty word). -/
def ExpMomentWordExpansion : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (N k : ℕ), 1 ≤ N → 1 ≤ k →
    expMoment W N k =
      (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ k * ∑ w : Fin k → Fin N, W.wordWeight (fun t => (w t : ℕ))

/-- **A word with an edge used exactly once has expectation `0`** (independence and centred
entries). -/
def WordWeightVanishes : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (k : ℕ) (w : Fin k → ℕ), (∃ e, edgeCount w e = 1) → W.wordWeight w = 0

/-- **The expectations of the words of length `k` are bounded uniformly in the word** (finite
moments and Hölder). -/
def WordWeightBounded : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (k : ℕ), ∃ C : ℝ, ∀ w : Fin k → ℕ, |W.wordWeight w| ≤ C

/-- **The vertex bound** (AGZ, the count of the graph of a word): a closed word of length `k` whose
edges are all used at least twice has at most `k/2 + 1` letters. -/
def VertexBound : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ e, edgeCount w e ≠ 1) → numLetters w ≤ k / 2 + 1

/-- **The equality case of the vertex bound**: a closed word of length `2m` (`m ≥ 1`) whose edges are
all used at least twice and which has `m + 1` letters is a tree word. -/
def VertexBoundEq : Prop :=
  ∀ (m : ℕ) (w : Fin (2 * m) → ℕ), 1 ≤ m → (∀ e, edgeCount w e ≠ 1) → numLetters w = m + 1 →
    IsTreeWord w

/-- **A tree word has expectation `1`**: each of its `m` edges is an off-diagonal entry used twice,
of variance `1`. -/
def TreeWordWeight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (m : ℕ) (w : Fin (2 * m) → ℕ), IsTreeWord w → W.wordWeight w = 1

/-- **The tree words are counted by the Catalan numbers** (AGZ Lemma 2.1.2 with the Dyck-path
bijection): for `m ≥ 1` there are `Cat(m) · N (N − 1) ⋯ (N − m)` tree words of length `2m` on `N`
letters. -/
def CardTreeWords : Prop :=
  ∀ m N : ℕ, 1 ≤ m →
    Nat.card {w : Fin (2 * m) → Fin N // IsTreeWord (fun t => (w t : ℕ))} =
      catalan m * N.descFactorial (m + 1)

end Lightlike.RandomGeometry.Wigner
