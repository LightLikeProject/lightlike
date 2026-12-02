# Statement card: Wigner's semicircle law by moments (RN4 m1)

| | |
|---|---|
| Result | not written yet here: the milestone RN4 (v2.0), item m1 of `docs/tasks/checklists.yaml`. Elsewhere (cite only, not importable): Tau Ceti `tendsto_integral_integral_pow_spectralMeasure_wignerMatrix'` (`Probability/RandomMatrix/SpectralMoment/Expected.lean:312`) |
| Source | G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge (2010), §2.1, (2.1.1)–(2.1.2), Theorem 2.1.1, Lemmas 2.1.6 and 2.1.7 |
| Card written | 2 Dec 2026, from the authors' PDF (text extracted; §2.1 up to Lemma 2.1.7 read) |

## 1. The source, word for word

(2.1.1)–(2.1.2): "Start with two independent families of i.i.d., zero mean, real-valued random variables {Z_{i,j}}_{1≤i<j}
and {Y_i}_{1≤i}, such that EZ²_{1,2} = 1 and, for all integers k ≥ 1, r_k := max(E|Z_{1,2}|^k, E|Y_1|^k) < ∞. Consider the
(symmetric) N × N matrix X_N with entries X_N(j, i) = X_N(i, j) = Z_{i,j}/√N if i < j, Y_i/√N if i = j. We call such a
matrix a Wigner matrix".

Theorem 2.1.1 (Wigner): "For a Wigner matrix, the empirical measure L_N converges weakly, in probability, to the standard
semicircle distribution." With m_k^N := ⟨L̄_N, x^k⟩, Lemma 2.1.6: "For every k ∈ ℕ, lim_{N→∞} m_k^N = m_k", and Lemma
2.1.7: for every k and ε > 0, lim P(|⟨L_N, x^k⟩ − ⟨L̄_N, x^k⟩| > ε) = 0.

## 2. The intended Lean statement

For a Wigner matrix in the sense of (2.1.1)–(2.1.2), and every k, (1/N) E tr(X_N^k) → m_k, where m_{2j} = C_j (the
Catalan number) and m_{2j+1} = 0. Lemma 2.1.7's convergence in probability is optional, a stated extension.

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| i.i.d. entries, all moments finite, real symmetric | "scaled Wigner matrices" | The statement takes the source's hypotheses. Tau Ceti's theorem is more general (triangular arrays, uniformly bounded moments of the needed order). |
| m_k^N → m_k, the expected moments (Lemma 2.1.6) | "moments converge to the Catalan numbers" | The expected moments, as in Lemma 2.1.6; the mode of convergence is named. |

## 4. Conjecture check

Not a conjecture: AGZ Lemma 2.1.6, read.
