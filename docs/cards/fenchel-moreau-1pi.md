# Statement card: Fenchel–Moreau, and the Legendre transform of log Z as the 1PI generating function (FT6 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone FT6 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Source | C. Clason, *Nonsmooth Analysis and Optimization*, arXiv:1708.04180, §5.1, Theorem 5.1; B. Delamotte, arXiv:cond-mat/0702365, eq. (2.24) and footnote 6 (the corrected locations, parked until arXiv verification works) |
| Card written | 2 Dec 2026, from the arXiv PDFs (text extracted; the passages below read). Elsewhere (cite only): Tau Ceti `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq` (`Analysis/Convex/FenchelMoreau.lean:212`) |

## 1. The source, word for word

Clason §5.1: for proper F : X → ℝ̄ on a normed space, "F*(x*) = sup_{x∈X} ⟨x*, x⟩ − F(x)", and "F* is always convex and
lower semicontinuous (as long as F is indeed proper)". Theorem 5.1 (Fenchel–Moreau–Rockafellar): "Let F : X → ℝ̄ be
proper. Then, (i) F** ≤ F; (ii) F** = F^Γ; (iii) F** = F if and only if F is convex and lower semicontinuous."

Delamotte: the Legendre transform "Γ′_k[M] + W_k[B] = BM" (2.24), and footnote 6: the Gibbs free energy, the Legendre
transform of the Helmholtz free energy, "is the generating functional of the one-particle irreducible (1PI)
correlation functions."

## 2. The intended Lean statements

- m1: for f : ℝⁿ → EReal proper, f* is convex and lower semicontinuous, and f** = f iff f is convex and lower
  semicontinuous (Clason's Theorem 5.1(iii) on ℝⁿ).
- m2: for the formal zero-dimensional quartic model of FT1, W(J) = log Z(J) as a formal power series in g and J, its
  Legendre transform Γ(φ) = sup_J (Jφ − W(J)), taken order by order, generates the one-particle-irreducible graphs
  of FT1's expansion: the coefficient of g^m φ^k/k! in Γ is minus the sum over 1PI graphs with m vertices and k legs
  of W(Γ)/|Aut Γ| (the sign convention named in the docstring).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| proper F on a normed space, values in ℝ ∪ {+∞} | "a convex lower-semicontinuous function on ℝⁿ" | A special case of the source. Properness (F ≢ +∞, F > −∞) is a hypothesis of the source that the done-when leaves implicit; the statement names it. |
| Γ as the generating functional of 1PI functions (a remark in a footnote) | "generates the one-particle-irreducible graphs of FT1's expansion" | The source states it as a physics remark, not a theorem with graphs. The combinatorial statement is standard (e.g. Jackson–Kempf–Morales, not read), and the comparison for m2 is pending. |

## 4. Conjecture check

m1: not a conjecture (Clason, Theorem 5.1, read). m2: published as a standard result of zero-dimensional QFT, but its
graph-theoretic form is not in the cited text; the comparison is pending (PROXY), and it is not marked a conjecture.
A truth check at low order is cheap: the order-g 1PI vertex of the quartic model (the milestone's trust check t2).
