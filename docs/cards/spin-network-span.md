# Statement card: gauge-invariant functions on a graph are spanned by spin networks (GC2)

| | |
|---|---|
| Result | partly on `main`: `Lightlike/Canonical/SpinNetworkBasis/` (`act`, `gauge`, `gaugeInv`, `phiHilbertBasis`, `gauge_mem_Wn`); the span theorem is missing; the milestone GC2 (v2.0), whose checklist is to be written |
| Source | J. C. Baez, *Spin network states in gauge theory*, arXiv:gr-qc/9411007, Lemma 3; A. Ashtekar, J. Lewandowski, arXiv:gr-qc/0404018, Section IV |
| Card written | 2 Dec 2026, from the arXiv PDF of Baez (text extracted; Lemma 3 read). Ashtekar–Lewandowski not read for the card |

## 1. The source, word for word

Baez, Lemma 3: "In a manner independent of the choice of trivialization of P, L²(A/G) is isomorphic as a Hilbert
space to ⊕_{ρ∈Λ^E} ⊗_{v∈V} Inv(v, ρ). As a consequence, L²(A/G) is spanned by spin network states".

## 2. The intended Lean statement

For a finite directed graph (V, E) and G = SU(2) with the product Haar measure `haarPi E`:
`gaugeInv = ⨆ (n : E → ℕ), (spin-network subspace of colouring n)`, i.e. the closed span of the spin-network
functions, over all colourings and all intertwiners at the vertices, is the gauge-invariant subspace of
L²(SU(2)^E). With it, `gaugeInv` is the Hilbert direct sum over n of ⊗_v Inv(v, n), Baez's isomorphism.

## 3. Dictionary and differences

| Baez | Lightlike | Remark |
|---|---|---|
| a compact connected G, a graph in a manifold, A/G | SU(2), an abstract finite directed graph, `Lp ℂ 2 (haarPi E)` with its gauge action `act` | A special case; the manifold plays no role for one graph. |
| "spanned by spin network states" (closed span) | the closed span | The same. |

## 4. Conjecture check

Not a conjecture: Baez, Lemma 3, read.
