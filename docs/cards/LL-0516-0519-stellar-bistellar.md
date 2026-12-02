# Statement card: stellar equivalence gives PL homeomorphism, and bistellar moves are stellar equivalences (LL-0516, LL-0519)

| | |
|---|---|
| Results | `Lightlike.PL.SComplex.PLHomeomorphic.of_stellarEquiv` and `PLHomeomorphic.of_stellarEquivIn` (LL-0516, PL4 item m1); `Lightlike.PL.SComplex.bistellar_bistellar` and `StellarEquiv.bistellar` (LL-0519, PL1 item m1) |
| Files | `Lightlike/PL/StellarHomeo.lean`, lines 310 and 322; `Lightlike/PL/Bistellar.lean`, lines 184 and 284 |
| Source | W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geometry & Topology Monographs 2 (1999) 299–320, arXiv:math/9911256: Definition 2.3 (the bistellar move), the stellar moves of §3 (before Definition 3.1), and Theorem 4.5 with the first line of its proof |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (the passages named above) and the Lean files (statements read, not the proofs) |

## 1. The source, word for word

- Definition 2.3: "Suppose that A is an r–simplex in an abstract simplicial complex K and that lk(A, K) = ∂B for some
  (n − r)–simplex B ∉ K. The bistellar move κ(A, B) consists of changing K by removing A ⋆ ∂B and inserting ∂A ⋆ B."
- §3: "This type of operation is called a stellar subdivision, the inverse operation (A, a)⁻¹ that changes K′ to K is
  called a stellar weld. If simplicial complexes K1 and K2 are related by a sequence of starring operations (subdivisions
  or welds) and simplicial isomorphisms, they are called stellar equivalent".
- Theorem 4.5: "Two n–dimensional simplicial complexes are piecewise linearly homeomorphic if and only if they are stellar
  equivalent. Proof Clearly, stellar equivalent complexes are piecewise linearly homeomorphic."

## 2. The Lean statements on `main`, verbatim

```lean
theorem PLHomeomorphic.of_stellarEquivIn {K L : SComplex V} (h : StellarEquivIn K L) : PLHomeomorphic K L
theorem PLHomeomorphic.of_stellarEquiv {K L : SComplex V} (h : StellarEquiv K L) : PLHomeomorphic K L

theorem bistellar_bistellar {K : SComplex V} {A B : Finset V} (h : IsBistellar K A B) :
    (K.bistellar A B h).bistellar B A (isBistellar_bistellar h) = K
theorem StellarEquiv.bistellar {K : SComplex V} {A B : Finset V} (h : IsBistellar K A B) :
    StellarEquiv K (K.bistellar A B h)
```

with `PLHomeomorphic K L` meaning that some map is piecewise linear on the geometric realisation of `K` and maps it
bijectively onto that of `L` (`Lightlike/PL/Realisation.lean`, line 254). `StellarEquiv K L` means that the lifts of `K` and `L`
to `V ⊕ ℕ` are related by subdivisions and welds inside `V ⊕ ℕ`, so new vertices are always available
(`Lightlike/PL/Stellar.lean`, line 416).

## 3. Dictionary

| Lickorish | Lean | Remark |
|---|---|---|
| stellar equivalent (subdivisions, welds, simplicial isomorphisms) | `StellarEquiv`, or `StellarEquivIn` inside a fixed vertex type | Isomorphisms are absorbed by the unlimited supply of vertices in `V ⊕ ℕ`. |
| piecewise linearly homeomorphic | `PLHomeomorphic`, on the realisations in `V →₀ ℝ` | Realisation by finitely supported coordinates. |
| κ(A, B), with lk(A, K) = ∂B and B ∉ K | `K.bistellar A B h` with `h : IsBistellar K A B` | The same move on abstract complexes. |

## 4. Differences from the source

- LL-0516 is the "clearly" direction of Theorem 4.5. The hard direction is Newman's theorem, LL-0064 (its own card).
- LL-0519 is not a numbered statement in Lickorish. That κ(B, A) undoes κ(A, B) is immediate from Definition 2.3, and
  that a bistellar move is a stellar equivalence (one subdivision then one weld) is the easy half of Theorem 5.9 (§5). The
  Lean statements have no extra hypotheses.

## 5. Conjecture check

Not a conjecture: classical PL topology, read in Lickorish.
