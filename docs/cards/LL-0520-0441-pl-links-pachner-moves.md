# Statement card: links in closed combinatorial manifolds, and Pachner's theorem for 3- and 4-complexes (LL-0520, LL-0441)

| | |
|---|---|
| Results | `Lightlike.PL.SComplex.IsPLSphere.isClosedCombManifold` and `IsClosedCombManifold.link_face` (LL-0520, PL1 item m1); `Lightlike.PL.pachner3` and `pachner4` (LL-0441, PL2 item m2) |
| Files | `Lightlike/PL/Links.lean`, lines 283 and 295; `Lightlike/PL/PachnerMoves.lean`, lines 551 and 233; definitions in `Lightlike/PL/Manifold.lean` |
| Source | W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, arXiv:math/9911256: Definition 2.2, Definition 3.1, Lemma 3.2 and Theorem 5.9 (the registered locations are Definition 2.2 for LL-0520 and Theorem 5.9 for LL-0441) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (the passages named above) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word

- Definition 2.2: "A combinatorial n–sphere is a simplicial complex S^n piecewise linearly homeomorphic to ∂∆^{n+1}. A
  combinatorial n–manifold is a simplicial complex M such that, for every vertex v of M, lk(v, M) is a combinatorial
  (n − 1)–ball or a combinatorial (n − 1)–sphere."
- Definition 3.1: "A stellar n–sphere is a simplicial complex S^n stellar equivalent to ∂∆^{n+1}. A stellar n–manifold is a
  simplicial complex M such that, for every vertex v of M, lk(v, M) is a stellar (n − 1)–ball or a stellar (n − 1)–sphere."
- Lemma 3.2: "Suppose M is a stellar n–manifold. (1) If A is an s–simplex of M then lk(A, M) is a stellar (n − s − 1)–ball
  or (n − s − 1)–sphere. (2) If M ∼ M′ then M′ is a stellar n–manifold."
- Theorem 5.9: "Closed combinatorial n–manifolds are piecewise linearly homeomorphic if and only if they are bistellar
  equivalent."

## 2. The Lean statements on `main`, verbatim

```lean
theorem IsPLSphere.isClosedCombManifold {n : ℕ} {K : SComplex V} (h : IsPLSphere n K) :
    IsClosedCombManifold n K
theorem IsClosedCombManifold.link_face {n : ℕ} {K : SComplex V} (h : IsClosedCombManifold n K)
    {σ : Finset V} (hσ : σ ∈ K) (hne : σ.Nonempty) :
    ∃ A : Finset (V ⊕ ℕ), #A + #σ = n + 2 ∧ StellarEquivIn (K.link σ).lift (boundary A)

theorem pachner3 {K K' : Complex3 V} (hK : IsCombManifold K) (hne : K.tets.Nonempty) :
    StellarEquiv (ofComplex3 K) (ofComplex3 K') ↔
      Relation.EqvGen Move3Step (mapComplex3 K (Function.Embedding.inl : V ↪ V ⊕ ℕ))
        (mapComplex3 K' (Function.Embedding.inl : V ↪ V ⊕ ℕ))
theorem pachner4 {K K' : Complex4 V} (hK : IsCombManifold4 K) (hne : K.simps.Nonempty) :
    StellarEquiv (ofComplex4 K) (ofComplex4 K') ↔
      Relation.EqvGen Move4Step (mapComplex4 K (Function.Embedding.inl : V ↪ V ⊕ ℕ))
        (mapComplex4 K' (Function.Embedding.inl : V ↪ V ⊕ ℕ))
```

with `IsPLSphere n K`: K is stellar equivalent to the boundary of an (n+1)-simplex; and `IsClosedCombManifold n K`: every
vertex link is stellar equivalent to the boundary of a simplex on n + 1 vertices (`Manifold.lean`, lines 126 and 133).

## 3. Dictionary

| Lickorish | Lean | Remark |
|---|---|---|
| combinatorial n-sphere, PL homeomorphic to ∂Δ^{n+1} (Def. 2.2) | `IsPLSphere n K`, stellar equivalent to ∂Δ^{n+1} | Lean uses Lickorish's *stellar* sphere (Def. 3.1). The two agree by Theorem 4.5 (Newman; LL-0064 and LL-0516). |
| closed combinatorial n-manifold: every vertex link a combinatorial (n−1)-sphere | `IsClosedCombManifold n K` | Again the stellar form. |
| lk(A, M) of an s-simplex is a stellar (n−s−1)-sphere | `link_face`: stellar equivalent to ∂ of a simplex on n + 2 − #σ vertices | #σ = s + 1, so n + 2 − #σ = n − s + 1 vertices: an (n−s−1)-sphere. The empty face is excluded; a top face gives the (−1)-sphere {∅}. |
| bistellar equivalent closed n-manifolds (Thm 5.9) | `EqvGen Move3Step` (2-3, 3-2, 1-4, 4-1) and `EqvGen Move4Step` (the 4D moves) on complexes given by their top simplices | For n = 3 and n = 4 these are all the bistellar moves. |

## 4. Differences from the source

- **Form (stellar instead of PL).** Both entries are stated with stellar equivalence. Lickorish's Definition 2.2 and
  Theorem 5.9 use PL homeomorphism. The bridge is Theorem 4.5, which the library has in both directions (LL-0064, LL-0516),
  so this is a representation, not a weakening.
- **LL-0441: n = 3 and n = 4 only, and complexes given by their top simplices** (`Complex3`, `Complex4`), as the
  Ponzano–Regge and spin-foam code uses them. Theorem 5.9 is for every n. The all-n stellar version is LL-0023 (its own card).
  Only `K` is assumed to be a closed combinatorial manifold. `K'` needs no hypothesis, since stellar equivalence preserves it
  (Lemma 3.2 (2)).
- **LL-0520** is Lemma 3.2 (1) in the closed case, and its first half is Lemma 3.2 (2) applied to M = ∂Δ^{n+1}. The
  registered location, Definition 2.2, is the definition, not these statements. Lemma 3.2 is the better location.

## 5. Conjecture check

Not a conjecture: Pachner (1991) and the stellar theory in Lickorish (1999).
