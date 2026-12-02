# Statement card: the classification of closed combinatorial surfaces up to 2D bistellar moves (LL-0143, LL-0144)

| | |
|---|---|
| Result | `Lightlike.Surfaces.classify`, `classify_unique`, `isSurface_iff_classify`, `exists_eqvGen_stdModel_iff` (LL-0144); `Lightlike.Surfaces.plHomeomorphic_iff` (LL-0143) |
| Files | `Lightlike/Surfaces/Classify.lean`, `Lightlike/Surfaces/PLClassify.lean` |
| Source | W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999), arXiv:math/9911256, Theorem 5.9 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; Theorem 5.9 read) and the Lean files (read) |

## 1. The source, word for word

Theorem 5.9: "Closed combinatorial n–manifolds are piecewise linearly homeomorphic if and only if they are bistellar
equivalent." (Lickorish credits Pachner and Newman.) The classification of surfaces by orientability and Euler
characteristic is the classical theorem it is combined with (not stated in Lickorish).

## 2. The Lean statements on `main`, verbatim

```lean
theorem classify [Infinite V] {L : Finset (Finset V)} (hS : IsSurface L) :
    ∃ (b : Bool) (n : ℕ) (f : ℕ ↪ V), EqvGen Move2 L (liftK f (stdModel b n))

theorem plHomeomorphic_iff [Infinite V] {L L' : Finset (Finset V)} (hS : IsSurface L)
    (hS' : IsSurface L') :
    PLHomeomorphic (closure L) (closure L') ↔
      (IsOrientable L ↔ IsOrientable L') ∧ euler2 L = euler2 L'
```

`classify_unique` makes the standard model unique.

## 3. Dictionary and differences

| Source | Lean | Remark |
|---|---|---|
| bistellar equivalence, including simplicial isomorphisms | `EqvGen Move2` with a placement `liftK f` of the standard model | Isomorphisms enter through the placement f : ℕ ↪ V; `[Infinite V]` provides fresh vertices. |
| n-manifolds, n arbitrary | n = 2 | The 2D case of Theorem 5.9, together with the classification by orientability and χ. |

## 4. Conjecture check

Not a conjecture: Lickorish Theorem 5.9 (read) for n = 2, with the classical classification of surfaces; proven here.
