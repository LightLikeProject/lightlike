# Statement card: the Turaev–Viro state sum at r = 3 is a PL invariant (LL-0289)

| | |
|---|---|
| Result | `Lightlike.TV.turaevViro3_plHomeomorphic` (LL-0289) |
| Files | `Lightlike/TuraevViro/PLInvariance.lean` |
| Source | V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, de Gruyter (1994), chapter VII ("Simplicial state sums on 3-manifolds") |
| Card written | 2 Dec 2026, from the Lean file (read). Turaev's book was not read (no open copy), so the comparison with the source is pending |

## 1. The source

Not read. The claim is that the normalised Turaev–Viro state sum of a closed 3-manifold does not depend on the
triangulation, so it is a topological (PL) invariant.

## 2. The Lean statement on `main`, verbatim

```lean
theorem turaevViro3_plHomeomorphic {K L : Complex3 V} (hK : IsCombManifold K)
    (hKne : K.tets.Nonempty) (hLne : L.tets.Nonempty)
    (h : SComplex.PLHomeomorphic (ofComplex3 K) (ofComplex3 L)) :
    turaevViro (r := 3) (by norm_num) K = turaevViro (r := 3) (by norm_num) L
```

## 3. Dictionary and differences

| Turaev | Lean | Remark |
|---|---|---|
| every level r | r = 3 | **Narrower**: PL invariance is proven here at r = 3; at every r ≥ 2 the library proves the move invariance (LL-0593), and the step from moves to PL homeomorphism (Pachner, PL2; Newman, PL4) is what this theorem adds at r = 3. |
| closed 3-manifolds up to homeomorphism | closed combinatorial 3-manifolds on `Complex3`, up to PL homeomorphism of their realisations | The PL category. Homeomorphism needs Moise's theorem (PL6, not on `main`). |
| K a manifold | `IsCombManifold K` and both complexes non-empty | The hypothesis on L follows from the PL homeomorphism. |

## 4. Conjecture check

Not a conjecture: Turaev–Viro's theorem (not read here), proven at r = 3.
