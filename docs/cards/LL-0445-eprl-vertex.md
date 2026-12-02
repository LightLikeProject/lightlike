# Statement card: the Euclidean EPRL vertex amplitude with fusion coefficients (LL-0445, LL-0446, LL-0447, SF6)

| | |
|---|---|
| Result | `Lightlike.Spin4.eprlVertex_eq_fifteenJ` and `eprlNode_eq_eprlIntertwiner`, `eprlVertex_eq_sum` (LL-0445); selection rules, `eprlVertex_zero`, and the BF limit `eprlVertex_zero_right` (LL-0446); `eprlVertex_eq_vertexNineJ`, `eprlVertex_im` (LL-0447) |
| Files | `Lightlike/Spin4/Vertex.lean` |
| Source | J. Engle, E. Livine, R. Pereira, C. Rovelli, arXiv:0711.0146, Section III |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; §III read up to the intertwiner construction) and the Lean file (read) |

## 1. The source, word for word

§III, after (27): "This construction defines also an embedding from the SU(2) spin networks to the Spin(4) spin networks on Γ
… followed by the group averaging over Spin(4) at every node". "Imposing C_e = 0 strongly on the states in H₀ selects in
each link the lowest (resp. highest) SU(2) irreducible. Group averaging over Spin(4) defines then the physical intertwiner
space for the node e." The vertex amplitude is the evaluation of the resulting Spin(4) spin network on the boundary of the
4-simplex; the explicit fusion-coefficient form (15j symbols of the two factors weighted by fusion coefficients) is the one
the library proves equal to it.

## 2. The Lean statement on `main` (the 15j form), verbatim

```lean
theorem eprlVertex_eq_fifteenJ (n m : Fin 10 → ℕ) (z : Fin 5 → ℕ) :
    eprlVertex n m z =
      ∑ P ∈ Fintype.piFinset (fun a => nodeChannel4 (k5Spins n a) (k5Spins m a)),
        (∏ a, nodeFusion (k5Spins n a) (k5Spins m a) (z a) (P a).1 (P a).2) *
          (fifteenJSimplex (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) (n 9)
            (P 0).1 (P 1).1 (P 2).1 (P 3).1 (P 4).1 : ℂ) *
          (fifteenJSimplex (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9)
            (P 0).2 (P 1).2 (P 2).2 (P 3).2 (P 4).2 : ℂ)
```

The BF limit: for m = 0, `eprlVertex n 0 z = fifteenJSimplex n … z` (`eprlVertex_zero_right`, under `IsVertexBoundary n 0 z`).

## 3. Dictionary and differences

| EPRL | Lean | Remark |
|---|---|---|
| the vertex: Spin(4) evaluation of the boundary spin network of the 4-simplex, γ < 1 | `eprlVertex n m z`, the contraction along K5 of EPRL intertwiners, with SU(2) intertwiner labels z at the five nodes | The 15j form above is a theorem, not the definition. |
| γ = 1 (self-dual), j⁻ = 0 | `eprlVertex_zero_right`: m = 0 gives the SU(2) BF (Ooguri) vertex | "Formally γ = 1", as the docstring says. |
| real amplitude | `eprlVertex_im` (imaginary part zero, LL-0447) | Reality, from the 9j form. |

## 4. Conjecture check

Not a conjecture: the EPRL vertex of §III (read) and its standard fusion-coefficient form; proven here.
