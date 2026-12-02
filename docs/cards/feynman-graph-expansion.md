# Statement card: the zero-dimensional Feynman graph expansion (FT1)

| | |
|---|---|
| Result | on `main`: `Lightlike.FieldTheory.integral_homogPoly_pow_graphs` (LL-0323), with LL-0319 and LL-0320 for the order-g² check; the milestone FT1 (v2.0) |
| Files | `Lightlike/FieldTheory/Gaussian/FeynmanGraphs.lean` |
| Source | M. Borinsky, *Graphs in perturbation theory*, arXiv:1807.02046, Proposition 2.2.2 and Corollary 2.3.1 (cited at the Abstract); the Lean docstring follows Polyak, Proposition 2.17, eq. (19) |
| Card written | 2 Dec 2026, from the arXiv PDF of Borinsky (text extracted; Proposition 2.3.1 and Corollary 2.3.1 read) and the Lean file (read) |

## 1. The source, word for word

Borinsky, Proposition 2.3.1: "For every G ∈ G^lab_{m,k}, |Orb_{P_{m,k}}(G)| / (m!k!) = 1/|Aut G|, where Aut G is the set of all
automorphisms of the graph G." Corollary 2.3.1 rewrites the enumeration identity of Proposition 2.2.2 as a sum over
unlabelled graphs Γ, each weighted by 1/|Aut Γ|.

## 2. The Lean statement on `main`, verbatim

```lean
theorem integral_homogPoly_pow_graphs {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSym : S.IsSymm) (hd : 0 < d)
    {c : (Fin d → ι) → ℝ} (hc : ∀ (j : Fin d → ι) (τ : Equiv.Perm (Fin d)), c (j ∘ τ) = c j) (m : ℕ)
    [Fintype (Quotient (orbitRel (legPerm m d) (LegPairing m d)))] :
    (∫ x, (homogPoly c x / d.factorial) ^ m ∂(ProbabilityTheory.multivariateGaussian 0 S)) / m.factorial =
      ∑ Γ : Quotient (orbitRel (legPerm m d) (LegPairing m d)),
        graphWeight S hSym c Γ.out / Nat.card (stabilizer (legPerm m d) Γ.out)
```

## 3. Dictionary and differences

| Source | Lean | Remark |
|---|---|---|
| the formal expansion of ∫ e^{−x²/2 − g x⁴/4!} | the coefficient of g^m, ±E[(V/4!)^m]/m!, for every m | The library states the identity order by order, for any homogeneous potential and covariance S; the formal series is the sum of these coefficients with the sign (−1)^m. |
| 1/\|Aut Γ\| | 1/`Nat.card (stabilizer …)` | The stabilizer of a leg pairing under S_d ≀ S_m is Aut Γ (orbit-stabilizer, as in Proposition 2.3.1). |

The comparison of the 35/384 check with the source is on `main` (LL-0319, LL-0320).

## 4. Conjecture check

Not a conjecture: a published theorem (Borinsky, Corollary 2.3.1), and proven here.
