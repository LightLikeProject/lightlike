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
| the formal expansion of ∫ e^{−x²/2 − g x⁴/4!} | `quartic_expansion_eq_graphs` (`FieldTheory/Gaussian/FeynmanSeries.lean`): one identity of formal power series in g, the series with coefficients (−1)^m/m! ∫ e^{−x²/2}(x⁴/4!)^m dx equals √(2π) times the graph series; in general `gaussianSeries_eq_graphSeries` (any homogeneous potential and covariance S, the expectation E_S in place of ∫ dx) | Order by order this is `integral_homogPoly_pow_graphs`. The factor √(2π) is the normalisation of ∫ e^{−x²/2} dx; Borinsky's (3.1.4) and Definition 3.1.1 are normalised without it (√a in place of √(2πa)). |
| Corollary 2.3.1 and its vacuum form (3.1.4), a = 1, λ₄ = −g, λ_d = 0 otherwise | the coefficient of g^m of `graphSeries`, (−1)^m Σ_Γ W(Γ)/\|Aut Γ\| with W(Γ) = 1 for S = 1, c = 1 | Same graphs (vacuum, all vertices quartic), same weights; the sign (−1)^m is λ₄^m = (−g)^m. |
| 1/\|Aut Γ\| | 1/`Nat.card (stabilizer …)` | Proposition 2.3.1 is orbit-stabilizer for the group P_{m,k} (order m!k!) permuting all half-edge and vertex labels of a labelled graph; the library uses the vertex-preserving leg permutations S_d ≀ S_m acting on the pairings of a fixed set of legs. Both stabilizers are Aut Γ, so the factor 1/\|Aut Γ\| is the same. |
| Definition 3.1.1, F[S](ħ) = √a Σ (aħ)^n (2n−1)!! [x^{2n}] e^{V/ħ} | `formalIntegral` (`FieldTheory/ZeroDim/FormalIntegral.lean`) | Same formula; the order-ħ² value 35/384 (Borinsky (3.1.8)) is `formalIntegral_quartic_two`, and a wrong symmetry factor fails (`formalIntegral_quartic_two_ne_wrong_sunset`). |

Review (r1): Borinsky, arXiv:1807.02046v1, read from the arXiv PDF (text extracted): Proposition 2.2.2 (eq. (2.2.2)), Proposition 2.3.1 (eq. (2.3.2)), Corollary 2.3.1 (eq. (2.3.3)), Definition 3.1.1 (eq. (3.1.2)) and the vacuum specialisation (3.1.3)–(3.1.4). The expansion and the symmetry factors of the library match the source, with the differences in the rows above (normalisation √(2π), the acting group).

The comparison of the 35/384 check with the source is on `main` (LL-0319, LL-0320).

## 4. Conjecture check

Not a conjecture: a published theorem (Borinsky, Corollary 2.3.1), and proven here.
