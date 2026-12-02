# Statement card: Peter–Weyl, Hilbert sum form (LL-0284)

| | |
|---|---|
| Result | `Lightlike.HarmonicAnalysis.peterWeyl_isHilbertSum`, entry LL-0284 (area HarmonicAnalysis, milestone HA5 item m3 together with LL-0454) |
| File | `Lightlike/HarmonicAnalysis/PeterWeylIsotypic.lean`, line 114 |
| Source read for this card | T. Tao, *The Peter-Weyl theorem, and non-abelian Fourier analysis on compact groups*, blog post of 23 January 2011, https://terrytao.wordpress.com/2011/01/23/the-peter-weyl-theorem-and-non-abelian-fourier-analysis-on-compact-groups/ , introduction, Theorem 1, and §1, Propositions 6 and 7 — an open-access statement of the result; the catalogue's citation (Bröcker–tom Dieck 1985, chapter "Representative Functions") is a book and was not read for this card |
| Card written | 2 Dec 2026, from the text of the post (the introduction and the first part of §1, through Proposition 7, read verbatim) and the Lean files named below (statements and definitions read, not the proofs) |

## 1. The source, word for word

(Introduction.) "Throughout this post, all topological groups are assumed to be Hausdorff." and "we equip G with its normalised Haar measure μ".

> **Theorem 1 (Peter-Weyl theorem).** Let G be a compact group. Then the regular representation τ: G → U(L²(G)) is isomorphic to the direct sum of irreducible representations. In fact, one has τ ≡ ⊕_{ξ ∈ Ĝ} ρ_ξ^{⊕ dim(V_ξ)}, where (ρ_ξ)_{ξ ∈ Ĝ} is an enumeration of the irreducible finite-dimensional unitary representations [of G, up to isomorphism].

(§1.) Proposition 7: "L²(G) = ⊕_{ξ ∈ Ĝ} L²(G)_ξ", with Proposition 6 identifying each L²(G)_ξ with ρ_ξ^{dim(V_ξ)}.

(The bracketed words are a paraphrase of the post's surrounding sentence, not a quote.)

## 2. The Lean statement, verbatim

```lean
theorem peterWeyl_isHilbertSum :
    IsHilbertSum ℂ (fun π : IrrClass G => isotypic μ π) fun π => (isotypic μ π).subtypeₗᵢ
```

in `namespace Lightlike.HarmonicAnalysis`, with the section variables `{G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]` (lines 26 and 95 of the file; the last one is in force at line 114). The definitions it uses:

```lean
abbrev IrrClass := Quotient (irrSetoid G)                     -- PeterWeylBasis.lean, line 43
def isotypic (π : IrrClass G) : Submodule ℂ (Lp ℂ 2 μ) :=     -- PeterWeylIsotypic.lean, line 31
  Submodule.span ℂ (Set.range fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
    coeffFamily μ ⟨π, ij⟩)
```

with `IrrRep G` an irreducible continuous finite-dimensional unitary matrix representation on a finite index type, `irrSetoid` unitary equivalence, and `coeffFamily μ ⟨π, (i, j)⟩ = √(dim π) · π_{ij}` in `L²(G, μ)` (`PeterWeylBasis.lean`, line 57).

## 3. Dictionary

| Lean | Meaning | Tao |
|---|---|---|
| `G`, the instances | a compact Hausdorff topological group | "a compact group", Hausdorff by the standing assumption |
| `μ`, `[μ.IsHaarMeasure] [IsProbabilityMeasure μ]` | the normalised Haar measure | "its normalised Haar measure μ" |
| `IrrClass G` | unitary-equivalence classes of irreducible continuous finite-dimensional unitary representations | Ĝ |
| `isotypic μ π` | the span of the matrix coefficients of `π` in `L²(G, μ)`, of dimension `(dim π)²` | L²(G)_ξ ≅ ρ_ξ^{dim V_ξ} (Proposition 6) |
| `IsHilbertSum` | the `isotypic μ π` are mutually orthogonal closed subspaces whose sum is dense | L²(G) = ⊕_ξ L²(G)_ξ (Proposition 7) |

## 4. Differences from the source

1. **Subspaces, not the action** (kind: representation). Tao's Theorem 1 is an isomorphism of representations, τ ≡ ⊕ ρ_ξ^{dim V_ξ}; its Proposition 7 is the orthogonal decomposition of the space. The Lean theorem is the decomposition of the space into the isotypic components; that each component carries `dim π` copies of `π` under the left regular action is not part of this declaration (the isotypic components and their identification with Hilbert–Schmidt operators are in `PeterWeylHilbertSchmidt.lean`, `exists_isotypic_isometry`, and the left-invariance in `PeterWeylEquivariant.lean`).
2. **Normalised Haar measure** (no difference). Lean assumes `IsProbabilityMeasure μ`, Tao the normalised Haar measure. For an arbitrary Haar measure the decomposition holds after rescaling; the catalogue's LL-0454 (`peterWeyl_isHilbertSum_haar`) is a separate form that this card does not cover.
3. **Representations as matrices** (kind: representation). Lean's irreducible representations are unitary matrix representations on `ℂ^ι` for a finite type `ι`, and `Ĝ` is their quotient by unitary equivalence; Tao's are finite-dimensional unitary representations on abstract spaces V_ξ. Every finite-dimensional unitary representation is unitarily a matrix representation after a choice of orthonormal basis.
4. **Source type** (kind: citation). The source read here is a blog post (lecture notes) by a research mathematician, not the catalogue's textbook; the catalogue's citation is unchanged.

## 5. Why each hypothesis is needed

- **Compact.** For non-compact groups the regular representation has no discrete decomposition in general (the SL(2,ℝ) Plancherel formula has a continuous part).
- **Hausdorff.** The irreducible unitary representations separate the points of a compact Hausdorff group; without T2 the quotient by the closure of the identity is what is decomposed.
- **Haar, probability.** The matrix coefficients are orthogonal with the norms `1/dim π` (Schur orthogonality) for the normalised Haar measure; `coeffFamily` multiplies by `√(dim π)` to make them orthonormal.
