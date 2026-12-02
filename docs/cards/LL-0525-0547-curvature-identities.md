# Statement card: the curvature identities on manifolds with corners (LL-0525, LL-0526, LL-0547)

| | |
|---|---|
| Results | `Lightlike.bianchi_first_provedW`, `riemannLowerAt_pair_symmW`, `ricciAt_symm_provedW` (LL-0525); `bianchi_second_provedW` (LL-0526); `einstein_divergence_free_any`, `einstein_divergence_free_trans` (LL-0547); milestone GE11 items m1-m4 |
| Files | `Lightlike/Spacetime/Corners/CurvatureSymmetries.lean`, lines 138, 285, 393; `Lightlike/Spacetime/Corners/BianchiSecond.lean`, line 182; `Lightlike/Spacetime/Corners/RicciTransport.lean`, line 360 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity* (1997), arXiv:gr-qc/9712019, §3, eqs. (3.78)-(3.81) (p. 79), (3.86)-(3.96) (pp. 80-81) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §3 from eq. (3.77) to the paragraph after eq. (3.96)) and the Lean files named above (statements read, not the proofs) |

## 1. The source, word for word

(§3, p. 79, derived in Riemann normal coordinates for the Christoffel connection.)

> it is antisymmetric in its first two indices, R_ρσμν = −R_σρμν, (3.78) and it is invariant under interchange of the first pair of indices with the second: R_ρσμν = R_μνρσ. (3.79) With a little more work, which we leave to your imagination, we can see that the sum of cyclic permutations of the last three indices vanishes: R_ρσμν + R_ρμνσ + R_ρνσμ = 0. (3.80) This last property is equivalent to the vanishing of the antisymmetric part of the last three indices: R_ρ[σμν] = 0. (3.81) All of these properties have been derived in a special coordinate system, but they are all tensor equations; therefore they will be true in any coordinates.

(p. 81.)

> ∇_[λ R_ρσ]μν = 0. (3.88) This is known as the Bianchi identity. (Notice that for a general connection there would be additional terms involving the torsion tensor.)

> The Ricci tensor associated with the Christoffel connection is symmetric, R_μν = R_νμ, (3.91) as a consequence of the various symmetries of the Riemann tensor.

> If we define the Einstein tensor as G_μν = R_μν − ½ R g_μν, (3.95) then we see that the twice-contracted Bianchi identity (3.94) is equivalent to ∇^μ G_μν = 0. (3.96)

## 2. The Lean statements

```lean
theorem bianchi_first_provedW (hT : cov.torsion = 0) (x : M) (X₀ Y₀ Z₀ : TangentSpace I x) :
    cov.curvatureAt x X₀ Y₀ Z₀ + cov.curvatureAt x Y₀ Z₀ X₀ + cov.curvatureAt x Z₀ X₀ Y₀ = 0

theorem riemannLowerAt_pair_symmW (hT : cov.torsion = 0) (hC : cov.IsMetricCompatible g) (x : M)
    (X Y Z W : TangentSpace I x) :
    cov.riemannLowerAt g x X Y Z W = cov.riemannLowerAt g x Z W X Y

theorem ricciAt_symm_provedW (hT : cov.torsion = 0) (hC : cov.IsMetricCompatible g) (x : M)
    (Y Z : TangentSpace I x) : cov.ricciAt x Y Z = cov.ricciAt x Z Y

theorem bianchi_second_provedW (hT : cov.torsion = 0) (x : M) (X₀ Y₀ Z₀ W₀ : TangentSpace I x) :
    cov.covDerivCurvatureAt x X₀ Y₀ Z₀ W₀ + cov.covDerivCurvatureAt x Y₀ Z₀ X₀ W₀ +
      cov.covDerivCurvatureAt x Z₀ X₀ Y₀ W₀ = 0

theorem einstein_divergence_free_any (g : NondegMetric I M) (h : cov.IsLeviCivita g) (x : M) (w : TangentSpace I x) :
    cov.divBilinAt g (cov.einsteinField g) x w = 0
```

with the section variables `{E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]`, a model with corners `I` on `E`, a manifold `M` with `[IsManifold I 2 M]` (no Hausdorff hypothesis), `cov : Connection I M` with `[LocallySmoothConnectionW cov]`, and `g` a non-degenerate metric of any signature.

## 3. Dictionary

| Lean | Carroll |
|---|---|
| `curvatureAt x X Y Z = R(X, Y)Z` | R^ρ_σμν with R(∂_μ, ∂_ν)∂_σ = R^ρ_σμν ∂_ρ |
| `riemannLowerAt g x X Y Z W = g(R(X, Y)Z, W)` | R_ρσμν with the first index lowered |
| `ricciAt x Y Z = tr(X ↦ R(X, Y)Z)` | R_μν = R^λ_μλν (3.90), with the arguments in the opposite order (immaterial once it is symmetric) |
| `covDerivCurvatureAt x X Y Z W = (∇_X R)(Y, Z)W` | ∇_λ R^ρ_σμν |
| `divBilinAt g (einsteinField g)` | ∇^μ G_μν |
| `hT`, `hC`, `IsLeviCivita` | the Christoffel connection (torsion free and metric compatible) |

## 4. Differences from the source

1. **Generality** (kind: stronger; nothing to approve). Carroll derives the identities for the Christoffel connection of a (pseudo-)Riemannian metric, in Riemann normal coordinates. Lean states them on any C² manifold modelled with corners on a finite-dimensional real normed space, without a Hausdorff hypothesis, for any signature; the first and second Bianchi identities for any torsion-free connection (no metric), the pair and Ricci symmetries for a torsion-free metric-compatible one.
2. **The form of the second Bianchi identity** (kind: representation). Carroll's (3.88) is cyclic in the derivative index and the first pair of R_ρσμν; Lean's is cyclic in the derivative and the two-form arguments of R(Y, Z)W, i.e. in the derivative and the last pair. For the Christoffel connection the two forms are equivalent through the pair symmetry (3.79); Lean's form is the one that holds for a general torsion-free connection.
3. **Citation of LL-0525** (kind: citation; not fixed here). LL-0525 cites eq. (3.91), which is the symmetry of the Ricci tensor (one of its three statements); the first Bianchi identity is (3.80)-(3.81) and the pair symmetry (3.79), on p. 79. The catalogue is not changed by this card.
4. **Pointwise statements at a point `x`** (no difference). Carroll's identities are tensor identities at every point; Lean states them pointwise for tangent vectors at `x`, the fields being extended smoothly near `x`.
5. **Reading caveat.** The text was read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **`hT : cov.torsion = 0`.** With torsion both Bianchi identities have additional torsion terms (Carroll's remark after (3.88)).
- **`hC` (metric compatible) for the pair and Ricci symmetries.** For a general torsion-free connection `g(R(X, Y)Z, W)` need not be antisymmetric in `Z, W`, and the pair symmetry and the symmetry of the Ricci tensor fail.
- **`IsLeviCivita` for the Einstein tensor.** The twice-contracted Bianchi identity (3.94) uses metric compatibility to move `g` through `∇`.
- **`[IsManifold I 2 M]`.** The curvature involves second derivatives of the metric.
