# Statement card: the Raychaudhuri identity and geodesic focusing (LL-0190)

| | |
|---|---|
| Result | `Lightlike.raychaudhuri_manifold`, `Lightlike.raychaudhuri_leviCivita`, `Lightlike.raychaudhuri_focusing_manifold_at`, `Lightlike.raychaudhuri_focusing_manifold`; entry LL-0190 (area Spacetime, milestone GE3 item m1) |
| File | `Lightlike/Spacetime/RaychaudhuriManifold.lean`, lines 379, 463, 477, 540 |
| Source | S. Kar and S. SenGupta, *The Raychaudhuri equations: a brief review*, Pramana 69 (2007) 49, arXiv:gr-qc/0611123, §C "The equations and the focusing theorem", eq. (12) (p. 10) and eq. (16) (p. 12) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §C from its first paragraph to the paragraph after eq. (16)) and the Lean file named above (statements read, not the proofs) |

## 1. The source, word for word

(§C, p. 10.)

> We now turn towards writing down the evolution equations for the expansion, shear and rotation along the flow representing a timelike geodesic congruence. A fact worth mentioning here is that, these evolution equations (and their generalisations) are essentially geometric statements and are independent of any reference to the Einstein field equations.

> The modern (textbook) way to derive these equations (see [15]) is as follows. Consider the quantity v^c ∇_c B_ab (where B_ab = ∇_b v_a). Evaluate this as an identity and then split it into its trace, antisymmetric and symmetric traceless parts. The equations that emerge are the ones given below (for n ≡ the dimension of spacetime = 4).

> dΘ/dλ + (1/3)Θ² + σ² − ω² = −R_ab v^a v^b (12)

with "σ² = σ_ab σ^ab, ω² = ω_ab ω^ab". (p. 11-12.)

> Using the well-known Sturm comparison theorems in the theory of differential equations one can show that convergence occurs if: R_ab v^a v^b + σ² − ω² ≥ 0 (16). Thus, rotation defies convergence, while shear assists it. […] The criterion for convergence then becomes particularly simple for such hypersurface orthogonal congruences (zero rotation): R_ab v^a v^b ≥ 0. This leads to geodesic focusing.

## 2. The Lean statements, verbatim

```lean
theorem raychaudhuri_manifold [LocallySmoothConnection cov] (h : cov.IsLeviCivita g)
    {V : Π p : M, TangentSpace 𝓘(ℝ, Fin n → ℝ) p}
    (hV : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun q : M => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) M)))
    {x : M} (hgeo : ∀ᶠ q in 𝓝 x, cov V q (V q) = 0) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (expansionM cov V) x (V x) =
      -LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x)
          ((cov V x).comp (cov V x) : TangentSpace 𝓘(ℝ, Fin n → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x) -
        cov.ricciAt x (V x) (V x)

theorem raychaudhuri_focusing_manifold_at (gL : LorentzianMetric 𝓘(ℝ, Fin n → ℝ) M n) [LocallySmoothConnection cov]
    (h : cov.IsLeviCivita gL.toNondegMetric) {V : Π p : M, TangentSpace 𝓘(ℝ, Fin n → ℝ) p}
    (hV : …) {x : M} (hgeo : ∀ᶠ q in 𝓝 x, cov V q (V q) = 0) (hnorm : ∀ᶠ q in 𝓝 x, gL.g q (V q) (V q) = -1)
    (hn : 1 < n)
    (hrot : ∀ u w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x, gL.g x (cov V x u) w = gL.g x (cov V x w) u)
    (hR : 0 ≤ cov.ricciAt x (V x) (V x)) :
    expansionDeriv cov V x ≤ -(expansionM cov V x) ^ 2 / (n - 1)

theorem raychaudhuri_focusing_manifold (gL : LorentzianMetric 𝓘(ℝ, Fin n → ℝ) M n) [LocallySmoothConnection cov]
    (h : cov.IsLeviCivita gL.toNondegMetric) {V : …} (hV : …) (hn : 1 < n) {γ : ℝ → M} {L : ℝ}
    (hγ : ∀ s ∈ Ico 0 L, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ s))))
    (hgeo : …) (hnorm : …) (hrot : …) (hR : ∀ s ∈ Ico 0 L, 0 ≤ cov.ricciAt (γ s) (V (γ s)) (V (γ s)))
    (h0 : expansionM cov V (γ 0) < 0) : L ≤ (n - 1) / |expansionM cov V (γ 0)|
```

(`…` stands for hypotheses written out in full in the file, each the pointwise or along-`γ` version of the one in `raychaudhuri_focusing_manifold_at`.) `raychaudhuri_leviCivita` is `raychaudhuri_manifold` for the Levi-Civita connection `leviCivita g`.

## 3. Dictionary

| Lean | Meaning | Kar–SenGupta |
|---|---|---|
| `V`, `hgeo` | a smooth vector field, geodesic near `x`: `∇_V V = 0` | the tangent v^a of the geodesic congruence |
| `expansionM cov V` | the divergence `tr(∇V)` | Θ |
| `mfderiv … (expansionM cov V) x (V x)`, `expansionDeriv` | the derivative of the expansion along `V` | dΘ/dλ |
| `tr((∇V)∘(∇V))` | the trace of the square of `B = ∇V` | (1/3)Θ² + σ² − ω² (for n = 4 and unit timelike v) |
| `cov.ricciAt x (V x) (V x)` | `Ric(V, V)` | R_ab v^a v^b |
| `hnorm` | `g(V, V) = −1` | the timelike geodesic congruence, normalised |
| `hrot` | `g(∇_u V, w) = g(∇_w V, u)`: `B` symmetric | ω = 0 (hypersurface orthogonal) |
| `hR` | `Ric(V, V) ≥ 0` | the timelike convergence condition R_ab v^a v^b ≥ 0 |
| conclusion of `…_at` | `dΘ/dλ ≤ −Θ²/(n − 1)` | the inequality behind convergence |
| conclusion of `raychaudhuri_focusing_manifold` | along an integral curve with `Θ(0) < 0`, the curve cannot be defined (with the hypotheses) beyond `λ = (n − 1)/|Θ(0)|` | "convergence occurs", "geodesic focusing" |

## 4. Differences from the source

1. **The identity without the decomposition** (kind: representation). (12) is written in terms of Θ, σ, ω for n = 4. Lean's identity is `dΘ/dλ = −tr(B²) − Ric(V, V)` in every dimension, for any connection that is Levi-Civita for a non-degenerate metric `g`, without the split of `B` into trace, shear and rotation. For a unit timelike geodesic field, `tr(B²) = Θ²/(n − 1) + σ² − ω²` is the decomposition that turns one into the other; it is not a Lean theorem in this file.
2. **Any signature for the identity** (kind: stronger). `raychaudhuri_manifold` holds for any non-degenerate `g` (no Lorentzian signature, no normalisation of `V`); the source restricts to timelike congruences in four dimensions.
3. **Rotation-free focusing only** (kind: scope). Lean's focusing theorems assume zero rotation (`hrot`) and `Ric(V, V) ≥ 0`, which is the source's "particularly simple" case; the general criterion (16) with σ² − ω² is not stated. The conclusion is the comparison bound `dΘ/dλ ≤ −Θ²/(n − 1)` and the finite-parameter bound `L ≤ (n − 1)/|Θ(0)|`, the standard quantitative form of "convergence occurs"; the source argues through the Sturm comparison theorem for (15), Lean through the Riccati inequality directly.
4. **Dimension** (kind: stronger). Lean: every `n > 1`; source: n = 4 (with the 1/3 = 1/(n − 1) of (12)).
5. **Reading caveat.** The text was read from a PDF text extraction; the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`h` (Levi-Civita).** The identity uses the symmetry of the Levi-Civita connection (no torsion) to commute derivatives.
- **`hgeo`.** For a non-geodesic field the identity has the extra term `div(∇_V V)`.
- **`hnorm`, `hrot`, `hR`, `hn`.** For the inequality `tr(B²) ≥ Θ²/(n − 1)`: a symmetric `B` (no rotation) orthogonal to a unit timelike `V` is a symmetric operator on an (n − 1)-dimensional spacelike space, and Cauchy–Schwarz gives the bound; `Ric(V, V) ≥ 0` then gives the Riccati inequality. With rotation, ω² enters with the opposite sign (16).
- **`h0`.** Focusing needs an initially converging congruence.
