# Statement card: the curvature of a Levi-Civita connection is the coordinate curvature in every chart (LL-0411)

| | |
|---|---|
| Result | `Lightlike.riemann_coord_compW`, `Lightlike.ricciAt_coordW`, `Lightlike.scalarCurvatureAt_coordW`, entry LL-0411 (area Spacetime, milestone GE1 item m1) |
| File | `Lightlike/Spacetime/Corners/ChartAgreement.lean`, lines 266, 368 and 425; the intrinsic curvature in `Lightlike/Spacetime/Connection.lean`, lines 77–99; the coordinate curvature in `Lightlike/Spacetime/CurvatureWithin.lean`, lines 38–56 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019 (1997), §3: eq. (3.21) (p. 60), eqs. (3.67) and (3.71) (pp. 76–77), eqs. (3.90)–(3.92) (p. 81) |
| Card written | 2 Dec 2026, from the arXiv PDF: a text extraction of pp. 60, 75–77 and 81, with (3.21) and (3.67) checked on the rendered pages. The Lean files named above were read (statements and definitions, not the proofs) |

## 1. The source, word for word

(p. 60) The Christoffel connection:

> Γ^σ_μν = ½ g^σρ (∂_μ g_νρ + ∂_ν g_ρμ − ∂_ρ g_μν) . (3.21)

(p. 75–76) From the commutator of covariant derivatives: "We write [∇_μ, ∇_ν]V^ρ = R^ρ_σμν V^σ − T_μν^λ ∇_λ V^ρ, (3.66) where the Riemann tensor is identified as"

> R^ρ_σμν = ∂_μ Γ^ρ_νσ − ∂_ν Γ^ρ_μσ + Γ^ρ_μλ Γ^λ_νσ − Γ^ρ_νλ Γ^λ_μσ . (3.67)

followed by: "Of course we have not demonstrated that (3.67) is actually the same tensor that appeared in (3.63), but in fact it's true (see Wald for a believable if tortuous demonstration)."

(p. 77) "thinking of the Riemann tensor as a map from three vector fields to a fourth one, we have"

> R(X, Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z . (3.71)

"Note that the two vectors X and Y in (3.71) correspond to the two antisymmetric indices in the component form of the Riemann tensor. The last term in (3.71) … vanishes when X and Y are taken to be the coordinate basis vector fields."

(p. 81) "we can form a contraction known as the Ricci tensor: R_μν = R^λ_μλν . (3.90)" … "The Ricci tensor associated with the Christoffel connection is symmetric, R_μν = R_νμ , (3.91)" … "we can take a further contraction to form the Ricci scalar: R = R^μ_μ = g^μν R_μν . (3.92)"

## 2. The Lean statement, verbatim

```lean
theorem riemann_coord_compW (g : NondegMetric I M) (h : cov.IsLeviCivita g)
    {y : Fin n → ℝ} (hy : y ∈ (extChartAt I x₀).target) (μ ν σ ρ : Fin n) :
    (hvW x₀ ((extChartAt I x₀).symm y)
      (cov.curvatureAt ((extChartAt I x₀).symm y)
        (coordFieldW (I := I) x₀ μ ((extChartAt I x₀).symm y))
        (coordFieldW (I := I) x₀ ν ((extChartAt I x₀).symm y))
        (coordFieldW (I := I) x₀ σ ((extChartAt I x₀).symm y)))) ρ =
      riemannW (range I) (g.coordMetricW x₀) ρ σ μ ν y

theorem ricciAt_coordW (g : NondegMetric I M) (h : cov.IsLeviCivita g)
    {y : Fin n → ℝ} (hy : y ∈ (extChartAt I x₀).target) (ν ζ : Fin n) :
    cov.ricciAt ((extChartAt I x₀).symm y)
      (coordFieldW (I := I) x₀ ν ((extChartAt I x₀).symm y))
      (coordFieldW (I := I) x₀ ζ ((extChartAt I x₀).symm y)) = ricciW (range I) (g.coordMetricW x₀) ζ ν y

theorem scalarCurvatureAt_coordW (g : NondegMetric I M) (h : cov.IsLeviCivita g)
    {y : Fin n → ℝ} (hy : y ∈ (extChartAt I x₀).target) :
    cov.scalarCurvatureAt g ((extChartAt I x₀).symm y) =
      scalarCurvatureW (range I) (g.coordMetricW x₀) y
```

in `namespace Lightlike`, under

```lean
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 2 M]
variable (cov : Connection I M) [LocallySmoothConnectionW cov] (x₀ : M)
```

with the intrinsic curvature (`Connection.lean`)

```lean
def curvatureAt (x : M) (X₀ Y₀ Z₀ : TangentSpace I x) : TangentSpace I x :=
  let X := extend E X₀; let Y := extend E Y₀; let Z := extend E Z₀
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)
def ricciAt (x : M) (Y₀ Z₀ : TangentSpace I x) : ℝ :=          -- Ric(Y, Z) = tr (X ↦ R(X, Y) Z)
  let b := Module.finBasis ℝ E
  ∑ i, b.coord i (cov.curvatureAt x (b i : TangentSpace I x) Y₀ Z₀)
def scalarCurvatureAt (g : NondegMetric I M) (x : M) : ℝ :=     -- g^{ij} Ric_ij in a basis
  let b := Module.finBasis ℝ E
  let G : Matrix _ _ ℝ := Matrix.of fun i j => g.g x (b i : TangentSpace I x) (b j : TangentSpace I x)
  ∑ i, ∑ j, G⁻¹ i j * cov.ricciAt x (b i : TangentSpace I x) (b j : TangentSpace I x)
def IsLeviCivita (g : NondegMetric I M) : Prop := cov.torsion = 0 ∧ cov.IsMetricCompatible g
```

and the coordinate curvature (`CurvatureWithin.lean`; `pdW S k f x` is the partial derivative within `S`)

```lean
def christoffelW S g i j k x := (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (pdW S j (fun y => g y l k) x + pdW S k (fun y => g y l j) x - pdW S l (fun y => g y j k) x)
def riemannW S g ρ σ μ ν x := pdW S μ (christoffelW S g ρ ν σ) x - pdW S ν (christoffelW S g ρ μ σ) x +
    ∑ l, (christoffelW S g ρ μ l x * christoffelW S g l ν σ x - christoffelW S g ρ ν l x * christoffelW S g l μ σ x)
def ricciW S g σ ν x := ∑ ρ, riemannW S g ρ σ ρ ν x
def scalarCurvatureW S g x := ∑ σ, ∑ ν, (g x)⁻¹ σ ν * ricciW S g σ ν x
```

`g.coordMetricW x₀ y` is the matrix `g(∂ᵢ, ∂ⱼ)` at `φ⁻¹ y` (`Corners/Curvature.lean`, line 64), `coordFieldW x₀ i` the coordinate field `∂ᵢ` of the chart at `x₀`, and `hvW x₀ p` the components of a tangent vector at `p` in that chart.

## 3. Dictionary

| Lean | Meaning | Carroll |
|---|---|---|
| `curvatureAt x X Y Z` | `∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z`, with extensions of the vectors to fields | (3.71), term for term |
| `christoffelW … i j k` | `Γ^i_jk = ½ g^il (∂_j g_lk + ∂_k g_lj − ∂_l g_jk)` | (3.21), with σ, μ, ν, ρ = i, j, k, l |
| `riemannW … ρ σ μ ν` | `∂_μ Γ^ρ_νσ − ∂_ν Γ^ρ_μσ + Γ^ρ_μl Γ^l_νσ − Γ^ρ_νl Γ^l_μσ` | (3.67), term for term |
| `riemann_coord_compW` | the `ρ`-component of `R(∂_μ, ∂_ν)∂_σ` is `R^ρ_σμν` | (3.71) with X, Y = ∂_μ, ∂_ν (the antisymmetric pair) and Z = ∂_σ, read in components as (3.67) |
| `ricciAt Y Z = tr (X ↦ R(X, Y)Z)` | on coordinate fields, `Ric(∂_ν, ∂_ζ) = Σ_λ R^λ_ζλν` | (3.90): `R_ζν = R^λ_ζλν` |
| `ricciW … σ ν = Σ_ρ riemannW ρ σ ρ ν` | `R_σν = R^ρ_σρν` | (3.90) |
| `ricciAt_coordW` | `Ric(∂_ν, ∂_ζ) = R_ζν` | (3.90); the swapped index order is that of the trace, and by (3.91) `R_ζν = R_νζ` |
| `scalarCurvatureW = Σ g^σν R_σν` | the Ricci scalar | (3.92) |
| `IsLeviCivita g` | torsion-free and metric compatible | "the Christoffel connection" (torsion-free and metric compatible, from which (3.21) is derived on p. 60) |
| `NondegMetric I M` | a symmetric nondegenerate metric, any signature | Carroll's metric g_μν |

## 4. Differences from the source

1. **Definition against theorem** (kind: representation). Carroll identifies the coordinate formula (3.67) as the Riemann tensor, gives the intrinsic form (3.71) as a second description, and says that he has "not demonstrated" that they are the same tensor (p. 76, pointing to Wald). Lean takes the intrinsic forms (`curvatureAt`, `ricciAt`, `scalarCurvatureAt`) as definitions and proves that in every chart they equal the coordinate formulas (3.67), (3.90), (3.92) built from (3.21). The theorem is the step Carroll leaves to Wald.
2. **Charts and boundary** (kind: scope; stronger). Lean holds for any model with corners `I` (manifolds with boundary included), with derivatives within `range I` (`pdW (range I)`), at every point of the chart target. Carroll works on a manifold without boundary. The boundaryless version on `Fin n → ℝ` is `riemann_coord_comp`, `ricciAt_coord` and `scalarCurvatureAt_coord` (LL-0412).
3. **Smoothness hypotheses** (kind: added hypothesis, technical). Lean assumes `[IsManifold I ∞ M]`, `[IsManifold I 2 M]` and `[LocallySmoothConnectionW cov]` (∇ maps locally smooth fields to locally smooth sections). Carroll assumes smoothness throughout, so this names a standing assumption rather than narrowing the result. The module docstring records `[IsManifold I 2 M]` as an addition over the tasks T-GE1-P5 and T-GE1-P6.
4. **Signature** (no difference; the docstring is narrower than the statement). `NondegMetric` allows any signature, as Carroll's formulas do. The module docstring of `ChartAgreement.lean` says "a Lorentzian metric", which is narrower than what the statement proves.
5. **Catalogue location** (kind: citation; not fixed here). LL-0411 records Carroll eq. (3.91), check "Ricci". In Carroll, (3.91) is the symmetry `R_μν = R_νμ`. The Ricci tensor is defined in (3.90), the Riemann tensor in (3.67) and (3.71), and the scalar in (3.92). The entry's note says that (3.67) and (3.92) are not recorded as verified locations. The module docstring of `ChartAgreement.lean` still says the comparison with Carroll "is pending: the sources were not read at the cited locations". That predates the reading recorded in LL-0411 and this card. Neither file is changed by this card.
6. **Junk values** (kind: none in the statement). `(g x)⁻¹` is Lean's matrix inverse, which is `0` for a singular matrix. `NondegMetric` makes `coordMetricW` invertible on the chart target, so the coordinate formulas use the true inverse there. Off the chart target the statements say nothing (`hy`).

## 5. Why each hypothesis is needed

- **`h : cov.IsLeviCivita g`.** The coordinate side is built from the Christoffel symbols (3.21) of `g`. For another connection the intrinsic curvature has the same form (3.67) with that connection's symbols, which differ from (3.21) (Carroll (3.65)–(3.66) for the torsion term). Uniqueness of the Levi-Civita connection is LL-0229 (GE1 p1).
- **`hy : y ∈ (extChartAt I x₀).target`.** The coordinate fields and `coordMetricW` describe the chart only on its target.
- **`[LocallySmoothConnectionW cov]` and `[IsManifold I 2 M]`.** Second derivatives of the coordinate metric enter (3.67) through ∂Γ, and the proof needs ∇ of smooth fields to be differentiable in the chart.
