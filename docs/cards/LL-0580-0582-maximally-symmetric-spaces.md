# Statement card: de Sitter, anti-de Sitter and hyperbolic space are maximally symmetric (LL-0580, LL-0581, LL-0582)

| | |
|---|---|
| Result | `Lightlike.isMaximallySymmetric_deSitterSpace` (LL-0580), `Lightlike.isMaximallySymmetric_poincareBall` (LL-0581), `Lightlike.isMaximallySymmetric_antiDeSitterSpace` (LL-0582), with `hasConstantCurvature_…` for each; milestone GE12 item m3 |
| File | `Lightlike/Spacetime/SpaceForms/DeSitterCurvature.lean`, line 32; `HyperbolicBall.lean`, line 465; `AntiDeSitterCurvature.lean`, line 42; the definitions in `Lightlike/Spacetime/ConstantCurvature.lean`, lines 33–46, and in `SpaceForms/DeSitter.lean`, `AntiDeSitter.lean`, `HyperbolicBall.lean` |
| Source | S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019 (1997): eq. (3.106) (p. 85), eq. (5.44) and the paragraph before it (pp. 140–141), eqs. (8.56)–(8.59) and the paragraph after them (pp. 227–228) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF at those pages, and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 85, about the two-sphere) "This is a reflection of the fact that the manifold is 'maximally symmetric,' a concept we will define more precisely later (although it means what you think it should). In any number of dimensions the curvature of a maximally symmetric space satisfies (for some constant a)

> R_ρσμν = a^{−2} (g_ρμ g_σν − g_ρν g_σμ) , (3.106)"

(pp. 140–141) "The rigorous definition is that a maximally symmetric space is one which possesses the largest possible number of Killing vectors, which on an n-dimensional manifold is n(n + 1)/2. We will not prove this statement, but it is easy to understand at an informal level." … "We therefore have n + n(n − 1)/2 = n(n + 1)/2 (5.44) independent Killing vectors. The same kind of counting argument applies to maximally symmetric spaces with curvature (such as spheres) or a non-Euclidean signature (such as Minkowski space), although the details are marginally different."

(pp. 227–228) After the vacuum-dominated Robertson–Walker solutions (8.56) (Λ < 0, a = √(−3/Λ) sin(√(−Λ/3) t)) and (8.57)–(8.59) (Λ > 0): "In fact the three solutions for Λ > 0 — (8.57), (8.58), and (8.59) — all represent the same spacetime, just in different coordinates. This spacetime, known as de Sitter space, is actually maximally symmetric as a spacetime. (See Hawking and Ellis for details.) The Λ < 0 solution (8.56) is also maximally symmetric, and is known as anti-de Sitter space."

Carroll does not treat hyperbolic space as a space of its own in these notes; the k = −1 spatial sections of §8 are its three-dimensional case.

## 2. The Lean statement, verbatim

```lean
def HasConstantCurvature (g : NondegMetric I M) (K : ℝ) : Prop :=
  ∀ (cov : Connection I M) [LocallySmoothConnectionW cov], cov.IsLeviCivita g →
    ∀ (x : M) (X Y Z : TangentSpace I x),
      cov.curvatureAt x X Y Z = K • (g.g x Y Z • X - g.g x X Z • Y)

def IsMaximallySymmetric (g : NondegMetric I M) (K : ℝ) : Prop :=
  HasConstantCurvature g K ∧
    ∃ Y : Fin (n * (n + 1) / 2) → Π p : M, TangentSpace I p,
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
          (fun q : M => (⟨q, Y i q⟩ : TangentBundle I M)) ∧
        ∀ p, IsKillingAt (leviCivita g) g (Y i) p) ∧
      LinearIndependent ℝ Y

theorem isMaximallySymmetric_deSitterSpace (hL : L ≠ 0) :
    IsMaximallySymmetric (deSitterSpaceMetric m L hL) (1 / L ^ 2)
theorem isMaximallySymmetric_antiDeSitterSpace (hL : L ≠ 0) :
    IsMaximallySymmetric (antiDeSitterSpaceMetric m L hL) (-1 / L ^ 2)
theorem isMaximallySymmetric_poincareBall : IsMaximallySymmetric (poincareBallMetric n) (-1)
```

with the spaces and metrics (`SpaceForms/`):

- `deSitterSpace m := ℝ × Sᵐ`. `deSitterSpaceMetric m L hL` is the pullback of the Minkowski form `η((a, x), (b, y)) = −ab + ⟪x, y⟫` of `ℝ × ℝ^{m+1}` along `ι(τ, ω) = (L sinh τ, L cosh τ ω)`, onto the quadric `η(x, x) = L²`.
- `antiDeSitterSpace m := Circle × ℝᵐ`. `antiDeSitterSpaceMetric m L hL` is the pullback of `B((a, x), (b, y)) = −⟪a, b⟫ + ⟪x, y⟫` on `ℂ × ℝᵐ` (signature (2, m)) along `ι(θ, y) = (√(L² + |y|²) θ, y)`, onto the quadric `B(x, x) = −L²`.
- `poincareBallMetric n` lives on the open unit ball of `ℝⁿ`. It is the pullback of the Minkowski form of `ℝ^{1,n}` along the map `x ↦ ((1 + |x|²)/(1 − |x|²), 2x/(1 − |x|²))` onto the upper sheet of `η(x, x) = −1`. Its coordinate components are `4δ/(1 − |x|²)²` (`poincareBallMetric_single`).

`IsKillingAt` is Killing's equation at a point (`LieMetric.lean`; card LL-0171). `n` is the dimension: `m + 1` for de Sitter and anti-de Sitter.

## 3. Dictionary

| Lean | Meaning | Carroll |
|---|---|---|
| `HasConstantCurvature g K` | `R(X, Y)Z = K (g(Y, Z)X − g(X, Z)Y)` for every Levi-Civita connection, everywhere | (3.106) with `K = a^{−2}`. In components, `R(∂_μ, ∂_ν)∂_σ = K(g_νσ ∂_μ − g_μσ ∂_ν)`, so `R_ρσμν = K(g_ρμ g_σν − g_ρν g_σμ)` |
| the second conjunct of `IsMaximallySymmetric` | `n(n+1)/2` smooth, linearly independent Killing fields | "the largest possible number of Killing vectors, … n(n + 1)/2" (p. 140), (5.44) |
| `deSitterSpace`, `K = 1/L²` | ℝ × Sᵐ, the quadric `η(x, x) = L²` | "de Sitter space" (p. 228), in Robertson–Walker coordinates (8.57)–(8.59) |
| `antiDeSitterSpace`, `K = −1/L²` | S¹ × ℝᵐ, the quadric `B(x, x) = −L²` | "anti-de Sitter space" (p. 228), the Λ < 0 solution (8.56) |
| `poincareBallMetric`, `K = −1` | the Poincaré ball model of Hⁿ | the k = −1 spatial sections of §8 (n = 3); no separate statement |

## 4. Differences from the source

1. **Definition of maximal symmetry** (kind: representation, and the definition is stronger). Carroll defines a maximally symmetric space by its Killing vectors alone ("the largest possible number", n(n+1)/2) and states (3.106) as a property of such spaces. He does not prove the link ("We will not prove this statement"). Lean's `IsMaximallySymmetric` asks for both: constant curvature in the form (3.106), and `n(n+1)/2` smooth, linearly independent Killing fields. The theorems prove both conjuncts for each space. Lean does not prove that `n(n+1)/2` is the maximum, nor the equivalence of the two halves.
2. **Linear independence** (kind: representation). Lean's independence is that of the fields as global sections, over ℝ. Carroll's count is informal ("independent Killing vectors").
3. **Model of each space** (kind: representation). Lean constructs each space as a whole manifold, the quadric with the induced metric. Carroll names de Sitter and anti-de Sitter through Robertson–Walker solutions in coordinates, (8.56)–(8.59), refers to Hawking and Ellis for the maximal symmetry, and gives no proof.
4. **Anti-de Sitter: the quadric, not its cover** (kind: scope; stated in the theorem's docstring and LL-0582's note). `antiDeSitterSpace` is `S¹ × ℝᵐ`, whose circle is timelike, so it has closed timelike curves. The universal cover `ℝ × ℝᵐ`, often meant by "anti-de Sitter space" in general relativity, is not constructed. Carroll's (8.56) is a Robertson–Walker coordinate patch and does not say which global space is meant.
5. **Hyperbolic space** (kind: no source statement). The milestone names Hⁿ, but Carroll's lecture notes state nothing for it beyond the k = −1 sections of §8. LL-0581 therefore has no source location that states its theorem.
6. **Catalogue location** (kind: citation; not fixed here). LL-0580 and LL-0581 record Carroll "eq. (8.1)", check "maximally symmetric". (8.1) is the Robertson–Walker metric ds² = −dt² + a²(t)γ_ij du^i du^j with a maximally symmetric spatial metric γ (p. 218). It does not state the theorem of either entry. The locations that do bear on them are (3.106), (5.44), and the paragraph after (8.59) on p. 228, which covers de Sitter and anti-de Sitter only. LL-0582 cites no source (`pending`), although the same p. 228 paragraph names anti-de Sitter space as maximally symmetric.
7. **Reading caveat.** Read from a PDF text extraction; the rendered pages were not compared for these equations.

## 5. Why each hypothesis is needed

- **`hL : L ≠ 0`** (de Sitter, anti-de Sitter). At `L = 0` the quadric degenerates (the light cone for de Sitter), the induced form is degenerate, and `1/L²` is Lean's junk value `0`.
- **"every locally smooth Levi-Civita connection"** in `HasConstantCurvature`. The curvature is that of the metric's connection. The quantifier makes the statement independent of which construction of the connection is used (uniqueness: LL-0229).
- **Smooth Killing fields** in `IsMaximallySymmetric`. Without smoothness, Killing's equation at each point would admit fields that are not vector fields of the manifold in Carroll's sense.
