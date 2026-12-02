# Statement card: the Feynman expansion of the moments of a homogeneous polynomial (LL-0322)

| | |
|---|---|
| Result | `Lightlike.FieldTheory.integral_homogPoly_pow` (LL-0322, area FieldTheory, used by FT1); the odd case is `integral_homogPoly_pow_of_odd` |
| Files | `Lightlike/FieldTheory/Gaussian/FeynmanExpansion.lean`, lines 71 and 80 |
| Source | M. Polyak, *Feynman diagrams for pedestrians and mathematicians*, arXiv:math/0406251, §2.6, eq. (18) (p. 7), with Theorem 2.8 (§2.3) (the docstring's citation) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (§2.1–2.3 and §2.6 to the end of the paragraph after (18) read) and the Lean file (statements and definitions read, not the proofs) |

## 1. The source, word for word

Polyak §2.6, for a cubic potential U(x) = U_{ijk} xⁱ xʲ xᵏ: "the coefficient of ℏ² is given by
(1/2!) Σ_{i,j,k} Σ_{i′,j′,k′} U_{ijk} U_{i′j′k′} ∂_i ∂_j ∂_k ∂_{i′} ∂_{j′} ∂_{k′} e^{½⟨b,A⁻¹b⟩}|_{b=0}
= (Z₀/2!) Σ_{i,j,k} Σ_{i′,j′,k′} U_{ijk} U_{i′j′k′} Σ A^{i₁i₂} A^{i₃i₄} A^{i₅i₆}, (18) where the last sum is over all
pairings (i₁, i₂), …, (i₅, i₆) of i, j, k, i′, j′, k′." The text then counts "6!/(2³ 3!) = 15 pairings", giving 6
copies of the Θ-graph and 9 of the dumbbell.

Theorem 2.8 (Wick), for a positive definite A: the m-point functions of linear functions "vanish for odd m. For m = 2n
one has ⟨f₁, …, f_m⟩ = Σ ⟨f_{i₁}, f_{i₂}⟩ ⋯ ⟨f_{i_{m−1}}, f_{i_m}⟩, where the sum is over all pairings".

## 2. The Lean statement on `main`, verbatim

```lean
theorem integral_homogPoly_pow {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {d : ℕ} (c : (Fin d → ι) → ℝ) (m : ℕ) :
    ∫ x, homogPoly c x ^ m ∂(multivariateGaussian 0 S) =
      ∑ i : Fin m → Fin d → ι, (∏ v, c (i v)) * pairSum S (legLabels i)

theorem integral_homogPoly_pow_of_odd {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {d : ℕ} (c : (Fin d → ι) → ℝ)
    {m : ℕ} (hodd : Odd (m * d)) : ∫ x, homogPoly c x ^ m ∂(multivariateGaussian 0 S) = 0
```

with

```lean
noncomputable def homogPoly {d : ℕ} (c : (Fin d → ι) → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, c i * ∏ a, x (i a)
def legLabels {m d : ℕ} (i : Fin m → Fin d → ι) (k : Fin (m * d)) : ι :=
  i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
```

and `pairSum` the sum over full Wick contractions (card LL-0318).

## 3. Dictionary

| Polyak (18) | Lean | Remark |
|---|---|---|
| U(x) = U_{ijk} xⁱxʲxᵏ, degree 3 | `homogPoly c x`, degree `d` | Any degree; the coefficient tensor `c` need not be symmetric. |
| the ℏ²-coefficient: two vertices | the m-th power, `m` vertices | (18) is m = 2, d = 3; the Lean statement is every m and d. |
| (1/Z₀) × the integral against e^{−½⟨Ax,x⟩} | `∫ … ∂(multivariateGaussian 0 S)` with S = A⁻¹ | Polyak's normalised Gaussian integral is the expectation under the Gaussian with covariance A⁻¹. |
| Σ over labels i, j, k, i′, j′, k′ | `∑ i : Fin m → Fin d → ι` | One label per leg of each vertex. |
| A^{i₁i₂} ⋯ over pairings of the legs | `pairSum S (legLabels i)` | The m·d legs, in the order vertex by vertex. |

Factors: Polyak's 1/2! comes from the exponential series of e^{U}, which is not part of the Lean statement (it states
E[V^m], not the coefficient of a series).

## 4. Differences from the source

- Generality (stronger): every degree d and power m, and a positive semidefinite covariance; Polyak shows the case
  d = 3, m = 2 and derives it from Theorem 2.8 for a positive definite A.
- Form: the Lean statement is the moment E[V^m]; Polyak's (18) is the ℏ²-coefficient of the partition function, which
  is (1/2!)·E[U²] times Z₀. The two agree once the factor 1/m! and the normalisation Z₀ are put in.

The catalogue's recorded source for LL-0322 is Borinsky (2018), Abstract, which does not state this expansion (the
entry's note says so). Registering Polyak (18) is a separate catalogue change.

## 5. Why each hypothesis is needed

- `S.PosSemidef`: otherwise `multivariateGaussian 0 S` is a junk value (no Gaussian has that covariance).
- `Odd (m * d)` in the second theorem: an odd number of legs has no full contraction; for even m·d the integral is in
  general not zero (for example d = 2, m = 1: E[V] = Σ c_{ij} S_{ij}).

## 6. Conjecture check

Not a conjecture: a direct consequence of Wick's theorem (card LL-0318), as Polyak derives (18).
