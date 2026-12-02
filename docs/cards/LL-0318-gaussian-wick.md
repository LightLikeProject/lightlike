# Statement card: Wick's theorem for a Gaussian vector with semidefinite covariance (LL-0318)

| | |
|---|---|
| Result | `Lightlike.FieldTheory.moment_eq_pairSum_of_posSemidef` (LL-0318, area FieldTheory, used by FT1); the positive definite case is `Lightlike.FieldTheory.moment_eq_pairSum` |
| Files | `Lightlike/FieldTheory/Gaussian/WickSemidef.lean`, line 149; `Lightlike/FieldTheory/Gaussian/Wick.lean`, line 230; definitions in `Gaussian/Moments.lean` and `Gaussian/Wick.lean` |
| Source | L. Tubaro and M. Zanella, *An introduction to Malliavin calculus*, arXiv:2502.07941, Theorem 2.19 (p. 9), with the definition of a Gaussian vector in §2.1 (the docstring's citation). Also read: M. Polyak, *Feynman diagrams for pedestrians and mathematicians*, arXiv:math/0406251, Theorem 2.8 (§2.3) |
| Card written | 2 Dec 2026, from text extractions of both arXiv PDFs (Theorem 2.19 with Remark 2.20 and the definition of a Gaussian vector; Polyak §2.1–2.3) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word

Tubaro–Zanella, Theorem 2.19: "[Isserlis formula or Wick product]. Let ξ1, ..., ξn be centered jointly Gaussian random
variables. Then E[ξ1 · · · ξn] = Σ ∏_k E[ξ_{i_k} ξ_{j_k}], (4) where the sum is over all the partitions of {1, ..., n}
into disjoint pairs {i_k, j_k}." Remark 2.20: if n is odd there is no such partition "and the expected value in (4) is
zero".

A Gaussian vector there has characteristic function e^{i⟨µ,u⟩ − ½⟨u,Qu⟩}, "where µ ∈ ℝⁿ and Q is a n × n symmetric
nonnegative semi-definite matrix".

## 2. The Lean statement on `main`, verbatim

```lean
theorem moment_eq_pairSum_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (l : List ι) :
    moment S l = pairSum S l.get
```

with `[Fintype ι] [DecidableEq ι]` and

```lean
def moment (S : Matrix ι ι ℝ) (l : List ι) : ℝ := ∫ x, mono l x ∂(multivariateGaussian 0 S)
noncomputable def pairSum (S : Matrix ι ι ℝ) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∑ c : {c : WickContraction n // c.IsFull}, pairWeight S x c.1
```

where `pairWeight S x c = ∏ a : c.1, S (x (c.fstFieldOfContract a)) (x (c.sndFieldOfContract a))`. Here `mono l x` is
the product of the coordinates `x l₀ ⋯ x l_{n−1}`, and `WickContraction` is Physlib's type of Wick contractions.

## 3. Dictionary

| Tubaro–Zanella | Lean | Remark |
|---|---|---|
| ξ₁, …, ξₙ centered jointly Gaussian | the coordinates `x l₀, …, x l_{n−1}` under `multivariateGaussian 0 S` | Any centred jointly Gaussian family is of this form, with S its covariance; repeated labels in `l` give repeated variables. |
| Q symmetric, nonnegative semi-definite | `hS : S.PosSemidef` | The same class of covariances. |
| E[ξ_i ξ_j] | `S (l i) (l j)` | The covariance of two coordinates. |
| partitions of {1, …, n} into pairs | full Wick contractions of `n` points (`c.IsFull`) | The same objects; for odd n there are none, and `pairSum` is the empty sum 0. |

## 4. Differences from the source

None found. The Lean statement is Theorem 2.19 for every centred Gaussian vector of ℝ^ι, written with coordinate labels.
Polyak's Theorem 2.8 is the special case of a positive definite covariance A⁻¹ (his §2.1 assumes A positive definite);
`moment_eq_pairSum` is that case, and `moment_eq_pairSum_of_posSemidef` extends it to singular covariances.

The catalogue's recorded source for LL-0318 is still Borinsky (2018), Abstract, which does not state this theorem
(the entry's own note says so). Registering Tubaro–Zanella, Theorem 2.19, as the source is a separate catalogue change.

## 5. Why each hypothesis is needed

- `S.PosSemidef`: for any other S, `multivariateGaussian 0 S` is not the Gaussian with covariance S (no Gaussian has an
  indefinite covariance), so the left side is a junk value.
- `Fintype ι`: the Gaussian lives on the finite-dimensional space ℝ^ι.

## 6. Conjecture check

Not a conjecture: Isserlis (1918) and Wick (1950); read in Tubaro–Zanella, Theorem 2.19, with a proof by moment
generating functions.
