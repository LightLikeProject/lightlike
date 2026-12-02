# Statement card: irreducibility of the principal and discrete series of SL(2,ℝ) (LL-0594, LL-0595, LL-0596)

| | |
|---|---|
| Results | `Lightlike.Lorentz.SL2R.principalSeries_isIrreducible` with `exists_weightExp_sub_eq_zero_iff` (LL-0594); `discreteSeries_isIrreducible` (LL-0595); `discreteSeriesMinus`, `discreteSeriesMinus_isIrreducible` (LL-0596); milestone HA3 item m3 |
| Files | `Lightlike/Lorentz/SL2RIrreducible/Principal.lean`, lines 99, 110; `Lightlike/Lorentz/SL2RIrreducible/Discrete.lean`, lines 50, 124, 147; `Lightlike/Lorentz/SL2RIrreducible/Criterion.lean`, line 51 |
| Source | A. Kitaev, *Notes on SL~(2,ℝ) representations*, arXiv:1711.08169 (2017), §3.1 eq. (15) (p. 5) and §3.2 "Isomorphisms and intertwiners", items 1-2 (p. 6) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §3.1 from eq. (12) to the paragraph after eq. (16), and §3.2 items 1-3 with the sentence after them) and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§3.1, p. 5.) The space F^μ_λ of λ-forms on the circle with twisted periodicity f̃(φ + 2π) = e^{2πiμ} f̃(φ) (12), and the action of the complex vector fields on the Fourier basis:

> L_n f_{λ,m} = −(m + nλ) f_{λ,m+n}, where f̃_{λ,m}(φ) = e^{imφ} for m ∈ μ + ℤ (15)

> If μ is real and λ = 1/2 + is for s ∈ ℝ, then the formula ⟨g|f⟩ = (g*, f) defines a Hermitian inner product on F^μ_λ. We now regard F^μ_λ as a representation of G̃ ⊆ D̃iff₊(S¹), i.e. specialize Eq. (15) to n = −1, 0, 1.

(§3.2, p. 6.)

> 1. If λ, −λ ∉ μ + ℤ, then F^μ_λ is irreducible and isomorphic to F^μ_{1−λ}.

> 2. Let λ ∈ μ + ℤ or −λ ∈ μ + ℤ. (Without loss of generality, we may assume that μ = ±λ.) If λ ∉ {0, −1/2, −1, −3/2, …}, then the representation F^±_λ ⊆ F^μ_λ is irreducible and isomorphic to F^μ_{1−λ}/F^∓_{1−λ}.

> The statements about irreducibility follow directly from Eq. (15).

(§3.1, p. 5, after (16): "The representation F^μ_λ of the group G̃ can be reducible. For example F^{1/2}_{1/2} splits into" the two subrepresentations F^±_{1/2}.)

## 2. The Lean statements, verbatim

```lean
def IsTopologicallyIrreducible {G H : Type*} [Monoid G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) : Prop :=
  Nontrivial H ∧ ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ v ∈ W, π g v ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem exists_weightExp_sub_eq_zero_iff : (∃ k : ℤ, weightExp ε ν - k = 0) ↔ (Odd ε ∧ ν = 0)

theorem principalSeries_isIrreducible (h : Even ε ∨ ν ≠ 0) :
    IsTopologicallyIrreducible (principalSeries ε ν)

theorem discreteSeries_isIrreducible {n : ℕ} (hn : 2 ≤ n) :
    IsTopologicallyIrreducible (discreteSeries n)

def discreteSeriesMinus (n : ℕ) : ContRepresentation ℂ SL2R (holoSubmodule n) :=
  .ofMonoidHom ((discreteSeries n).toMonoidHom.comp flipHom)

theorem discreteSeriesMinus_isIrreducible {n : ℕ} (hn : 2 ≤ n) :
    IsTopologicallyIrreducible (discreteSeriesMinus n)
```

with `weightExp ε ν = (iν − 1 − ε)/2` the exponent of `1 + x²` in the K-weight vectors (`PrincipalWeights.lean`, line 38), `principalSeries ε ν` the representation of `SL(2,ℝ)` on `L²(ℝ)` with multiplier `|cx + d|^{iν − 1}` times the parity `ε`, `discreteSeries n` the holomorphic discrete series `D_n^+` on the weighted Bergman space `holoSubmodule n` of the upper half plane, and `flipHom g = J g J`, `J = diag(1, −1)`.

## 3. Dictionary

| Lean | Kitaev |
|---|---|
| `SL2R`, `ContRepresentation ℂ SL2R H` | representations of G̃ (the universal cover), restricted to those of SL(2,ℝ) |
| `principalSeries ε ν`, `ε` even / odd | F^μ_λ with μ = 0 / μ = 1/2 and λ = 1/2 + is, s = ±ν/2 (the sign depends on the identification, not fixed here) |
| `h : Even ε ∨ ν ≠ 0` | λ, −λ ∉ μ + ℤ: for λ = 1/2 + is this fails only for μ = 1/2, s = 0 (item 1; the splitting of F^{1/2}_{1/2}) |
| `exists_weightExp_sub_eq_zero_iff` | the excluded point is exactly the odd series at ν = 0 |
| `discreteSeries n`, `2 ≤ n` | D^+_λ ≅ F^+_λ with λ = n/2 ≥ 1 (item 2 and item 3) |
| `discreteSeriesMinus n` | D^−_λ ≅ F^−_λ |
| `IsTopologicallyIrreducible` | "irreducible" (see difference 1) |

## 4. Differences from the source

1. **Topological against algebraic irreducibility** (kind: representation; the Lean notion is the right one for unitary representations). Kitaev's irreducibility "follows directly from Eq. (15)": the action of L_{−1}, L_0, L_1 on the Fourier basis connects all weights, an algebraic statement about the module spanned by the f_{λ,m}. Lean's statement is about the Hilbert-space representation: no closed invariant subspace other than `0` and the whole space. Lean proves it from a criterion (`isTopologicallyIrreducible_of_weights`, `Criterion.lean`) that uses a complete family of K-weight vectors with distinct weights linked by non-vanishing matrix coefficients, which is the Hilbert-space form of Kitaev's argument.
2. **SL(2,ℝ), not its universal cover** (kind: scope). Kitaev treats G̃ with real μ; Lean treats SL(2,ℝ), i.e. μ ∈ {0, 1/2}.
3. **Discrete series only for n ≥ 2** (kind: scope, narrower). Kitaev's item 2 covers λ ∉ {0, −1/2, −1, …}, which includes λ = 1/2 (n = 1, the limit of discrete series) and non-integral λ for G̃. Lean's `discreteSeries n` is defined on the weighted Bergman space, which requires `n ≥ 2`; the case n = 1 (a Hardy-space realisation) is not covered.
4. **D_n^− defined through the outer automorphism** (kind: representation). Lean defines `D_n^−` as `D_n^+ ∘ (g ↦ J g J)` and proves its K-weights are the negatives of those of `D_n^+` (`discreteSeriesMinus_rot`); Kitaev's F^−_λ is the antiholomorphic subrepresentation. Their equivalence is not stated in Lean (the module docstring says that the equivalence with the complex conjugate of `D_n^+` is not proved).
5. **Reading caveat.** The text was read from a PDF text extraction (the tildes of G̃ and D̃iff and the ∉ signs were restored); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`h : Even ε ∨ ν ≠ 0`.** The odd principal series at `ν = 0` is reducible: it is the sum of two limits of discrete series (Kitaev's F^{1/2}_{1/2} = F^+ ⊕ F^−); `exists_weightExp_sub_eq_zero_iff` identifies this as the only point where a K-weight coefficient vanishes.
- **`2 ≤ n`.** The weighted Bergman space `holoSubmodule n` is non-trivial and carries `D_n^+` only for `n ≥ 2`.
