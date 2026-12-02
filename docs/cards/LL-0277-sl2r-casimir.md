# Statement card: the Casimir values of the principal and discrete series of SL(2,ℝ) (LL-0277)

| | |
|---|---|
| Result | `Lightlike.Lorentz.SL2R.casimir_principal`, `casimir_discrete`, `casimir_lowestVec`, entry LL-0277 (area Lorentz, milestone HA3 trust check t1) |
| File | `Lightlike/Lorentz/SL2RCasimir.lean`, lines 66, 217, 390, 405 |
| Source read for this card | A. Kitaev, *Notes on SL~(2,ℝ) representations*, arXiv:1711.08169 (2017), §1 eqs. (4)-(6) (p. 3) and §2 eqs. (7)-(10) (p. 4), an open-access statement of the result; the catalogue's citation (Knapp 1986, chapter II) is a book and was not read for this card |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §1 from eq. (4) to (6), §2 to the paragraph after eq. (11)) and the Lean file named above (definitions and statements read, not the proofs) |

## 1. The source, word for word

(§1, p. 3.) A basis Λ₀, Λ₁, Λ₂ of the Lie algebra (eq. (4), in the disk realisation reached by the Cayley map), with [Λ₀, Λ₁] = Λ₂, [Λ₀, Λ₂] = −Λ₁, [Λ₁, Λ₂] = −Λ₀ (5), and

> Up to a constant factor, the Casimir operator is Q = Λ₀² − Λ₁² − Λ₂² = −L₀² + ½(L₋₁L₁ + L₁L₋₁). (6)

(§2, p. 4.)

> By unitarity, Λ₀, Λ₁, Λ₂ are represented by anti-Hermitian operators; hence the Casimir eigenvalue q is real. It and can be parametrized in a way similar to the expression S(S + 1) in the su(2) case: q = λ(1 − λ), where λ ∈ ℝ or λ = ½ + is, s ∈ ℝ. (7)

> • Continuous series C^μ_q: q > |μ|(1 − |μ|), where |μ| ⩽ 1/2, m = μ + k (k ∈ ℤ); • Discrete series D^+_λ, D^−_λ: λ > 0, μ = ±λ, m = λ, λ + 1, λ + 2, … or m = −λ, −λ − 1, −λ − 2, …. (10)

> The continuous series C^μ_q is further subdivided into the principal series, q ⩾ 1/4 (i.e. λ = ½ + is) and complementary series, q < 1/4 (i.e. |μ| < λ < ½).

## 2. The Lean statements, verbatim

```lean
def casimir {X : Type*} (A : SL2R → (X → ℂ) → X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  derivAlong A expH (derivAlong A expH f) x / 4 +
    (derivAlong A upper (derivAlong A lower f) x + derivAlong A lower (derivAlong A upper f) x) / 2

theorem casimir_principal {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) (x : ℝ) :
    casimir (act ε ν) ψ x = -(1 + ν ^ 2) / 4 * ψ x

theorem casimir_discrete {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperSet) {w : ℂ}
    (hw : w ∈ upperSet) :
    casimir (actC n) F w = (n / 2) * (n / 2 - 1) * F w
```

in `namespace Lightlike.Lorentz.SL2R`: `casimir A` is `Ω = H²/4 + (EF + FE)/2` for `E = [[0,1],[0,0]]`, `F = [[0,0],[1,0]]`, `H = diag(1, −1)`, each generator acting as the derivative at `t = 0` along `upper t = exp(tE)`, `lower t = exp(tF)`, `expH t = exp(tH)`; `act ε ν` is the principal-series action on functions on ℝ, `actC n` the weight-`n` action on functions on the upper half plane. `casimir_lowestVec` gives the value `(n/2)(n/2 − 1)` on the non-zero vector `(w + i)^{−n}` of the Bergman space.

## 3. Dictionary and the check against the source

| Lean | Kitaev |
|---|---|
| `Ω = H²/4 + (EF + FE)/2` | Q = Λ₀² − Λ₁² − Λ₂² (6), up to the constant: with K = (E − F)/2, X₁ = H/2, X₂ = (E + F)/2 one has K² − X₁² − X₂² = −(EF + FE)/2 − H²/4 = −Ω, so Q corresponds to −Ω (this computation is the card's) |
| `act ε ν`, `ν` real | the principal series, λ = ½ + is with s = ν/2 (up to the sign of s) |
| `−(1 + ν²)/4` | −q with q = λ(1 − λ) = ¼ + s² = (1 + ν²)/4 |
| `actC n`, `n ≥ 2` in the Bergman space | the discrete series D^+_λ, λ = n/2 |
| `(n/2)(n/2 − 1)` | −q with q = λ(1 − λ) = (n/2)(1 − n/2) |

## 4. Differences from the source

1. **Sign of the Casimir** (kind: convention). Lean's `Ω` is the negative of Kitaev's Q (difference of normalisation of the quadratic element, see the dictionary). Lean's values `−(1 + ν²)/4` and `(n/2)(n/2 − 1)` are −λ(1 − λ) for λ = ½ + iν/2 and λ = n/2. The module docstring states the JT-gravity normalisation `C = −¼ − (ν/2)²` and `C = h(h − 1)`, `h = n/2`, which is Lean's `Ω`.
2. **Differential operators, not operators on L²** (kind: representation, stated in the module docstring). Lean computes `Ω` on twice-differentiable (resp. holomorphic) functions by derivatives along one-parameter subgroups; Kitaev's Q acts on the abstract representation (the K-weight basis |m⟩). The identities are of differential operators, not of unbounded operators on the Hilbert space.
3. **No parity dependence** (no difference). Lean's principal-series value does not depend on the parity `ε`; in Kitaev q depends only on λ, not on μ.
4. **Source type** (kind: citation). Lecture notes, not the catalogue's textbook; the catalogue's citation is unchanged.
5. **Reading caveat.** The text was read from a PDF text extraction (the matrices of eq. (4) and the tildes were reassembled); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`hψ`, `hψ'` (twice differentiable) and `hF` (holomorphic on the upper half plane).** The Casimir is a second-order differential operator in these realisations; the derivatives along the one-parameter subgroups must exist.
- **`hw : w ∈ upperSet`.** The weight-`n` action and the function are on the upper half plane.
