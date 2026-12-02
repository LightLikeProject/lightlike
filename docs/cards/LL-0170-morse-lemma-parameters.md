# Statement card: the Morse lemma with parameters (LL-0170)

| | |
|---|---|
| Result | `Lightlike.Morse.morse_lemma_with_parameters`, `Lightlike.Morse.morse_coordinates`, `Lightlike.Morse.morse_diagonal`, `Lightlike.Morse.not_hasDiagonalMorseChart_cube`, entry LL-0170 (area Asymptotics, milestone SP4 item m1) |
| File | `Lightlike/Asymptotics/MorseLemma.lean`, lines 319, 429, 501 (`HasDiagonalMorseChart`), 512 and 575 |
| Source | R. Benedetti, *Lectures on Differential Topology*, arXiv:1907.10297 (2019), §1: the index of a non-degenerate critical point (p. 33) and Theorem 1.13 (p. 34) |
| Card written | 2 Dec 2026, from the rendered p. 34 and a text extraction of p. 33 of the arXiv PDF, and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 33) "the Hessian matrix H₀(f) has a certain index of negativity 0 ≤ λ ≤ n (i.e. the maximal dimension of the linear subspaces of ℝⁿ on which the restriction of the quadratic form Q₀(f) is negative). By definition λ is the index of the non degenerate critical point 0." … "Q₀(f)(Pu) = −(Σ_{j=1}^λ u_j²) + (Σ_{j=λ+1}^n u_j²) = uᵗ I_{n,λ} u where I_{n,λ} is the suitable diagonal matrix with ±1 entries."

(p. 34)

> **Theorem 1.13.** (Morse Lemma) Let 0 be a non degenerate critical point of index 0 ≤ λ ≤ n of f ∈ C^∞(U, ℝ), f(0) = 0. Then there is a local diffeomorphism x = φ(u), 0 = φ(0), such that ψ := φ⁻¹ is defined on some U_ε and f(φ(u)) = uᵗ I_{n,λ} u.

The proof writes f(x) = xᵗG(x)x, takes a smooth P(x) with P(x)ᵗG(x)P(x) = I_{n,λ}, and applies the inverse map theorem to ψ(x) = P(x)⁻¹x.

## 2. The Lean statement, verbatim

```lean
theorem morse_lemma_with_parameters {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) {l₀ : F}
    (hcrit : ∀ᶠ l in 𝓝 l₀, partialE f (0, l) = 0)
    (hnd : ∀ v, (∀ w, partialE2 f (0, l₀) v w = 0) → v = 0) :
    ∃ Φ : E × F → E, ContDiffAt ℝ ∞ Φ (0, l₀) ∧ (∀ᶠ l in 𝓝 l₀, Φ (0, l) = 0) ∧
      fderiv ℝ (fun x : E => Φ (x, l₀)) 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ᶠ p in 𝓝 ((0 : E), l₀), f p = f (0, p.2) + (1 / 2 : ℝ) * partialE2 f (0, l₀) (Φ p) (Φ p)

def HasDiagonalMorseChart {r : ℕ} (f : E × F → ℝ) (l₀ : F) (w : Fin r → ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph (E × F) ((Fin r → ℝ) × F),
    ((0 : E), l₀) ∈ e.source ∧ (∀ p, (e p).2 = p.2) ∧ ContDiffAt ℝ ∞ e (0, l₀) ∧
    ContDiffAt ℝ ∞ e.symm (e (0, l₀)) ∧
    ∀ᶠ p in 𝓝 ((0 : E), l₀), f p = f (0, p.2) + ∑ i, w i * ((e p).1 i) ^ 2

theorem morse_diagonal {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) {l₀ : F}
    (hcrit : ∀ᶠ l in 𝓝 l₀, partialE f (0, l) = 0)
    (hnd : ∀ v, (∀ w, partialE2 f (0, l₀) v w = 0) → v = 0) :
    ∃ w : Fin (Module.finrank ℝ E) → ℝ, (∀ i, w i = -1 ∨ w i = 1) ∧
      sigNeg (hessQuad (partialE2 f (0, l₀))) = {i | w i < 0}.ncard ∧
      HasDiagonalMorseChart f l₀ w

theorem not_hasDiagonalMorseChart_cube (w : Fin 1 → ℝ) :
    ¬ HasDiagonalMorseChart (E := ℝ) (F := ℝ) (fun p : ℝ × ℝ => p.1 ^ 3) 0 w
```

in `namespace Lightlike.Morse`, for finite-dimensional real normed spaces `E` (the variable) and `F` (the parameter). `partialE f p` and `partialE2 f p` are the first and second derivatives in the `E` variable. `sigNeg Q` is the largest dimension of a subspace on which the quadratic form `Q` is negative definite. `morse_coordinates` adds that `(x, λ) ↦ (Φ(x, λ), λ)` is a local diffeomorphism at `(0, λ₀)`.

## 3. Dictionary

| Lean | Meaning | Benedetti |
|---|---|---|
| `f : E × F → ℝ`, `ContDiff ℝ ∞ f` | smooth function of the variable `x` and the parameter `λ` | `f ∈ C^∞(U, ℝ)`, no parameter |
| `hcrit` | `x = 0` is critical for every `λ` near `λ₀` | "0 … critical point" |
| `hnd` | the Hessian in `x` at `(0, λ₀)` is nondegenerate | "non degenerate" |
| `f (0, p.2)` | the value at the critical point | `f(0) = 0` (normalized) |
| `HasDiagonalMorseChart f l₀ w` | a smooth chart fixing `λ` with `f − f(0, λ) = Σ wᵢ yᵢ²` | `f(φ(u)) = uᵗ I_{n,λ} u` |
| `w i = ±1`, `#{w i < 0}` | the signs, the number of minus signs | `I_{n,λ}`, the index `λ` |
| `sigNeg (hessQuad …)` | the largest dimension of a negative-definite subspace | "the maximal dimension of the linear subspaces … on which … Q₀(f) is negative" (p. 33) |

## 4. Differences from the source

1. **Parameters** (kind: generalization; named in LL-0170's note). Benedetti's Theorem 1.13 has no parameter. Lean's statement is the Morse lemma with a parameter `λ ∈ F`: the critical point stays at `x = 0` for all `λ` near `λ₀`, and the chart is smooth jointly in `(x, λ)` and fixes `λ`. At a fixed parameter (`F` a point) it is Benedetti's statement. The parametric form is not in the source read.
2. **Normalization of the value** (kind: representation). Benedetti assumes `f(0) = 0`. Lean writes `f(x, λ) − f(0, λ)`, so no normalization is needed.
3. **Two forms** (kind: representation). `morse_lemma_with_parameters` gives the form `f = f(0, λ) + ½ H(Φ, Φ)` with the Hessian `H` at `(0, λ₀)` and `dΦ = id` at `(0, λ₀)`. `morse_diagonal` diagonalizes it to `Σ wᵢ yᵢ²`, which is Benedetti's `uᵗ I_{n,λ} u`.
4. **The index** (kind: none). Lean's number of negative signs equals `sigNeg` of the Hessian, Benedetti's index of negativity (p. 33). LL-0170's note records that this index is not shown to equal the number of negative eigenvalues for an inner product. Benedetti does not use eigenvalues either.
5. **Global smoothness** (kind: added hypothesis, named in the note). Lean asks `f` to be smooth on all of `E × F`. Benedetti's `f` is smooth on an open `U`. The conclusion is local in both.
6. **Catalogue location** (kind: none). LL-0170 records `benedetti-2019` "Theorem 1.13", check "Morse Lemma", the statement quoted above. It also cites Milnor's *Morse Theory*, Part I, which its note says was not opened, and which is not read here either.

## 5. Why each hypothesis is needed

- **`hnd` (nondegenerate Hessian).** `not_hasDiagonalMorseChart_cube`: for `f = x³`, whose Hessian vanishes at 0, no chart puts `f` into the form `Σ wᵢ yᵢ²`, since `x³` changes sign at 0 and `w y²` does not.
- **`hcrit` for all `λ` near `λ₀`.** Without it the critical point moves with `λ`, and the normal form at `x = 0` has a linear term.
- **`ContDiff ℝ ∞ f`.** The proof's Taylor formula `f = xᵗG(x)x` with smooth `G` and the inverse function theorem need smoothness; the chart is as smooth as `f` allows.
