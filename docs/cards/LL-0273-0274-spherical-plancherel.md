# Statement card: the spherical Plancherel theorem and formula for SL(2,ℝ) (LL-0273, LL-0274)

| | |
|---|---|
| Results | `Lightlike.Lorentz.SL2RPlancherel.sphericalL2Equiv` with `surjective_sphericalL2` (LL-0273); `norm_sq_eq_sph` (LL-0274); milestone HA3 piece p3 and trust check t2 |
| Files | `Lightlike/Lorentz/SL2RPlancherel/SphericalSurjective.lean`, lines 120, 142; `Lightlike/Lorentz/SL2RPlancherel/SphericalClean.lean`, line 37 |
| Source | A. Kitaev, *Notes on SL~(2,ℝ) representations*, arXiv:1711.08169 (2017), §4.4, eq. (79) (p. 14) and eq. (80) (p. 15) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §4.1 to eq. (39) and §4.4 from eq. (77) to eq. (80)) and the Lean files named above (statements read, not the proofs) |

## 1. The source, word for word

(§4.1, p. 8.) "The number d_α / ∫_G dg is called the Plancherel measure of the irrep α. It appears as a coefficient in the decomposition of identity into the projectors onto the basis functions."

(§4.4, p. 14.) "The Plancherel measure is found by inverting the coefficients in the orthogonality relations:"

> Plancherel measure on the irreps of G̃ = (2π)^{−2} (λ − ½) dλ, λ > ½, for D^±_λ; (2π)^{−2} s sinh(2πs) / (cosh(2πs) + cos(2πμ)) ds dμ, s > 0, for C^μ_{1/4+s²}. (79)

(p. 15.) "These formulas can be specialized to the irreps of G ≅ PSL(2, ℝ), which are characterized by μ = 0. In particular, the discrete series representations are D^±_n with n = 1, 2, … Thus,"

> Plancherel measure on the irreps of PSL(2, ℝ) = (2π)^{−2} (n − ½) for D^±_n; (2π)^{−2} tanh(πs) s ds for C⁰_{1/4+s²}. (80)

## 2. The Lean statements, verbatim

```lean
theorem norm_sq_eq_sph (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Real.pi ^ 2 * ∫ v in Ioi (1 : ℝ), ‖F v‖ ^ 2 =
      (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (Real.pi * ρ) * ‖sphTransformH F ρ‖ ^ 2

theorem surjective_sphericalL2 : Function.Surjective sphericalL2

def sphericalL2Equiv : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ))) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  LinearIsometryEquiv.ofSurjective sphericalL2 surjective_sphericalL2
```

in `namespace Lightlike.Lorentz.SL2RPlancherel`; `F` is a function of `v = cosh r > 1` (r the hyperbolic distance from the base point), `sphTransformH F` its spherical transform, and `sphericalL2` the isometry `L²(1, ∞) → L²(0, ∞)` that sends `F` to `√(ρ tanh(πρ))/(2π) · sphTransformH F` (square-root normalisation).

## 3. Dictionary

| Lean | Kitaev |
|---|---|
| `F` on `v > 1`, `L²(1, ∞)` | K-biinvariant functions on PSL(2,ℝ) (the spherical part, μ = 0, K-weight 0) |
| `ρ`, `sphTransformH F ρ` | s, the label of the principal series C⁰_{1/4+s²}; the coefficient of the spherical matrix element |
| `ρ tanh(πρ)` | tanh(πs) s, eq. (80) |
| `sphericalL2Equiv` onto `L²(0, ∞)` | the spherical part of the Plancherel decomposition: the discrete series has no K-biinvariant vectors, so only C⁰ occurs |

## 4. Differences from the source

1. **Only the spherical part** (kind: scope; as the catalogue notes say). Kitaev's (79)-(80) is the Plancherel measure on all irreps, with the discrete-series weights (2π)^{−2}(n − ½). LL-0273/LL-0274 are the K-biinvariant part only, where the discrete series does not contribute; the full formula is the HA3 main item (LL-0628 and the transform onto `planH`).
2. **Normalisation** (kind: convention). Lean's identity has `π² ∫ |F|² dv = ¼ ∫ ρ tanh(πρ) |f̂|² dρ` for the measure `dv` on `v = cosh r` and its own spherical transform; Kitaev's (80) has (2π)^{−2} for his Haar measure (sinh ξ) dξ dφ dϑ (§4.3). The density ρ tanh(πρ) agrees; the constant depends on the two normalisations and was not reconciled here.
3. **Smooth compactly supported functions for the formula** (kind: scope, closed by LL-0273). `norm_sq_eq_sph` is stated for smooth compactly supported `F`; the extension to `L²` and surjectivity are LL-0273.
4. **Location** (kind: citation; not fixed here). The catalogue notes cite "eq. (79)-(80), p. 14"; in the arXiv text read for this card (79) is on p. 14 and (80), the PSL(2,ℝ) form with tanh(πs), on p. 15.
5. **Reading caveat.** The text was read from a PDF text extraction (the fractions of (79)-(80) were reassembled); the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **`hF`, `hc`.** The formula is proved first for smooth compactly supported `F`, where the spherical transform is an absolutely convergent integral; LL-0273 extends it to `L²(1, ∞)` by continuity and proves the range is everything.
