# Statement card: the Plancherel theorem of SL(2,ℝ) (LL-0628)

| | |
|---|---|
| Result | the Plancherel theorem for `L²(SL(2,ℝ))`, milestone HA3 item m2; on `main`: `Lightlike.Lorentz.SL2ROddPlancherel.plancherel_normalized`, `plancherel_normalized_L2` (entry LL-0628) |
| Files | `Lightlike/Lorentz/SL2ROddPlancherel/PlancherelNormalized.lean`; the transform, its surjectivity and its equivariance are in pieces still being merged (section 6) |
| Source | A. Kitaev, *Notes on SL~(2,R) representations*, arXiv:1711.08169v2 (21 Aug 2018), Section 4.4, eqs. (79) and (80) |
| Card written | 2 Dec 2026, from the PDF text of arXiv:1711.08169v2 (Section 4.4, read) and the Lean files named below (read) |

## 1. The source statement, word for word

Kitaev, Section 4.4, after the orthogonality relations of the matrix elements of the discrete series and of the
principal series (eqs. (76), (77) in the PDF): "The Plancherel measure is found by inverting the coefficients in the
orthogonality relations:"

> Plancherel measure on the irreps of G̃ = (2π)⁻² (λ − ½) dλ, λ > ½, for D^±_λ; (2π)⁻² s sinh(2πs)/(cosh(2πs) + cos(2πμ)) ds dμ, s > 0, for C^μ_{1/4+s²}. (79)

> These formulas can be specialized to the irreps of G ≅ PSL(2, R), which are characterized by μ = 0. In particular, the discrete series representations are D^±_n with n = 1, 2, . . . Thus, Plancherel measure on the irreps of PSL(2, R) = (2π)⁻² (n − ½) for D^±_n; (2π)⁻² tanh(πs) s ds for C^0_{1/4+s²}. (80)

The PDF numbers these displays (79) and (80); the HTML rendering of the same version numbers them (82) and (83).
Kitaev defines the Plancherel measure of an irrep α as the coefficient `dα / ∫_G dg` in the decomposition of
`L²(G)` (Section 4.1), with the Haar measure `(sinh ξ) dξ dφ dϑ` in the coordinates `e^{φΛ₀} e^{ξΛ₁} e^{−ϑΛ₀}`.

The HA3 done-when asks for "a Plancherel formula with principal densities ρ tanh(πρ) (even) and ρ coth(πρ) (odd) and
discrete weights (n − 1/2)", and m2 (owner, 1 Dec) for the transform to be unitary onto the direct integral and to
intertwine both translations of `L²(SL(2,ℝ))`.

## 2. The Lean statements, verbatim

On `main` (`PlancherelNormalized.lean`), for `f ∈ L¹(μ) ∩ L²(μ)`, `μ = haarN = haarR/(4π²)`:

```lean
theorem plancherel_normalized {f : SL2R → ℂ} (hf1 : Integrable f haarN) (hf : MemLp f 2 haarN) :
    ∫ g, ‖f g‖ ^ 2 ∂haarN =
      ∑' p : ℤ × ℤ, (∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (π * ρ) *
          ‖∫ g, f g * ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) p.2)⟫_ℂ ∂haarN‖ ^ 2) +
        ∑' p : ℤ × ℤ, (∫ ρ in Ioi (0 : ℝ), ρ * (Real.cosh (π * ρ) / Real.sinh (π * ρ)) *
          ‖∫ g, f g * ⟪oHat (oddParam p ρ) p.1, principalSeries 1 (oddParam p ρ) g (oHat (oddParam p ρ) p.2)⟫_ℂ
            ∂haarN‖ ^ 2) +
      ((∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) f +
          ∑' ν : ℕ, (((2 * (ν + 1) : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) f) +
        (∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) f +
          ∑' ν : ℕ, (((2 * (ν + 1) + 1 : ℕ) : ℝ) / 2 - 1 / 2) *
            hsSeriesN (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) f))
```

`plancherel_normalized_L2` is the same identity for every `f ∈ L²(μ)`, with the principal terms written as
`‖tieOutEven F p‖²` and `‖tieOutOdd F p‖²`, the transforms that are the unique continuous extension of
`√(ρ tanh πρ)` (resp. `√(ρ coth πρ)`) times the coefficients above (`tieOutEven_ae_normalized`,
`tieOutEven_unique_normalized` and the odd analogues).

In pieces still being merged (section 6):

```lean
theorem norm_sq_planT (F : Lp ℂ 2 haarR) : ‖planT F‖ ^ 2 = ∫ g, ‖F g‖ ^ 2 ∂haarN

theorem planT_surjective (hb : CoshApproxIter) (hos : ∀ j k, Function.Surjective (sameBlockIso j k))
    (hoo : ∀ s l, Function.Surjective (oppBlockIso s l)) : Function.Surjective planT

theorem tieOutEven_regRep (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun c => ⟪eHat (-(2 * ρ)) a, principalSeries 0 (-(2 * ρ)) h (eHat (-(2 * ρ)) c)⟫_ℂ *
          (tieOutEven F (c, b) : ℝ → ℂ) ρ)
        ((tieOutEven (regRep h F) (a, b) : ℝ → ℂ) ρ)

theorem tieOutEven_regRepR (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun d => (tieOutEven F (a, d) : ℝ → ℂ) ρ *
          ⟪eHat (-(2 * ρ)) d, principalSeries 0 (-(2 * ρ)) h⁻¹ (eHat (-(2 * ρ)) b)⟫_ℂ)
        ((tieOutEven (regRepR h F) (a, b) : ℝ → ℂ) ρ)
```

with `tieOutOddU_regRep`, `tieOutOddU_regRepR`, `discInt_regRep`, `discInt_regRepR`, `discIntMinus_regRep`,
`discIntMinus_regRepR` for the odd and discrete components; `regRep h F = F(h⁻¹ ·)` and `regRepR h F = F(· h)`
(`PlancherelEquivariant.lean`).

## 3. Dictionary

| Lean | Meaning | Kitaev |
|---|---|---|
| `haarR` | the Haar measure of SL(2,ℝ) of the library (Iwasawa chart, `Lightlike/Lorentz/SL2R.lean`) | the Haar measure `(sinh ξ) dξ dφ dϑ` (normalisation not compared) |
| `haarN = haarR/(4π²)` | the normalised Haar measure | none |
| `principalSeries ε ν`, `ν = −2ρ` | the principal series of parity ε (multiplier `|t|^{iν−1}`) | `C^μ_{1/4+s²}` with λ = ½ + is, s = ρ, μ = 0 (ε = 0) or μ = ½ (ε = 1) |
| `eHat`, `oHat` | orthonormal K-type bases `π^{−1/2} e_k` of the even and odd principal series | the vectors `|m⟩` |
| `discreteSeries n`, `discreteSeriesMinus n`, `kUnit` | `D_n^±` with lowest K-weight `n ≥ 2`, orthonormal K-type basis | `D^±_λ` with λ = n/2 |
| `planH` | `WithLp 2 (WithLp 2 (PSpace × PSpace) × WithLp 2 (DSpace × DSpace))`: square-summable families of principal-series matrix entries in `L²(0, ∞)` (even, odd) and of discrete-series matrix entries (`D_n^+`, `D_n^-`) | the direct integral of the irreps |
| `planT F` | the transform: `tieOutEven F (a, b)`, `tieOutOddU F (a, b)` (at the parameter `−2ρ`) and `√(n/2 − ½) ∫ ⟨ê_j, D_n^±(g) ê_l⟩ F(g) dμ(g)` | `F ↦ (π(F))` |
| `planU h`, `planUR h` | the left and right actions on `planH` (π(h) on the first index, π(h⁻¹) on the second) | `π(g) ⊗ 1`, `1 ⊗ π(g)` on Hilbert-Schmidt operators |

The dictionary between labels is checked by the Casimir values: the library's `−(1 + ν²)/4` (principal) and
`(n/2)(n/2 − 1)` (discrete) against Kitaev's `q = λ(1 − λ)` with the opposite sign.

## 4. Differences from the source

1. **Labels** (kind: CONVENTION). The library indexes `D_n^±` by the lowest K-weight `n`; Kitaev's label is
   `λ = n/2` (`n_library = 2λ`). So the HA3 done-when's "(n − ½)", which is Kitaev's (80) with his n, reads
   `(n/2 − ½)` in the library's labels. `n` even is μ = 0 (PSL(2,ℝ)), `n` odd is μ = ½.
2. **Haar normalisation** (kind: CONVENTION). With `haarR` and orthonormal bases the weights are
   `(n − 1)/(8π²) = (2π)⁻²(n/2 − ½)` (`formalDegree_eq_half_weight`) and the densities `(2π)⁻² ρ tanh(πρ)`,
   `(2π)⁻² ρ coth(πρ)`: Kitaev's ratios, with Kitaev's overall factor `(2π)⁻²`. With `haarN = haarR/(4π²)` the factor is 1.
   Whether `haarR` equals Kitaev's `(sinh ξ) dξ dφ dϑ` is not checked; the ratios do not depend on it.
3. **The odd sector** (kind: REPRESENTATION). Kitaev states (79) for the universal cover and (80) for μ = 0. The
   odd principal series of SL(2,ℝ) is μ = ½; its density `s coth(πs)` is the substitution μ = ½ into (79)
   (`sinh 2x/(cosh 2x − 1) = coth x`), made here and not stated in the paper.
4. **The parameter** (kind: REPRESENTATION). The principal series appear at `ν = −2ρ`, the parameter `s = ½ + iρ`;
   the odd blocks `a ≥ 0 > b` of `plancherel_normalized` are written at `ν = 2ρ`, the equivalent representation, and
   `tieOutOddU` moves them to `−2ρ` by the K-diagonal unimodular intertwiner (`inner_principalSeries_odd_neg`).
5. **General F ∈ L².** On `L¹ ∩ L²` the coefficients are literal integrals; for general `F ∈ L²` the transform is
   the unique continuous extension (the principal-series coefficients are not square integrable, so the integral
   need not converge).

## 5. Sources not read

Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter II, and the normalisation constant of Rühl
(*The Lorentz Group and Harmonic Analysis*, 1970) are cited in the library for the Plancherel theorem of SL(2,ℝ);
this card did not read them, and the comparison with them is pending.

## 6. Open, until the pieces merge

- The transform `planT`, its linearity and `norm_sq_planT`: queued, not on `main` when this card was written.
- `planT_surjective`: proven under three explicit hypotheses, `CoshApproxIter` (now discharged on `main` by
  `exists_cosh_cutoff_approx_iter`, see `coshApproxIter`) and the surjectivity of the odd block isometries
  `sameBlockIso` and `oppBlockIso` (in progress). The unconditional statement is open.
- The equivariance theorems for `regRep` and `regRepR` (`tieOutEven_regRep` and the others above): queued. Their
  combination into `planT (regRep h F) = planU h (planT F)` and `planT (regRepR h F) = planUR h (planT F)` with the
  actions `planU`, `planUR` on `planH` is open.
- HA3 m2 does not tick until the unconditional surjectivity and both intertwinings are on `main`.

## 7. Trust checks

- **Axioms.** MEASURED (2 Dec 2026, `lake env lean`, `#print axioms`): `plancherel_normalized`,
  `plancherel_normalized_L2`, `norm_sq_planT`, `planT_surjective` give `[propext, Classical.choice, Quot.sound]`.
- **Non-vacuity.** The hypotheses of `plancherel_normalized` hold for every continuous compactly supported `f`.
- **Numerics.** An independent numeric check of the formula on K-finite test functions is in progress elsewhere; this
  card does not report it.

## 8. One question for the reviewer

Is `planH` with the actions `planU`, `planUR` the direct integral of Kitaev's (79)–(80) restricted to SL(2,ℝ)
(μ ∈ {0, ½}), with the measure carried by the normalisation of section 4, item 2?
