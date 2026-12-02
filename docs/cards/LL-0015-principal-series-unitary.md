# Statement card: the principal series of SL(2,ℂ) is a unitary representation (LL-0015)

| | |
|---|---|
| Result | `Lightlike.Lorentz.principalSeries_mem_unitary` and `Lightlike.Lorentz.principalSeries_mul`, entry LL-0015 (area Lorentz, milestone HA1 item m1) |
| File | `Lightlike/Lorentz/PrincipalSeries.lean`, lines 223, 238, 247, 257 |
| Source | P. Martin-Dussaud, *A Primer of Group Theory for Loop Quantum Gravity and Spin-foams*, arXiv:1902.08439 (2019), §7.2 "Infinite irreps", eqs. (9)-(11) and the paragraph "Principal series" (pp. 61-62); the catalogue cites §7.3 ("Principal unitary series", p. 62 on), where the construction is reviewed |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §7.2 in full, pp. 61-62, and the opening of §7.3) and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§7.2, p. 61; the PDF text extraction drops overlines, so complex conjugation bars are restored below where the formula is otherwise not a representation, and marked [bar].)

> The infinite irreps of SL₂(ℂ) are parametrised by (m, ρ) ∈ ℤ × ℂ with Im ρ ⩾ 0 and ρ² ≠ −(|m| + 2n)², with n ∈ ℕ*. A realisation is given over the Hilbert space L²(ℂ) endowed with the scalar product ⟨φ|ϕ⟩ = (i/2) ∫_ℂ [bar]φ(ξ) ϕ(ξ) (1 + |ξ|²)^{−Im ρ} dξ d[bar]ξ, (9) and the action a · f(z) = (a₁₂ z + a₂₂)^{m/2 + iρ/2 − 1} [bar](a₁₂ z + a₂₂)^{−m/2 + iρ/2 − 1} f((a₁₁ z + a₂₁)/(a₁₂ z + a₂₂)). (10)

> 2. Not all the representations (m, ρ) are unitary. They are unitary in only two cases: when ρ ∈ ℝ (principal series); when m = 0 and iρ ∈ ]−2, 0[ (complementary series), provided another scalar product is chosen in the latter case (see below).

> 3. Among these infinite irreps, only the principal representations (ρ, m) and (−ρ, −m) are equivalent.

(p. 61-62):

> **Principal series.** When ρ ∈ ℝ, the scalar product over L²(ℂ) becomes the usual one (f₁, f₂) := (i/2) ∫_ℂ [bar]f₁(z) f₂(z) dz d[bar]z, (11) and the representation (ρ, m) ∈ ℝ × ℤ is unitary. The representations (ρ, m) and (−ρ, −m) are unitarily equivalent. They form the so-called principal series, parametrised by (ρ, m) ∈ ℝ × ℤ. This choice of parametrisation is not universal. Here is a table to translate between different authors: Naimark [33], GGV [17] (ρ, m); Rühl [46] (ρ_R, m_R) = (ρ, −m); GMS [18] (ρ_G, m_G) = (ρ/2, m); Rovelli-Vidotto [45], Barrett [6] (p, k) = (ρ/2, m/2).

## 2. The Lean statements, verbatim

```lean
noncomputable def principalSeries (n : ℤ) (ρ : ℝ) : ContRepresentation ℂ SL2C L2C

theorem principalSeries_mul (n : ℤ) (ρ : ℝ) (g h : SL2C) :
    principalSeries n ρ (g * h) = principalSeries n ρ g * principalSeries n ρ h

theorem principalSeries_norm (n : ℤ) (ρ : ℝ) (g : SL2C) (f : L2C) :
    ‖principalSeries n ρ g f‖ = ‖f‖

theorem principalSeries_mem_unitary (n : ℤ) (ρ : ℝ) (g : SL2C) :
    principalSeries n ρ g ∈ unitary (L2C →L[ℂ] L2C)
```

in `namespace Lightlike.Lorentz`, with `L2C := Lp ℂ 2 (volume : Measure ℂ)` (line 106) and the action (module docstring, and `mult`, line 49; `den`, `num`, `mob`, `Lightlike/Lorentz/Mobius.lean`, lines 43-49)

`(π(g) f)(z) = m(b z + d) · f((a z + c) / (b z + d))`, `g = [[a, b], [c, d]]`, `m(λ) = |λ|^{2iρ − 2} (λ/|λ|)^{n}`, i.e. `m(λ) = λ^{−1+iρ+k} λ̄^{−1+iρ−k}` with `k = n/2`.

## 3. Dictionary

| Lean | Meaning | Martin-Dussaud |
|---|---|---|
| `n : ℤ` | `n = 2k`, the SU(2) label doubled | m |
| `ρ : ℝ` | the continuous label | ρ/2 (his ρ is twice the library's: compare the exponents below) |
| `L2C`, `volume` on `ℂ` | `L²(ℂ)` for Lebesgue measure `dx dy` | L²(ℂ) with (i/2) dz d[bar]z = dx dy, (11) |
| `den g z = b z + d`, `num g z = a z + c` | for `g = [[a, b], [c, d]]` | a₁₂ z + a₂₂, a₁₁ z + a₂₁ |
| `mult n ρ λ = λ^{−1+iρ+n/2} λ̄^{−1+iρ−n/2}` | the multiplier | λ^{m/2 + iρ_MD/2 − 1} [bar]λ^{−m/2 + iρ_MD/2 − 1}: equal for n = m, ρ = ρ_MD/2 |
| `ContRepresentation ℂ SL2C L2C`, `principalSeries_mul`, `principalSeries_one` | a homomorphism into the continuous linear operators | "the representation (ρ, m)" |
| `principalSeries_mem_unitary`, `principalSeries_norm`, `principalSeries_inner` | each `π(g)` is unitary | "is unitary" (p. 62) |

## 4. Differences from the source

1. **Normalisation of ρ** (kind: convention). Matching the exponents of (10) with `mult` gives Martin-Dussaud's (m, ρ_MD) = (n, 2ρ). In his table this is the convention (p, k) = (ρ_MD/2, m/2) of Rovelli–Vidotto and Barrett, with p = ρ and k = n/2. The two descriptions are the same representations.
2. **Unitary, not irreducible** (kind: scope of this entry). Martin-Dussaud's statement is about irreps; LL-0015 states only that `principalSeries n ρ` is a representation by unitary operators. Irreducibility of the SL(2,ℂ) principal series is not part of this entry (the SU(2) decomposition is LL-0017).
3. **The equivalence (ρ, m) ≅ (−ρ, −m)** (kind: not stated). Remark 3 and the "Principal series" paragraph say the two are unitarily equivalent; Lean does not state it.
4. **Strong continuity** (kind: stronger; nothing to approve). Lean also proves that `g ↦ π(g) f` is continuous for every `f` (`continuous_principalSeries`, module docstring), which the source does not state.
5. **All labels** (no difference). Lean: every `n ∈ ℤ` and `ρ ∈ ℝ`, as in the source (ρ ∈ ℝ, m ∈ ℤ). The complementary series (m = 0, iρ ∈ ]−2, 0[, another scalar product) is not covered, and the source does not claim it is unitary for the scalar product (11).
6. **Location** (kind: citation). The statement of unitarity is in §7.2 (pp. 61-62); the catalogue entry cites §7.3, where the induced, homogeneous and projective realisations are reviewed. Both sections were opened; only §7.2 was read in full for this card.
7. **Reading caveat.** The text was read from a PDF text extraction, which drops the overline over the second factor of (10) and over the first argument of (9) and (11); they are restored here as [bar] because without them (9) and (11) are not Hermitian and (10) is not the standard multiplier. The rendered page was not compared.

## 5. Why each hypothesis is needed

- **`ρ : ℝ`.** For complex ρ the multiplier has norm `|λ|^{−2−2 Im ρ}` (`norm_mult_complex`) and the operators are not isometries of L²(ℂ) with Lebesgue measure; the source needs the weighted product (9) there.
- **`n : ℤ`.** The phase `(λ/|λ|)^n` must be single valued on ℂ^×.
- **Measure.** Unitarity is with respect to Lebesgue measure on ℂ, the change of variables of the Möbius map giving exactly the factor `|b z + d|^{−4}` that `|m|² = |λ|^{−4}` compensates.
