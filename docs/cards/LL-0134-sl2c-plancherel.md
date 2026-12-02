# Statement card: the Plancherel formula of SL(2,ℂ) (LL-0134)

| | |
|---|---|
| Result | `Lightlike.Lorentz.plancherel`, entry LL-0134 (milestone HA2 item m1), with the trace forms `plancherel_trace`, `plancherel_trace_perezRovelli`, `plancherel_trace_ruhl` |
| File | `Lightlike/Lorentz/Plancherel.lean` |
| Sources | Perez–Rovelli, arXiv:gr-qc/0011037v1, Appendix A, (A6)–(A16); Simão, arXiv:2405.01360, App. B.3 and (B.3.1), quoting Rühl; Gelfand–Graev–Vilenkin (1966), cited by the HA2 milestone |
| Card written | 2 Dec 2026, from the Lean file (read) and the source quotations of the HA2 review (`docs/notes/ha2-factor-four.md`, section Independent review, 26 Nov 2026), whose reader read Perez–Rovelli and Simão at the cited places; this card did not re-read them |

## 1. The source statements

Perez–Rovelli, App. A, as quoted in the HA2 review:

> (A10) `F(n,ρ) = ∫ f(g) T_{n,ρ}(g) dg`; (A11) `f(g) = (1/(8π⁴)) Σ_n ∫ Tr[F(n,ρ) T_{n,ρ}(g⁻¹)] (n² + ρ²) dρ`; (A16) `δ(g) = (1/(8π⁴)) Σ_n ∫ Tr[T_{n,ρ}(g)] (n² + ρ²) dρ`,

with the principal series (A6) `T_{nμ}(g)φ(z) = (βz+δ)^{(μ+n)/2−1}(β̄z̄+δ̄)^{(μ−n)/2−1} φ((αz+γ)/(βz+δ))`, `μ = iρ`, on
`L²(ℂ)` with (A7) `(φ, ψ) = ∫ φ̄ψ dz`, and the Haar measure (A8) `dg = (i/2)³ dβ dγ dδ/|δ|²`. The range of `n` and `ρ`
is not stated.

Simão, App. B.3, quoting Rühl: `f(1) = ½ ∫_ℝ dρ Σ_ν (ν² + ρ²) Tr D^χ(∫ dg f(g) D^χ(g))` with (B.3.1)
`dg = (2π)⁻⁴ |a₂₂|⁻² Da₁₂ Da₂₁ Da₂₂`, `Dz = (i/2) dz∧dz̄`.

## 2. The Lean statement, verbatim

```lean
theorem plancherel {f : SL2C → ℂ} {F : P2 → ℂ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    (hfF : ∀ g : SL2C, f g = F (toArr g)) :
    (∀ (n : ℤ) (ρ : ℝ) (z : ℂ), Integrable fun z' => ‖psKernel n ρ f z' z‖ ^ 2) ∧
    (∀ (n : ℤ) (ρ : ℝ), Integrable fun z => ∫ z', ‖psKernel n ρ f z' z‖ ^ 2) ∧
    (∀ n : ℤ, Integrable fun ρ : ℝ =>
      ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2) ∧
    HasSum (fun n : ℤ => ∫ ρ : ℝ,
      ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2)
      (16 * Real.pi ^ 4 * ∫ g, ‖f g‖ ^ 2 ∂haarC)
```

The trace form in Perez–Rovelli's variables (`σ = 2ρ`):

```lean
theorem plancherel_trace_perezRovelli {F : P2 → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) :
    (∀ n : ℤ, Integrable fun σ : ℝ =>
      ((n : ℂ) ^ 2 + (σ : ℂ) ^ 2) * ∫ z, prKernel n σ (fun g => F (toArr g)) z z) ∧
    HasSum (fun n : ℤ => ∫ σ : ℝ,
      ((n : ℂ) ^ 2 + (σ : ℂ) ^ 2) * ∫ z, prKernel n σ (fun g => F (toArr g)) z z)
      (32 * Real.pi ^ 4 * F (mat2 1 0 0 1)) ∧
    F (mat2 1 0 0 1) = (32 * (Real.pi : ℂ) ^ 4)⁻¹ * ∑' n : ℤ, ∫ σ : ℝ,
      ((n : ℂ) ^ 2 + (σ : ℂ) ^ 2) * ∫ z, prKernel n σ (fun g => F (toArr g)) z z
```

and in Rühl's form (`plancherel_trace_ruhl`): `F(1) = ½ Σ_ν ∫ (ν² + σ²) (2π)⁻⁴ ∫ prKernel (−ν) σ … z z dσ`.

## 3. Dictionary

| Lean | Meaning | Perez–Rovelli / Rühl |
|---|---|---|
| `SL2C`, `toArr`, `P2` | SL(2,ℂ) and its embedding in the 2 × 2 complex arrays | the group |
| `haarC` | the Haar measure of SL(2,ℂ), `d²β d²γ d²δ/|δ|²` in the Bruhat chart (`HaarChart.lean`) | (A8), read with `(i/2) dβ∧dβ̄ = d Re β d Im β` |
| `psKernel n ρ f` | the integral kernel of `π_{n,ρ}(f) = ∫ f(g) π_{n,ρ}(g) dg` on `L²(ℂ, d²z)` | the kernel of `F(n, ρ)` (A10), (A12)–(A15) |
| `prKernel n σ` | the same kernel at Perez–Rovelli's parameter `σ = 2ρ` | `T_{n, iσ}` of (A6) |
| `n ∈ ℤ`, `ρ ∈ ℝ` | all principal-series labels, each pair once with its equivalent `(−n, −ρ)` | range not stated in PR |

## 4. Differences from the source

1. **The constant** (kind: CORRECTION; the HA2 review item r1 records it as a misprint in the source). Perez–Rovelli print
   `1/(8π⁴)` in (A11) and (A16); the library proves `1/(32π⁴)` in their variables (`plancherel_trace_perezRovelli`),
   which is Rühl's `½ · (2π)⁻⁴` as quoted by Simão. The independent check of the HA2 review (K-biinvariant
   `f = exp(−a|g|²)`, `n = 0` sector) gives `1.000000 F(1)` with `1/(32π⁴)` and `4.000000 F(1)` with the printed
   constant over `σ ∈ ℝ`; neither the range of σ (at most a factor 2) nor the `(i/2)³` of (A8) (a factor 8) explains
   the 4.
2. **The parameter** (kind: CONVENTION). The library's `ρ` is half of Perez–Rovelli's (`σ = 2ρ`), hence the weight
   `n² + 4ρ²` in `plancherel` and `n² + σ²` in the trace form.
3. **The class of functions.** `f` is the restriction of a smooth compactly supported function on the arrays; the
   formula is not extended to all of `L²(SL(2,ℂ))` in this result, and no surjectivity onto a direct integral is stated.
4. **Integrability stated.** The first three conjuncts say that every integrand is integrable, so no term of the sum
   is a junk value.

## 5. Sources not read

Rühl's book is quoted through Simão only; Gelfand–Graev–Vilenkin (the HA2 source in `docs/tasks/sources.yaml`) was not
read for this card; the comparison with them is pending.

## 6. Trust checks

- **Axioms.** The repository's axiom audit covers every declaration of the library; this card did not re-run it.
- **Independent numerics.** The HA2 review's derivation (Bruhat-chart integral of (A8) giving the polar constant 4π³
  to ratio 1.00001; spherical function `sin(σr/2)/((σ/2) sinh r)` to 8 digits; the constant above) is numerical
  evidence, not proof.
- **Wrong-model test.** `spherical_plancherel_wrong_density` (`SphericalPlancherelTests.lean`) shows that a wrong
  density in the spherical form fails.

## 7. One question for the reviewer

Is the reading of (A8) with `(i/2) dβ∧dβ̄ = d Re β d Im β` the one Perez–Rovelli intend, so that their `dg` is the
library's `haarC` and the factor 4 is a misprint rather than a different normalisation of the Haar measure?
