# Statement card: exterior Schwarzschild is a Lorentzian vacuum solution (LL-0005)

| | |
|---|---|
| Result | `Lightlike.sch_isVacuumSolution` and `Lightlike.sch_isLorentzian`, entry LL-0005 (area GR, milestone GE10 item m2) |
| File | `Lightlike/GR/Schwarzschild.lean`, lines 112, 280, 312, 318 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity* (1997), arXiv:gr-qc/9712019, §7, eq. (7.29) (p. 170) and the derivation before it (pp. 169-170); the entry's second reference (Hawking–Ellis 1973) is a book and was not read for this card |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §7 from eq. (7.26) to the paragraph after (7.29)) and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§7, pp. 169-170.) After solving the vacuum equations for a spherically symmetric metric with an undetermined constant μ:

> We now have no freedom left except for the single constant µ, so this form better solve the remaining equations R₀₀ = 0 and R₁₁ = 0; it is straightforward to check that it does, for any value of µ.

> with the potential Φ = −GM/r. Therefore the metrics do agree in this limit, if we set µ = −2GM. Our final result is the celebrated Schwarzschild metric,

> ds² = −(1 − 2GM/r) dt² + (1 − 2GM/r)^{−1} dr² + r² dΩ². (7.29)

> This is true for any spherically symmetric vacuum solution to Einstein's equations; M functions as a parameter, which we happen to know can be interpreted as the conventional Newtonian mass that we would measure by studying orbits at large distances from the gravitating source. Note that as M → 0 we recover Minkowski space, which is to be expected.

(dΩ² = dθ² + sin²θ dφ² is the metric of the unit two-sphere, defined earlier in the notes.)

## 2. The Lean statements, verbatim

```lean
def schMetric : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y => diagonal (schD M y)
  -- diag(-(1-2M/r), (1-2M/r)⁻¹, r², r² sin²θ) in the coordinates (t, r, θ, φ)
def schU : Set (Fin 4 → ℝ) := {y | 2 * M < y 1 ∧ 0 < y 2 ∧ y 2 < π}

theorem sch_isVacuumSolution (hM : 0 < M) : IsVacuumSolution 0 (schMetric M) (schU M)

theorem sch_isLorentzian (hM : 0 < M) : IsLorentzianCoordMetric (schMetric M) (schU M)
```

in `namespace Lightlike`, with `IsVacuumSolution Λ g U := IsCoordMetric g U ∧ ∀ x ∈ U, ∀ μ ν, einsteinTensor g μ ν x + Λ * g x μ ν = 0` (`Lightlike/GR/Einstein.lean`, line 44).

## 3. Dictionary

| Lean | Meaning | Carroll |
|---|---|---|
| `y = (t, r, θ, φ)` | Schwarzschild coordinates | (t, r, θ, φ) |
| `M` | the mass parameter, units with G = 1 | GM |
| `schMetric M` | `diag(−(1 − 2M/r), (1 − 2M/r)⁻¹, r², r² sin²θ)` | (7.29) with dΩ² = dθ² + sin²θ dφ² |
| `schU M` | `r > 2M`, `0 < θ < π` | the exterior region, away from the coordinate axis |
| `IsVacuumSolution 0` | coordinate metric with `G_μν = 0` on `schU` | the vacuum Einstein equations (R_μν = 0 in four dimensions) |
| `IsLorentzianCoordMetric` | signature (−, +, +, +) on `schU` | Carroll's sign convention (−, +, +, +) |

## 4. Differences from the source

1. **Existence only, not uniqueness** (kind: scope). Carroll's sentence "This is true for any spherically symmetric vacuum solution" is Birkhoff's theorem; LL-0005 states only that (7.29) is a vacuum solution, not that every spherically symmetric vacuum solution is Schwarzschild.
2. **Exterior region and the axis** (kind: scope, stated in the docstring). Lean proves the equations for `M > 0` on `r > 2M`, `0 < θ < π`; the metric (7.29) is singular at `r = 2M` (a coordinate singularity, which Carroll discusses next) and the coordinates degenerate on the axis. The interior `0 < r < 2M` is not covered by this entry.
3. **Units** (kind: convention). Lean's `M` is Carroll's GM (G = 1).
4. **`G = 0` against `R_μν = 0`** (kind: representation, same content). Lean's equation is `G_μν + Λ g_μν = 0` with `Λ = 0`, equivalent in four dimensions to `R_μν = 0`; `IsCoordMetric` excludes junk solutions.
5. **Signature as a theorem** (kind: stronger). `sch_isLorentzian` proves the signature on `schU` by an explicit factorisation `g = Pᵀ η P`; Carroll takes it from the form of (7.29).
6. **Reading caveat.** The text was read from a PDF text extraction (the fractions of (7.29) were reassembled); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`hM : 0 < M`.** It fixes the exterior region `r > 2M > 0` on which `1 − 2M/r > 0`, so `g` is invertible and Lorentzian; for `M = 0` the metric is Minkowski space in spherical coordinates (Carroll's remark), which is covered by LL-0444 instead.
