# Statement card: for Λ = 0 and n ≠ 2 the vacuum Einstein equations are Ricci flatness (LL-0004)

| | |
|---|---|
| Result | `Lightlike.vacuum_iff_ricci_eq_zero`, entry LL-0004 (area GR, milestone GE10 item p1) |
| File | `Lightlike/GR/Einstein.lean`, line 124 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity* (1997), arXiv:gr-qc/9712019, §4, eqs. (4.44)-(4.45) (p. 111) and (4.53) (p. 112) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §4 from eq. (4.43) to (4.45) and the paragraph containing (4.53)) and the Lean file named above (statement read, not the proof) |

## 1. The source, word for word

(§4, p. 111.)

> To answer this, note that contracting both sides of (4.43) yields (in four dimensions) R = −κT, (4.44) and using this we can rewrite (4.43) as R_µν = κ(T_µν − ½ T g_µν). (4.45) This is the same equation, just written slightly differently.

(p. 112.)

> Even in vacuum, where we set the energy-momentum tensor to zero, the resulting equations (from (4.45)) R_µν = 0 (4.53) can be very difficult to solve.

## 2. The Lean statement, verbatim

```lean
theorem vacuum_iff_ricci_eq_zero (hn : n ≠ 2) {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) :
    IsVacuumSolution 0 g U ↔ ∀ x ∈ U, ∀ μ ν, ricci g μ ν x = 0
```

in `namespace Lightlike`, with `IsVacuumSolution Λ g U := IsCoordMetric g U ∧ ∀ x ∈ U, ∀ μ ν, einsteinTensor g μ ν x + Λ * g x μ ν = 0` and `einsteinTensor g μ ν x = ricci g μ ν x − ½ scalarCurvature g x · g x μ ν`.

## 3. Dictionary

| Lean | Carroll |
|---|---|
| `IsVacuumSolution 0 g U` | G_µν = 0 on U, i.e. (4.43) with T_µν = 0 |
| `ricci g μ ν x = 0` | R_µν = 0, (4.53) |
| `n` | the dimension; Carroll: four |

## 4. Differences from the source

1. **Every dimension n ≠ 2** (kind: stronger). Carroll's step goes through the trace (4.44) "in four dimensions". Lean proves the equivalence in every dimension `n ≠ 2`: the trace of `G_µν = 0` gives `(1 − n/2) R = 0`, so `R = 0` and then `R_µν = 0`.
2. **Coordinates on an open set of ℝⁿ** (kind: scope). The statement is for coordinate metrics on `U ⊆ ℝⁿ` (`IsCoordMetric`: smooth, symmetric, invertible).
3. **Reading caveat.** The text was read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **`hn : n ≠ 2`.** In dimension 2 every metric has `G_µν = 0` (the Einstein tensor vanishes identically), while `R_µν = (R/2) g_µν` need not vanish; the equivalence fails.
- **`hg`.** The trace argument uses the inverse metric; with a junk inverse the computation is meaningless.
