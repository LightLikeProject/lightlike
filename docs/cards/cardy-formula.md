# Statement card: Cardy's formula with Tauberian error control (CF5 m1, m2)

| | |
|---|---|
| Result | partly on `main`: `Lightlike.Tauberian.cardy_mz` (`Lightlike/Asymptotics/Tauberian/CardyRelative.lean`) is the counting form; the milestone CF5 (v2.0), items m1 and m2 |
| Source | B. Mukhametzhanov, A. Zhiboedov, *Modular invariance, tauberian theorems, and microcanonical entropy*, arXiv:1904.06359, §1.1 and eq. (1.8) |
| Card written | 2 Dec 2026, from the arXiv text (§§1.1–2 and eq. (1.8) read) and the Lean file above (read) |

## 1. The source, word for word

The integrated count, eq. (1.8): "F_ρ(Δ) ≡ ∫₀^Δ dΔ′ ρ(Δ′) = (1/2π)(3/(cΔ))^{1/4} e^{2π√(cΔ/3)} [1 + O(Δ^{−1/2})], Δ → ∞."

The microcanonical entropy is S_δ(Δ) ≡ log ∫_{Δ−δ}^{Δ+δ} dΔ′ ρ(Δ′), with ρ(Δ) ≡ Σ_O δ(Δ − Δ_O), a sum of delta
functions. After (1.8): the left side "is a discontinuous 'staircase-like' function. It is approximated by a
smooth function in the RHS of (1.8) with a bounded error term." The setting is a unitary 2D CFT at zero angular potential, Z(β) = Z(4π²/β), with a gap above
the vacuum. A chiral (one-half) formula is not stated in the part read.

## 2. The Lean statement on `main`, verbatim

```lean
theorem cardy_mz {σ : Measure ℝ} {v g C β₀ : ℝ} (H : SpectralHyp σ v g C β₀)
    (hmodC : ∀ z : ℂ, 0 < z.re → laplaceC σ z = laplaceC σ (4 * (Real.pi : ℂ) ^ 2 / z)) :
    ∃ K Δ₁ : ℝ, 0 ≤ K ∧ ∀ Δ : ℝ, Δ₁ ≤ Δ →
      |σ.real (Iic (Δ - v)) * (√(4 * π * √(4 * π ^ 2 * v * Δ)) * Real.exp (-(2 * √(4 * π ^ 2 * v * Δ)))) - 1| ≤
        K * Δ ^ (-(1 / 2 : ℝ))
```

With v = c/12, this is (1.8): the count up to Δ − c/12 over the right side tends to 1 with error O(Δ^{−1/2}).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| F_ρ(Δ), the integrated count (1.8); S_δ(Δ), the window count | "log ρ(Δ) ∼ 2π√(cΔ/3)" | **Difference** (reported to the maintainers): the source proves the count and the window forms, not a pointwise density. `cardy_mz` already proves the count form. |
| (none) | "2π√(ch/6) for one chiral half" | **Difference**: not in the cited source. |

## 4. Conjecture check: a conjecture as cited, with a truth check

Under the conjecture rule (`docs/tasks/milestones.md`, Conjectures), the done-when as written is stated in
none of its cited sources: the source proves the count and window forms, and has no chiral half. The
formula is Cardy's (1986, physics level, not cited here).

**Truth check (numerics, 2 Dec 2026).** The chiral free boson (c = 1) has ρ(h) = p(h), the partition numbers.
For n up to 4000, p(n) over the Hardy–Ramanujan value e^{π√(2n/3)}/(4√3 n) tends to 1: 0.956, 0.980, 0.986, 0.990,
0.993 at n = 100, 500, 1000, 2000, 4000. log p(n)/(2π√(n/6)) equals 1 − log(4√3 n)/(2π√(n/6)), which is 0.937
at n = 4000. The control is a non-modular spectrum, partitions into distinct parts: its ratio tends to 1/√2,
not 1 (MEASURED: the partition numbers computed exactly by the standard recurrence up to n = 4000). So the chiral formula holds for the count at
c = 1. As a pointwise statement about the density of a discrete spectrum, the done-when has no meaning. The
proposed restatement, to the count or window form of (1.8), is with the maintainers.
