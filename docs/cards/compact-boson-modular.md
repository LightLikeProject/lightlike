# Statement card: modular invariance of the compact boson, and Jacobi's θ₃⁴ = θ₂⁴ + θ₄⁴ (CF4 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone CF4 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Files | to be chosen by the stream, on Mathlib's `ModularForm.eta`, `jacobiTheta`, `jacobiTheta₂` |
| Source | Di Francesco–Mathieu–Sénéchal, chapter "Modular Invariance" (cited, not read: no open copy); cross-check: P. Ginsparg, arXiv:hep-th/9108028, §7.6, eq. (7.37), and §8.1, eqs. (8.5)–(8.7) |
| Card written | 2 Dec 2026, from the arXiv PDF of Ginsparg (text extracted; the cited equations read). The comparison with DMS is pending |

## 1. The source, word for word

Ginsparg §8.1: the circle partition function, "Z_circ(r) = (1/|η|²) Σ_{n,m=−∞}^{∞} q^{p_L²/2} q̄^{p_R²/2}" (8.7),
with "p_{L,R} = m/2r ± nr". Its modular invariance is verified "from the modular transformation property
(7.33) of η". Duality: "Z_circ(r) = Z_circ(1/2r)".

Ginsparg §7.6, eq. (7.37): "ϑ₃⁴ − ϑ₄⁴ − ϑ₂⁴ = 0".

## 2. The intended Lean statements

- m1: for r > 0, `Zcirc r τ = (1/|η(τ)|²) Σ_{m,n ∈ ℤ} q^{p_L²/2} q̄^{p_R²/2}` with q = e^{2πiτ} and
  p_{L,R} = m/(2r) ± n r, the series converges absolutely on the upper half-plane, and
  `Zcirc r (τ + 1) = Zcirc r τ` and `Zcirc r (−1/τ) = Zcirc r τ`.
- m2: `jacobiTheta₃ τ ^ 4 = jacobiTheta₂ τ ^ 4 + jacobiTheta₄ τ ^ 4` for Im τ > 0, in Mathlib's normalisations
  (θ₃(τ) = Σ q^{n²/2}, and so on; the normalisation of each θ is named in the docstring).
- t1: `Zcirc r = Zcirc (1/(2r))` (Ginsparg's units; "R ↔ 1/R in the stated units" of the milestone).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| r ↔ 1/2r, p_{L,R} = m/2r ± nr | "R ↔ 1/R in the stated units" | A choice of units: with R = √2 r, the duality is R ↔ 1/R. The statement fixes the units. |
| ϑ₃⁴ − ϑ₄⁴ − ϑ₂⁴ = 0 | θ₃⁴ = θ₂⁴ + θ₄⁴ | Equal. In progress upstream: Mathlib #46565 (Jacobi's identity), #46546, #46550. |

## 4. Conjecture check

Not a conjecture: both claims are published (Ginsparg (7.37) and (8.5)–(8.7), read).
