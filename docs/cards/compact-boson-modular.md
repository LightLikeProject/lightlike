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

## 3a. Open-copy statement for m1 and t1 (Ginsparg), matches and differences

- P. Ginsparg, *Applied conformal field theory*, arXiv:hep-th/9108028, §8.1, eq. (8.7), read on the rendered page (p. 112):
  "Z_circ(r) = ∫ e^{−S} = (1/ηη̄) Σ_{n,m=−∞}^{∞} q^{½p_L²} q̄^{½p_R²}", with "p_{L,R} = p/2 ± w = m/2r ± nr", and the symmetry
  "r ↔ 1/2r" used in §8.
- Compared with the Lean in `Lightlike/HarmonicAnalysis/CompactBoson.lean` (the CF4 work, not yet on `main`):
  `bosonTerm r τ (m, n) = exp(πi(τ p_L² − τ̄ p_R²))`, which is q^{p_L²/2} q̄^{p_R²/2} with q = e^{2πiτ}; `compactBosonZ` divides the
  lattice sum by |η(τ)|², with Mathlib's `ModularForm.eta`; the sum is summable for r ≠ 0 and Im τ > 0 (`summable_bosonTerm`),
  which in ℂ is absolute convergence; `compactBosonZ_add_one` (r ≠ 0) and `compactBosonZ_S` (r > 0, Im τ > 0) give the
  invariance under τ ↦ τ + 1 and τ ↦ −1/τ, the second through Poisson summation (`bosonLattice_eq`), so not through a junk
  value of the sum; `compactBosonZ_dual` is r ↔ 1/(2r).
- Matches (8.7) term by term, in Ginsparg's units: the same p_{L,R}, the same prefactor 1/|η|², the same duality.
- Differs from the milestone's wording only in units: the milestone says "R ↔ 1/R in the stated units"; Ginsparg's duality is
  r ↔ 1/(2r), which is R ↔ 1/R for R = √2 r (α′ = 2), as the Lean module docstring states. Neither side is narrower.
- The comparison with Di Francesco–Mathieu–Sénéchal (registered, and named by the review item) stays pending: the book has no
  open copy, so its own units (its radius and its α′) are not compared. This section does not tick the review item.
- m2 (Jacobi's identity, Ginsparg (7.37)) is not compared here.

## 4. Conjecture check

Not a conjecture: both claims are published (Ginsparg (7.37) and (8.5)–(8.7), read).
