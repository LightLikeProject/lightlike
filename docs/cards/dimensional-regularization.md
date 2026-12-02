# Statement card: one-loop integrals in dimensional regularization (FT3)

| | |
|---|---|
| Result | not written yet: the milestone FT3 (v2.0); its checklist is to be written |
| Files | to be chosen by the stream, on Mathlib's `Complex.Gamma` and `Meromorphic` |
| Source | S. Weinzierl, *The art of computing loop integrals*, arXiv:hep-ph/0604068, §2.2 (cited), with §2.4.5 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; §2.2 and the start of §2.4.5 read) |

## 1. The source, word for word

§2.2: "Within dimensional regularisation one replaces the four-dimensional integral over the loop momentum by an
D-dimensional integral, where D is now an additional parameter, which can be a non-integer or even a complex number.
We consider the result of the integration as a function of D". The D-dimensional integral is fixed by linearity
(2.13), translation invariance (2.14), scaling ∫dᴰk f(λk) = λ^{−D} ∫dᴰk f(k) (2.15), rotation invariance (2.16),
and the Gaussian normalisation (2.17). §2.4.5: the Gamma and Beta functions "are used within dimensional
regularisation to continue the results from integer D towards non-integer values".

The explicit massive tadpole π^{d/2} Γ(1 − d/2) m^{d−2} (Euclidean) was not located in the parts read. It is the
standard consequence of (2.17) and the radial integration (PROXY).

## 2. The intended Lean statements

- m1: for ν > 0 and m > 0, the Euclidean one-loop integral I_ν(d) = ∫_{ℝ^d} dᵈk (k² + m²)^{−ν}, defined for
  0 < d < 2ν, equals π^{d/2} Γ(ν − d/2)/Γ(ν) · m^{d−2ν}. The right side extends to a meromorphic function of d ∈ ℂ,
  with simple poles exactly at d = 2ν + 2j, j ∈ ℕ, where Γ(ν − d/2) has its poles.
- t1: ν = 1 gives the tadpole π^{d/2} Γ(1 − d/2) m^{d−2}, with poles at d = 2, 4, 6, ….

## 3. Differences

"One-loop Euclidean integrals as meromorphic functions of d" needs a definition at non-integer d. The intended
statement defines the integral where it converges (real 0 < d < 2ν, in radial form) and continues it. This is
Weinzierl's continuation through Γ, not an axiomatic D-dimensional integral (2.13)–(2.17); the docstring says so.

## 4. Conjecture check

Not a conjecture: standard and published (the continuation is §2.4.5 of the source; the tadpole value is PROXY,
see §1).
