# Statement card: linearization of the RG flow and the one-loop Wilson–Fisher point (FT4 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone FT4 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Source | B. Delamotte, arXiv:cond-mat/0702365, §2.5.3; P. C. Hohenberg and A. P. Krekhov, Phys. Rep. 572 (2015), arXiv:1410.7285, §V.E, eqs. (5.50)–(5.57); cross-check for the coefficient: J. Levy, arXiv:2605.01585, eqs. (12.94)–(12.97) |
| Card written | 2 Dec 2026, from the arXiv PDFs of all three (text extracted; the passages below read). The correction of the source locations in `docs/tasks/sources.yaml` is parked until arXiv verification works again |

## 1. The source, word for word

Delamotte §2.5.3: the exponent ν "is the inverse of the positive eigenvalue of the flow at the fixed point".

Hohenberg–Krekhov §V.E: the flow "da/dl = 2a + c_a b(1 − a) + O(b²), db/dl = εb − c_b b² + O(b³)" (5.50), "with explicit
expressions for c_a and c_b in terms of ε and n". The fixed points are the Gaussian one, a* = b* = 0 (5.52), and "the
Wilson-Fisher fixed point b* = ε/c_b, a* = −c_a b*/(2 − c_a b*)" (5.53). The linearization is (5.55); at the
Gaussian point "λ₂ = 2 = ν^{−1}" (5.56).

Levy (12.94)–(12.97), stated there without derivation of the coefficient: "dg/dℓ = εg − 3g²", "g* = ε/3",
"y_t = 2 − ε/3 + O(ε²)", "ν = 1/y_t ≈ 1/2 + ε/12".

## 2. The intended Lean statements

- m1: for a C¹ vector field β on ℝⁿ with a zero g* where Dβ(g*) is hyperbolic: the critical exponents are the
  eigenvalues of Dβ(g*), the relevant directions are those with positive real part, and ν = 1/λ_max with λ_max
  the largest positive eigenvalue. The local behaviour is governed by the linearization (DS1, or Hartman–Grobman
  where it is needed).
- m2: the one-loop flow da/dl = 2a + c_a b(1 − a), db/dl = εb − c_b b², with the explicit one-loop φ⁴ values of
  c_a and c_b for N = 1 named in the docstring, has the Gaussian point and the Wilson–Fisher point
  b* = ε/c_b, which is hyperbolic for small ε > 0.
- t1: at the Wilson–Fisher point, ν = 1/2 + ε/12 + O(ε²) for N = 1. t2: at the Gaussian point, ν = 1/2.

## 3. Differences

Hohenberg–Krekhov leave c_a, c_b implicit. The value ν = 1/2 + ε/12 is in the cited material only in Levy, who
states the one-loop coefficient without proof. The Lean statement has to fix c_a and c_b with a source for
them, or derive them from FT3's one-loop integrals; the docstring names which.

## 4. Conjecture check

Not a conjecture: the Wilson–Fisher result is published and classical. Its explicit form in an openly readable
source is weak (Levy), and a textbook comparison (Kardar; Peskin–Schroeder; Zinn-Justin) is pending.
