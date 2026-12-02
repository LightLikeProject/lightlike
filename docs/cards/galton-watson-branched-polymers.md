# Statement card: plane trees, their generating function singularity, and γ = 1/2 for branched polymers (RN3)

| | |
|---|---|
| Result | partly on `main`: `catalan_isEquivalent`; the milestone RN3 (v2.0), whose checklist is to be written. Elsewhere (cite only): Tau Ceti `IsGaltonWatson`, `extinctionProb_eq_one_iff` |
| Source | S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*, arXiv:1112.0510 (cited at the Abstract), Theorem 17.11 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; Theorem 17.11 read) |

## 1. The source, word for word

Theorem 17.11: "Let w = (w_k), τ and σ² be as in Theorem 7.1, and let d := span(w). If ν ⩾ 1 and σ² < ∞, then, for
n ≡ 1 (mod d), Z_n ∼ d · c(Φ, τ) · Φ(τ)ⁿ τ^{1−n} n^{−3/2}". The text extraction shows Φ(τ)ⁿ τ^{1−n} n^{−3/2} and a
square-root prefactor; the prefactor c(Φ, τ) is to be read on the rendered page when the statement is written. The text before it: "in the critical case this probability
decreases as n^{−3/2} provided σ² < ∞".

## 2. The intended Lean statements

- m1: the generating function T(z) = Σₙ #{plane trees with n edges} zⁿ of plane trees counted by edges satisfies
  T = 1 + zT², so T(z) = (1 − √(1 − 4z))/(2z) near 0; it has its dominant singularity at z = 1/4, of square-root type, and
  the number of plane trees with n edges is the Catalan number, ∼ 4ⁿ n^{−3/2}/√π.
- m2: for a simply generated family with a weight sequence of the stated type (ν ≥ 1, σ² < ∞), Z_n ∼ C μⁿ n^{−3/2},
  so the string susceptibility exponent is γ = 1/2, in the convention Z_n ∼ C μⁿ n^{γ−2} (rooted).
- t2: a subcritical Galton–Watson tree is finite almost surely (Tau Ceti has `extinctionProb_eq_one_iff`).

## 3. Differences

"Exponent γ = 1/2" is the physicists' string susceptibility. It equals the n^{−3/2} law only in the rooted
convention Z_n ∼ μⁿ n^{γ−2}; the statement must fix the convention. This is ASSUMPTION about the milestone's intent,
and the review item checks it.

## 3a. Open-copy statements for m1 (Flajolet–Sedgewick, Janson), matches and differences

- P. Flajolet, R. Sedgewick, *Analytic Combinatorics* (the authors' free PDF), "An invitation to analytic combinatorics", p. 7
  (read): the Catalan generating function "C(z) := Σ_{n≥0} C_n z^n satisfies … C(z) = 1 + zC(z)²", so
  "C(z) = (1 − √(1 − 4z))/(2z)"; Figure 0.4 and the text after it: C has "a square-root singularity at z = 1/4", with
  C_n ∼ 4ⁿ/√(πn³).
- Janson, arXiv:1112.0510, Remark 2.2 and (2.1) (read): the number of ordered rooted trees with n nodes is the Catalan number
  C_{n−1} = (2n − 2)!/(n!(n − 1)!).
- Matches m1: singularity at z = 1/4 of square-root type, and the count ∼ 4ⁿ n^{−3/2}/√π.
- The indexing matches: Flajolet–Sedgewick's C(z) counts by edges (C = 1 + zC², C(z) = (1 − √(1 − 4z))/(2z)), as §2 and the
  RN3 checklist item m1 do. (An earlier version of §2 counted by vertices, T = z/(1 − T) = (1 − √(1 − 4z))/2 = zC; the
  singularity and the asymptotics are the same up to the shift n ↦ n + 1.)
- m2 (Janson, Theorem 17.11) is not compared here.

## 4. Conjecture check

Not a conjecture: Janson, Theorem 17.11, read (Otter; Meir–Moon; Kolchin; Drmota).
