# Random geometry

## Abstract (Alpha)

This API collects results on random trees and the counting of weighted plane trees, the branched-polymer side of
random geometry. It proves the Lagrange inversion formula for the partition function of weighted plane trees.

## Content (Alpha)

Give a plane tree the weight ∏_v p(outdeg v) over its vertices. The weighted number of ordered forests of m trees with
n nodes in all is (m/n) [x^{n−m}] Φ(x)^n, Φ(x) = Σ p_k x^k, and so the rooted partition function of trees with n
nodes is Z_n = (1/n) [x^{n−1}] Φ(x)^n; for an offspring law this is the Otter–Dwass formula
P(|T| = n) = (1/n) P(S_n = n − 1) [1] {1}.

Plane trees and their Catalan count, with the square-root singularity of their generating function, are in
`Lightlike/GFT/CatalanAsymptotics/`.

A Galton–Watson tree with offspring law p is built from an array of independent offspring numbers; its generation
sizes have means m^k, so for mean offspring m < 1 it dies out, and is finite, almost surely [2]. The extinction
probabilities iterate the generating function f, P(Z_k = 0) is the k-th iterate of f at 0, and f(s) > s below 1 whenever m ≤ 1 and p is
not the point mass at 1, so the critical tree (m = 1) is finite almost surely too [2]; for p = δ₁ it never dies out.

**Missing.** The n^{−3/2} asymptotics of Z_n for a critical offspring law of finite variance (γ = 1/2) are not yet
formalized.

## Lean References

1. Lightlike/RandomGeometry/GaltonWatson/Lagrange.lean - `RandomGeometry.forestSum_eq`,
   `RandomGeometry.partitionFunction_eq`, `RandomGeometry.mem_trees`
2. Lightlike/RandomGeometry/GaltonWatson/Extinction.lean - `RandomGeometry.lintegral_gen`,
   `RandomGeometry.ae_extinct`, `RandomGeometry.ae_totalProgeny_lt_top`, `RandomGeometry.pgf`,
   `RandomGeometry.lintegral_pow_gen_succ`, `RandomGeometry.measure_gen_eq_zero`, `RandomGeometry.lt_pgf`,
   `RandomGeometry.ae_extinct_of_le_one`, `RandomGeometry.ae_totalProgeny_lt_top_of_le_one`,
   `RandomGeometry.gen_dirac_one`

## References

1. S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*,
   arXiv:1112.0510.
