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

**Missing.** The n^{−3/2} asymptotics of Z_n for a critical offspring law of finite variance (γ = 1/2) and the
extinction of subcritical Galton–Watson trees are not yet formalized.

## Lean References

1. Lightlike/RandomGeometry/GaltonWatson/Lagrange.lean - `RandomGeometry.forestSum_eq`,
   `RandomGeometry.partitionFunction_eq`, `RandomGeometry.mem_trees`

## References

1. S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*,
   arXiv:1112.0510.
