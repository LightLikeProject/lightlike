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
sizes have means m^k, so for mean offspring m < 1 it dies out, and is finite, almost surely [2].

For a critical offspring law of finite positive variance σ² and span d, the probability that the tree has n nodes is
asymptotic to d/√(2πσ²) n^{−3/2} for n ≡ 1 (mod d), and for general weights Z_n ∼ d/√(2πσ²) Φ(τ)ⁿ τ^{1−n} n^{−3/2}
(the exponent γ = 1/2 of branched polymers) [3]. The proof goes through a local limit theorem for the coefficients of
powers of a probability generating function, from their Fourier integral by dominated convergence [4].

A rooted planar map with n edges is a vertex permutation σ and a fixed-point-free edge involution α of 2n darts,
connected and of Euler characteristic 2, with a root dart, up to relabelling. A rooted connected map has no
automorphism, so #M_n · (2n)! = 2n times the number of labelled planar maps; #M_1 = 2 and #M_2 = 9; dropping
connectivity overcounts at n = 3 (a torus beside a sphere). There are 3ⁿ Cat_n labelled trees with n edges, and the
Cori–Vauquelin–Schaeffer bijection, the n + 2 choices of a pointed vertex and Tutte's map–quadrangulation bijection
together give #M_n = 2·3ⁿ(2n)!/(n!(n+2)!) [5] {2}; the three bijective steps are stated, not yet proven.

A Wigner matrix X_N has independent centred real entries Z_{ij}/√N (i < j) of variance 1/N, symmetric, with diagonal
Y_i/√N {3}. Its expected moments (1/N) E tr X_N^k should tend to the semicircle moments, C_{k/2} for even k and 0 for
odd k; for k = 1 and k = 2 they are 0 and 1 + (E Y₁² − 1)/N [6]. The general k is proven by the
expansion into closed words (wignerMomentsConverge), split into seven statements, all proven: the expansion, the vanishing of
words with an edge used once, a uniform bound, the vertex bound with its equality case, the weight and the
Catalan count of the tree words [7]. The count runs a depth-first stack machine along the word: tree words
are exactly its runs, and the runs of one Dyck word are counted by the choice of the new letters [8].

A Wishart matrix X Xᵀ/N, from a p × N array of i.i.d. centred entries of variance 1, has expected moments
(1/p) E tr (X Xᵀ/N)^k; they converge to the Marchenko–Pastur moments, the Narayana polynomials
Σ_{j=1}^k N(k, j) λ^{j−1}, when p/N → λ > 0. At k = 1 and k = 2 these are 1 and 1 + λ, not the
semicircle moments 0 and 1 [9]. The proof writes rows and columns as even and odd letters, so the Wishart entries
become Wigner entries and the seven statements apply [10]. The tree words then alternate between the two
alphabets and are counted by a two-alphabet stack machine [11]. The Dyck words are counted by their up-steps at
even positions: the Narayana numbers, from a reflection formula for nonnegative prefixes [12].

## Lean References

1. Lightlike/RandomGeometry/GaltonWatson/Lagrange.lean - `RandomGeometry.forestSum_eq`,
   `RandomGeometry.partitionFunction_eq`, `RandomGeometry.mem_trees`
2. Lightlike/RandomGeometry/GaltonWatson/Extinction.lean - `RandomGeometry.lintegral_gen`,
   `RandomGeometry.ae_extinct`, `RandomGeometry.ae_totalProgeny_lt_top`
3. Lightlike/RandomGeometry/GaltonWatson/Asymptotics.lean - `RandomGeometry.partitionFunction_isEquivalent`,
   `RandomGeometry.partitionFunction_isEquivalent_critical`
4. Lightlike/RandomGeometry/GaltonWatson/LocalLimit.lean - `RandomGeometry.localLimit`,
   `RandomGeometry.coeff_pow_eq_integral`, `RandomGeometry.norm_trig_lt_one`
5. Lightlike/RandomGeometry/PlanarMaps/Statements.lean - `RandomGeometry.PlanarMap.RootedPlanarMap`,
   `RandomGeometry.PlanarMap.card_rootedPlanarMap_mul`, `RandomGeometry.PlanarMap.card_rootedPlanarMap_one_two`,
   `RandomGeometry.PlanarMap.card_rootedEulerTwo_gt`, `RandomGeometry.PlanarMap.card_labelledTree`,
   `RandomGeometry.PlanarMap.tutteCount_of`
6. Lightlike/RandomGeometry/RandomMatrix/WignerMoments.lean - `RandomGeometry.Wigner.wignerMatrix`,
   `RandomGeometry.Wigner.WignerEntries.expMoment_two`, `RandomGeometry.Wigner.WignerEntries.tendsto_expMoment_two`,
   `RandomGeometry.Wigner.WignerMomentsConverge`
7. Lightlike/RandomGeometry/RandomMatrix/WignerWords.lean - `RandomGeometry.Wigner.ExpMomentWordExpansion`,
   `RandomGeometry.Wigner.VertexBound`, `RandomGeometry.Wigner.CardTreeWords`,
   `RandomGeometry.Wigner.cardTreeWords`, `RandomGeometry.Wigner.treeWordWeight`,
   `RandomGeometry.Wigner.wignerMomentsConverge`
8. Lightlike/RandomGeometry/RandomMatrix/TreeWords.lean - `RandomGeometry.TreeWords.card_treeWords`,
   `RandomGeometry.TreeWords.treePath_iff_run`, `RandomGeometry.TreeWords.card_runs`
9. Lightlike/RandomGeometry/RandomMatrix/WishartMoments.lean - `RandomGeometry.Wishart.WishartMomentsConverge`,
   `RandomGeometry.Wishart.mpMoment`, `RandomGeometry.Wishart.wishartMomentOne`,
   `RandomGeometry.Wishart.mpMoment_ne_semicircleMoment`
10. Lightlike/RandomGeometry/RandomMatrix/WishartWords.lean - `RandomGeometry.Wishart.wishartMomentsConverge`,
   `RandomGeometry.Wishart.WishartEntries.toWigner`, `RandomGeometry.Wishart.WishartEntries.wishartMoment_eq_sum`
11. Lightlike/RandomGeometry/RandomMatrix/AltTreeWords.lean - `RandomGeometry.TreeWords.card_altTreeWords`,
   `RandomGeometry.TreeWords.card_runsC`
12. Lightlike/RandomGeometry/RandomMatrix/NarayanaDyck.lean - `RandomGeometry.NarayanaDyck.card_dyck_evenUps`,
   `RandomGeometry.NarayanaDyck.card_prefixes`

## References

1. S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*,
   arXiv:1112.0510.
2. J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, arXiv:1101.4856, §5.4.
3. G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge University Press
   (2010), §2.1.
