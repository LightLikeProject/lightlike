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
together give #M_n = 2·3ⁿ(2n)!/(n!(n+2)!) [5] {2}. The pointing step is proven: a planar quadrangulation with
n faces has n + 2 vertices by Euler's formula, and relabellings act freely on rooted pointed maps, so there are n + 2
times as many rooted pointed quadrangulations as rooted ones [6].
A connected map has Euler characteristic at most 2: for a permutation σ and an involution τ, the cycles of σ, τ and
στ number at most the number of darts plus twice the number of components, proven by splitting off one
transposition of τ at a time [7]. By this bound a planar quadrangulation is bipartite: its double cover
(the edges change sheet) has Euler characteristic 4, so it is disconnected, and the sheets colour the vertices [8].
Tutte's bijection is proven: the quadrangulation of a map has one edge per corner, joining the vertex and the
face of the corner; it keeps the Euler characteristic and connectivity, and the map is recovered on the black
darts of the bipartition, so rooted planar maps with n edges and rooted planar quadrangulations with n faces
correspond [9]. Tutte's count therefore depends only on the Cori–Vauquelin–Schaeffer bijection, which is stated,
not yet proven.
Toward it, the contour of a labelled plane forest is encoded as a non-crossing chord diagram with labels, and
labelled forests with e edges correspond to valid labelled chord diagrams on 2e points [10]; a chord diagram
read as a one-face map is planar exactly when its chords do not cross, so the contour map of a plane tree is a
planar map with one face [11].
The closure of a labelled tree, read from a corner of least label, joins every corner to the next corner with
label one less (or to an extra vertex); each tree edge lies in one face of four arcs, given by the label steps
at its two ends, and the closure is a planar quadrangulation [12].
The Cori–Vauquelin–Schaeffer map sends a labelled tree and a sign to its closure, pointed at the extra vertex
and rooted at the arc of the root corner. The labels of the closure are its distances from the extra vertex,
so an isomorphism of rooted pointed closures is a rotation of the contour that keeps the root corner, and the
map is injective [13].
Conversely, in a pointed planar quadrangulation labelled by distances, every face has two arcs going down; joined
in pairs within faces and ordered around their starts, they form a map with at least n + 1 vertices that is
connected, so by the Euler bound it has one face: the contour of a tree whose closure is the quadrangulation.
So the map is a bijection, and Tutte's count of rooted planar maps follows [14].
With the pointing count and Tutte's bijection this gives Le Gall–Miermont's Corollary 5.6, that is
the count #M_n = #Q_n = 2·3ⁿ(2n)!/(n!(n+2)!) for n ≥ 1; at n = 3 it gives 54, which the rooted maps with Euler
characteristic 2 and connectivity dropped exceed [15].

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
6. Lightlike/RandomGeometry/PlanarMaps/Pointing.lean - `RandomGeometry.PlanarMap.cardPointedQuadrangulation`,
   `RandomGeometry.PlanarMap.card_pointed_eq_mul`, `RandomGeometry.PlanarMap.PreMap.numCycles_σ_of_quadrangulation`
7. Lightlike/RandomGeometry/PlanarMaps/EulerBound.lean - `RandomGeometry.PlanarMap.PreMap.euler_le_two`,
   `RandomGeometry.PlanarMap.numCycles_add_le`, `RandomGeometry.PlanarMap.numCycles_mul_swap_add_one`,
   `RandomGeometry.PlanarMap.not_sameCycle_mul_swap`
8. Lightlike/RandomGeometry/PlanarMaps/Bipartite.lean - `RandomGeometry.PlanarMap.PreMap.exists_bipartition`,
   `RandomGeometry.PlanarMap.numCycles_liftσ`, `RandomGeometry.PlanarMap.not_conn_sheets`
9. Lightlike/RandomGeometry/PlanarMaps/TutteMap.lean - `RandomGeometry.PlanarMap.mapsEquivQuadrangulations`,
   `RandomGeometry.PlanarMap.tutteCount_of_cvs`, `RandomGeometry.PlanarMap.PreMap.tutte`,
   `RandomGeometry.PlanarMap.PreMap.euler_tutte`, `RandomGeometry.PlanarMap.PreMap.isConnected_tutte_iff`
10. Lightlike/RandomGeometry/PlanarMaps/ChordForests.lean - `RandomGeometry.PlanarMap.LTree.forestsEquivChords`,
   `RandomGeometry.PlanarMap.LTree.forestChord_spec`, `RandomGeometry.PlanarMap.LTree.forestLabel_spec`,
   `RandomGeometry.PlanarMap.LTree.exists_forest`, `RandomGeometry.PlanarMap.LTree.forest_injective`
11. Lightlike/RandomGeometry/PlanarMaps/ChordTrees.lean - `RandomGeometry.PlanarMap.isPlanar_contourMap`,
   `RandomGeometry.PlanarMap.numCycles_chordσ`, `RandomGeometry.PlanarMap.nonCrossing_of_numCycles`,
   `RandomGeometry.PlanarMap.numCycles_chordσ_remove`, `RandomGeometry.PlanarMap.numCycles_of_intertwine`
12. Lightlike/RandomGeometry/PlanarMaps/CvsClosure.lean - `RandomGeometry.PlanarMap.Closure.Data.isPlanar_closure`,
   `RandomGeometry.PlanarMap.Closure.Data.isQuadrangulation_closure`, `RandomGeometry.PlanarMap.Closure.Data.faceFun_four`,
   `RandomGeometry.PlanarMap.Closure.Data.key_up`, `RandomGeometry.PlanarMap.Closure.Data.key_down`,
   `RandomGeometry.PlanarMap.Closure.Data.isConnected_closure`, `RandomGeometry.PlanarMap.Closure.Data.numCycles_σc`
13. Lightlike/RandomGeometry/PlanarMaps/CvsInj.lean - `RandomGeometry.PlanarMap.cvsMap_injective`,
   `RandomGeometry.PlanarMap.cvsMap`, `RandomGeometry.PlanarMap.Closure.Data.iso_rotation`,
   `RandomGeometry.PlanarMap.Closure.Data.isDistLabel`, `RandomGeometry.PlanarMap.IsDistLabel.unique`
14. Lightlike/RandomGeometry/PlanarMaps/CvsSurj.lean - `RandomGeometry.PlanarMap.cvsMap_bijective`,
   `RandomGeometry.PlanarMap.cvsMap_surjective`, `RandomGeometry.PlanarMap.cvsBijection`,
   `RandomGeometry.PlanarMap.tutteCount`, `RandomGeometry.PlanarMap.Opening.Lab.numCycles_succ`,
   `RandomGeometry.PlanarMap.Opening.Lab.firstRet_walk`, `RandomGeometry.PlanarMap.Opening.Lab.rmap_face`
15. Lightlike/RandomGeometry/PlanarMaps/CvsCount.lean - `RandomGeometry.PlanarMap.card_rootedPlanarMap`,
   `RandomGeometry.PlanarMap.card_rootedPlanarMap_three`, `RandomGeometry.PlanarMap.card_rootedPlanarMap_one_two_three`,
   `RandomGeometry.PlanarMap.formula_lt_card_rootedEulerTwo`

## References

1. S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*,
   arXiv:1112.0510.
2. J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, arXiv:1101.4856, §5.4.
