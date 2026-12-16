# Constrained Hamiltonian systems

## Abstract (Alpha)

This API treats constrained Hamiltonian systems on a flat phase space `X × X`: first- and second-class constraints, the
Dirac bracket, the Dirac consistency algorithm with its termination, chart independence and chart gluing, the linear
coisotropic reduction, and the infinitesimal and local gauge structure (Faddeev–Popov, gauge directions, gauge orbits).
The Marsden–Weinstein reduction of a manifold by a free proper action at a regular value is not treated: there is no moment
map or quotient manifold in the library, and only the linear case is proved.

## Content (Alpha)

For constraint functions `φ_a` on `X × X`, with the Poisson bracket of Physlib, the bracket matrix is `C_ab = {φ_a, φ_b}`:
the constraints are first class when `C = 0` on the constraint surface and second class when `det C ≠ 0` there, and the Dirac
bracket is `{f, g} - Σ {f, φ_a} (C⁻¹)_ab {φ_b, g}` [1] {1}. `C` is antisymmetric, the Dirac bracket is antisymmetric and
vanishes against a constraint, a second-class set has an even number of constraints, and the reduced tangent space
has dimension `dim E - 2 dim(orbit)` for a linear action at a zero of the moment map [2]. For the particle on a circle the
constraints `|q|² - 1` and `⟨p, q⟩` are second class with reduced dimension `2`, and treating them as first class gives the
wrong count `0` [10]; these facts and the example are collected in one place [25].

The Dirac algorithm builds a chain of constraint surfaces by adding the consistency conditions. Under linear
independence of the gradients a regular stage has at most `dim E` constraint functions, and nested regular stages with
nonempty zero sets are constant from some stage on [3]; without regularity it need not terminate (`{x ≤ 1/(k+1)}` in `ℝ`).
The secondary constraints do not depend on the choice of the invertible block, for a first-order bracket and regular stages
[4] {2}; Physlib's Poisson bracket is first order, so for it no bracket hypothesis is needed [26]. Constant rank of the consistency matrix gives local admissibility only, and the local charts are glued into a
finite atlas, so that the surfaces are constant from stage `dim E + 1` and the consistency system is solvable on the
final surface [5]; with constant rank at every stage they are constant at every stage from `dim E + 1` on [27].

The form `σ` induced on `D^⊥/D` for an isotropic `D` is alternating and nondegenerate [6] {3}; this is the linear case of
Marsden–Weinstein. If the matrix `{G_a, φ_b}` of gauge-fixing functions with the constraints is invertible, the gauge
directions `X_{φ_b}` are independent and meet the slice tangent only in `0` [7]; the Hamiltonian fields of first-class
constraints are tangent to the constraint surface and `Ω`-orthogonal to its tangent directions [8], the tangent cone of a regular
constraint surface being the common kernel of the `dφ_b` [26]; and through every point of
the surface near `x₀` there is a gauge orbit, by Frobenius for a family involutive only on an invariant set [9] {2}.

Constraint counting at a point: with m independent constraints whose bracket matrix has rank r, the tangent space of the reduced phase space has dimension 2n − 2m + r [11].

The BF action `∫ tr(B ∧ F)` on an open set of ℝⁿ, for a matrix Lie algebra with nondegenerate trace pairing and `B` as
the dual bivector density: its field equations under compactly supported variations are `F = 0` and `d_A B = 0` [12] {4}.

The Chern–Simons density `ε^{μνρ} tr(A_μ ∂_ν A_ρ + (2/3) A_μ A_ν A_ρ)` on ℝ³ changes under a smooth gauge transformation
`A ↦ g⁻¹Ag + g⁻¹∂g` by a total derivative and `−8π²` times the winding number density, at every point [14] {5}, from
the algebra of the ε-contracted traces of matrix products [13]; in the abelian case the winding term vanishes [14].
For a gauge field of compact support and a gauge transformation equal to 1 outside a compact set, the
total derivative integrates to zero and the Chern–Simons action changes by `−8π²κN = −2πkN`, `N = ∫ w(g)` the winding
number [15] {5}. The hedgehog `cos f + i sin f x̂·σ`, with `f` from `−π` at the
origin to `0` outside a ball, satisfies these hypotheses and has winding number `1`; under it the action changes by
exactly `−8π²κ` [16]. Hence `exp(i S_CS)` is invariant under it for every such field exactly
when `4πκ` is an integer, and for the wrong level `κ = 1/(8π)` it changes sign [17] {5}. Toward the integrality of the winding number in general: for a map `f : E → E` differentiable on an open set, the critical values are null for every additive Haar measure, so every nonempty open set contains a regular value [31].

For a moment map `μ` of a symplectic Lie group action, the kernel of `dμ` at a point is the symplectic orthogonal
of the tangent space of the orbit through it [18] {3}.

A moment map of a symplectic Lie group action on a connected manifold is equivariant for an affine action of the
group whose linear part is the coadjoint action (Souriau), and the subgroup preserving a nonempty level set is the
isotropy group of its value under that action [18].

The Koszul complex of a smooth map `Φ : M → ℝᵏ` on a smooth manifold, with `0` a regular value, has the smooth chains
`Σ_S c_S e_S` and the contraction `(dc)_S = Σ_{i ∉ S} ε(i, S) Φ_i c_{S ∪ {i}}` with `d² = 0`; it is an acyclic resolution
of the smooth functions on `Φ⁻¹(0)`: exact in positive degrees, the smooth functions vanishing on `Φ⁻¹(0)` are the ideal
`(Φ₁, …, Φ_k)`, and every function on `Φ⁻¹(0)` that is locally the restriction of a smooth function is globally one
[19] {6}. For a Hamiltonian action, `Φ` is the moment map in a basis.

For a Lie algebra with a basis `e_1, …, e_n` over a commutative ring and any module `N`, the Chevalley–Eilenberg
differential on `Λ𝔤* ⊗ N`, the derivation with `d m = Σ_i c^i ⊗ e_i · m` and `d c^i = -½ f_{jk}^i c^j c^k`, squares to
zero [20] {6}; the proof is Cartan's formula `ι_i d + d ι_i = L_i` in the ghost Clifford algebra. For a Poisson
algebra `A` (for example the smooth functions on a symplectic manifold) and a linear `μ : 𝔤 → A` with
`{μ x, μ y} = μ [x, y]` (an equivariant moment map), the BRST complex `Λ𝔤* ⊗ Λ𝔤 ⊗ A` with `D = (-1)^c δ_K + δ_1`
squares to zero, where `δ_K e_i = μ(e_i)` is the Koszul differential and `δ_1` is the Chevalley–Eilenberg differential of
the module `Λ𝔤 ⊗ A` (adjoint action on `Λ𝔤`, `{μ x, ·}` on `A`) [21] {6}.
The ghost term `-Σ_i Σ_{j<k} f_{jk}^i c^j c^k ι_i` of `δ_1` cannot be dropped: for `su(2)` (`ℝ³` with the cross
product) and any Poisson algebra, `D'²(e_1)` without it has the coefficient `1` at `c^1 c^2 ⊗ e_2`, while on the model
`A = ℝ`, `{·,·} = 0`, `μ = 0` the full `D` squares to zero [22] {6}.
For `U(1)` acting on `ℝ²` by rotations with `μ = (x² + y²)/2 - c`, `c > 0`, on the smooth functions with the standard
Poisson bracket, `ω ↦ ω_{∅∅}|_{μ⁻¹(0)}` maps the degree-`0` cocycles of `D` onto the constants on the circle with kernel the
coboundaries, so `H⁰_BRST ≅ ℝ`, the invariant functions on `μ⁻¹(0)` [23] {6}.
For a Poisson bracket on the smooth functions of a finite-dimensional manifold `M`, an equivariant `μ : 𝔤 → C^∞(M)`
and `0` a regular value of `Φ = (μ b_i)_i`, `ω ↦ ω_{∅∅}|_{Φ⁻¹(0)}` maps the degree-`0` cocycles of `D` onto the functions
`f` with `{μ b_i, f} = 0` on `Φ⁻¹(0)`, with kernel the coboundaries, and is multiplicative for the product of `K`; `D` is
an odd derivation of that product. So `H⁰_BRST` is isomorphic, as an algebra, to the invariant functions on `Φ⁻¹(0)`
[24] {6}.

A level set of a regular value of a smooth map between finite-dimensional manifolds is a closed embedded
submanifold, of codimension the dimension of the target when nonempty, whose tangent space is the kernel of the
differential [28].

For the particle on a circle, the constraint map (|q|² − 1, ⟨p, q⟩) on ℝ² × ℝ² is smooth with zero set the
constraint surface, and 0 is a regular value of it; the surface is a 2-dimensional embedded submanifold on which
the symplectic form is nondegenerate [29].

A free smooth action of a Lie group on a manifold is infinitesimally free: the generator map X ↦ X#_x is injective
at every point; at each point a complement of the orbit directions gives a slice map G × S → M which is a
local diffeomorphism near (1, p) [30].

## Lean References

1. Lightlike/Gauge/Constraints.lean - `Gauge.phaseGrad`, `Gauge.gradForm`, `Gauge.poissonBracket_eq_gradForm`,
   `Gauge.isSymplecticForm_gradForm`, `Gauge.IsRegularConstraints`, `Gauge.IsFirstClass`, `Gauge.IsSecondClass`,
   `Gauge.reducedDim`, `Gauge.reducedDimAllFirstClass`, `Gauge.diracBracket`
2. Lightlike/Gauge/ConstraintsAPI.lean - `Gauge.bracketMatrix_transpose`, `Gauge.diracBracket_antisymm`,
   `Gauge.diracBracket_constraint`, `Gauge.even_of_isSecondClass`, `Gauge.finrank_orbit_add_momentTangent`,
   `Gauge.finrank_reducedTangent`
3. Lightlike/Gauge/DiracRegular.lean - `Gauge.card_le_finrank_of_regular`, `Gauge.exists_stable_of_regular`
4. Lightlike/Gauge/DiracChart.lean - `Gauge.Stage.chiFun_zero_iff_of_admissible`, `Gauge.Stage.consistent_iff_leftNull`,
   `Gauge.zeroSet_stages_eq`
5. Lightlike/Gauge/DiracGlue.lean - `Gauge.DiracAtlas`, `Gauge.DiracAtlas.final_consistent`,
   `Gauge.final_consistent_of_constantRank`
6. Lightlike/Gauge/ReducedForm.lean - `Gauge.reducedForm`, `Gauge.reducedForm_isAlt`, `Gauge.reducedForm_nondegenerate`, `Gauge.reducedForm_isRefl`
7. Lightlike/Gauge/FaddeevPopov.lean - `Gauge.fpMatrix`, `Gauge.linearIndependent_hamField_of_det_ne_zero`,
   `Gauge.eq_zero_of_mem_ker_of_det_ne_zero`
8. Lightlike/Gauge/GaugeFlow.lean - `Gauge.hamField`, `Gauge.pairing_hamField_eq_zero_of_firstClass`,
   `Gauge.gradForm_hamField_eq_zero`
9. Lightlike/Gauge/Orbits/GaugeOrbits.lean - `Gauge.exists_gauge_orbit`
10. Lightlike/Tests/Constraints.lean - `Gauge.circle_isSecondClass`, `Gauge.circle_wrong_count`
11. Lightlike/Gauge/ConstraintCount.lean - `Gauge.finrank_reducedTangentSpace`, `Gauge.finrank_reducedTangentSpace_eq_reducedDim`, `Gauge.finrank_tangentSub`, `Gauge.finrank_radical`
12. Lightlike/Gauge/ChernSimons/BF.lean - `Gauge.BF.bf_critical_iff`, `Gauge.BF.bfDensity`, `Gauge.BF.IsBFCritical`,
    `Gauge.BF.bf_critical_const`, `Gauge.BF.not_bf_critical_shearA`
13. Lightlike/Gauge/ChernSimons/TraceForms.lean - `Gauge.ChernSimons.epsSum`, `Gauge.ChernSimons.cubic`,
    `Gauge.ChernSimons.cubic_cyc`, `Gauge.ChernSimons.csForm_gauge`
14. Lightlike/Gauge/ChernSimons/Density.lean - `Gauge.ChernSimons.csDensity_gaugeTr`, `Gauge.ChernSimons.csDensity`,
    `Gauge.ChernSimons.chernSimons`, `Gauge.ChernSimons.gaugeTr`, `Gauge.ChernSimons.windingDensity`,
    `Gauge.ChernSimons.windingDensity_abelian`
15. Lightlike/Gauge/ChernSimons/LargeGauge.lean - `Gauge.ChernSimons.chernSimons_gaugeTr`,
    `Gauge.ChernSimons.chernSimons_gaugeTr_k`, `Gauge.ChernSimons.integral_dC_eq_zero`
16. Lightlike/Gauge/ChernSimons/Hedgehog.lean - `Gauge.ChernSimons.integral_windingDensity_basicMap`,
    `Gauge.ChernSimons.chernSimons_gaugeTr_basicMap`, `Gauge.ChernSimons.basicMap`,
    `Gauge.ChernSimons.windingDensity_basicMap`, `Gauge.ChernSimons.basicMap_eq_one`, `Gauge.ChernSimons.trace_quatToMat`,
    `Gauge.ChernSimons.integral_rsq_eq`
17. Lightlike/Gauge/ChernSimons/LevelQuantization.lean - `Gauge.ChernSimons.exp_chernSimons_basicMap_iff`,
    `Gauge.ChernSimons.exp_chernSimons_basicMap_wrong`, `Gauge.ChernSimons.not_quantised_wrong`
18. Lightlike/Gauge/Reduction/Basic.lean - `Gauge.Reduction.ker_mfderiv_moment_eq_orthogonal`,
    `Gauge.Reduction.affineEquivariance_levelStabilizer`,
    `Gauge.Reduction.isLocallyConstant_of_mfderiv_eq_zero`, `Gauge.Reduction.mfderiv_smul_infAction`
19. Lightlike/Gauge/BRST/KoszulResolution.lean - `Gauge.BRST.koszul_resolution`
20. Lightlike/Gauge/BRST/CEComplex.lean - `Gauge.BRST.ceD_ceD`
21. Lightlike/Gauge/BRST/BRSTSquare.lean - `Gauge.BRST.brstD_brstD`
22. Lightlike/Gauge/BRST/BRSTGhostTerm.lean - `Gauge.BRST.brst_ghost_term_needed`,
    `Gauge.BRST.brst_ghost_term_needed_model`
23. Lightlike/Gauge/BRST/BRSTU1.lean - `Gauge.BRST.brst_u1_degree_zero`
24. Lightlike/Gauge/BRST/BRSTDegreeZero.lean - `Gauge.BRST.brst_degree_zero`, `Gauge.BRST.brstD_brstMul`
25. Lightlike/Gauge/ConstraintsSummary.lean - (module documentation only: the constraint facts with the particle on a
    circle, `Gauge.circle_isSecondClass`)
26. Lightlike/Gauge/DiracPoissonChart.lean - `Gauge.physBr_eq_poissonForm`, `Gauge.zeroSet_stages_eq_physBr`,
    `Gauge.tangentCone_constraintSet_eq`, `Gauge.hamField_mem_tangentCone_of_firstClass`,
    `Gauge.gradForm_hamField_eq_zero_of_mem_tangentCone`
27. Lightlike/Gauge/DiracGlueAll.lean - `Gauge.final_consistent_of_constantRank_all`, `Gauge.DiracAtlas.lower`
28. Lightlike/Gauge/Reduction/LevelSet.lean - `Gauge.Reduction.regularLevelSet_isSubmanifold`,
    `Gauge.Reduction.regularLevelSet_isSubmanifold_vector`
29. Lightlike/Gauge/Reduction/Circle.lean - `Gauge.Reduction.circle_constraintMap_isRegular`,
    `Gauge.Reduction.ker_circleDiff`, `Gauge.Reduction.circle_reducedSpace_isSymplectic`
30. Lightlike/Gauge/Reduction/FreeAction.lean - `Gauge.Reduction.infAction_injective`,
    `Gauge.Reduction.sliceMap`, `Gauge.Reduction.exists_sliceChart`
31. Lightlike/Gauge/ChernSimons/RegularValues.lean - `Gauge.ChernSimons.addHaar_criticalValues_eq_zero`,
    `Gauge.ChernSimons.exists_regularValue_mem`

## References

1. M. Henneaux, C. Teitelboim, *Quantization of Gauge Systems*, Princeton University Press (1992), Chapter 1.
2. A. Wipf, *Hamilton's formalism for systems with constraints*, arXiv:hep-th/9312078, Sections 3.1, 3.3 and 5.2.
3. A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer (2001), Lemma 23.3.
4. J. C. Baez, *An introduction to spin foam models of BF theory and quantum gravity*, arXiv:gr-qc/9905087, Section 2.
5. G. V. Dunne, *Aspects of Chern–Simons theory*, arXiv:hep-th/9902115, Section 2.6, eqs. (55)–(59).
6. J. M. Figueroa-O'Farrill, T. Kimura, *Homological approach to symplectic reduction*, preprint (Leuven/Austin, 1991),
   https://webhomes.maths.ed.ac.uk/~jmf/Research/PVBLICATIONS/clbrst.pdf, Corollary 2.14 and (2.15), p. 12, sign (2.7); §3, (3.5)–(3.9), pp. 14–15; Theorem 3.18, p. 17; §4.
