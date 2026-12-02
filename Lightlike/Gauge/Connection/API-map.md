# Connections, curvature and holonomy on a trivial bundle

## Abstract (Alpha)

This API treats a connection on a trivial bundle over a normed space with values in a normed algebra (a gauge
potential of a matrix group), its curvature 2-form and its parallel transport, following Svetlichny's
*Preparation for Gauge Theory*. The curvature is normalised as in the source: `F(η, ξ) = dA(η, ξ) + [A(η), A(ξ)]`, and all statements are on the
open set of a trivialisation, where the source states them.

## Content (Alpha)

A connection is a one-form `A` on an open set `U` of a normed space `E` with values in a normed algebra `𝔄`, `C²` on
`U` (the local principal gauge potential of a trivialisation over `U`, Svetlichny p. 30 {1}), and its curvature is
`F(η, ξ) = dA(η, ξ) + [A(η), A(ξ)]` with `dA(η, ξ) = ∂_η A(ξ) - ∂_ξ A(η)`, the normalisation of eq. (62) {1}. The
curvature is antisymmetric, local, and for commuting values (the abelian case, `U(1)`) it is `dA` [1]. Parallel
transport along a segment solves `U' = -A(x + tξ)(ξ) U`, `U(0) = 1`; it exists for short legs and is unique [2]. A
pure gauge has trivial holonomy around the parallelogram [3], and for `U(1)` the holonomy of a uniform field is the
exponential of `-i` times the flux [4]. The transport around the parallelogram `x, x + εξ, x + εξ + εη, x + εη` is
`1 + ε² F(η, ξ) + O(ε³)` (eq. (62)) for `A` `C²` on all of `E` [5] and for `A` `C²` on an open `U ∋ x` in a space
with smooth bump functions [6]. Under the gauge transformation `A ↦ g A g⁻¹ - dg g⁻¹` (eq. (38)) the curvature
transforms as `F ↦ g F g⁻¹` (eqs. (63), (64)), on `U` and on overlaps `U ∩ V` [7]. On the trivial principal bundle the
connection 1-form `ω_{(x,h)}(ξ, L) = h⁻¹ (A(ξ) + L) h` (eq. (36)) satisfies (34) and the invariance (35), and its
pullbacks by sections are the gauge transforms of `A` [8]. The gauge group is the group of units of `𝔄`; gauge
transformations for a general Lie group are in the Lie connection API. On a `C¹` vector bundle over a manifold
(structure group `GL(F)`), `d + A_U` in each trivialization is a covariant derivative, (38) on the overlaps makes them
agree, and local potentials satisfying (38) are the representatives of a covariant derivative, unique on
differentiable sections [9]. For a Lie group `G` (Mathlib's `LieGroup`, modelled on a real Banach space without
boundary), a principal `G`-bundle `P` over a manifold `M` is glued from the pieces `U_i × G` along `(x, h) ↦ (x,
g_ij(x) h)` for transition maps with `g_ii = 1` and `g_jk g_ij = g_ik`; it is a `C^n` manifold modelled on `M × G`
when the `g_ij` are `C^n`, its local trivializations are `C^n`, and `G` acts on the right [10]. Local potentials `A_i`
satisfying (38) define, through the local forms (36), a connection form on the tangent spaces of `P` whose
representative in every trivialization is the given one; it is invariant (35), reproduces the Lie algebra on vertical
vectors (34), and is the only form with these representatives (Theorem 10, p. 31) [11]. When `G` and the transition
maps are `C^n` (`n ≥ 3`) and the potentials are `C^m` one-forms with `m + 1 ≤ n`, the form is a `C^m` section of
`Hom(TP, g)`, so smooth data give a smooth form [12]. Its kernel is a connection in the sense of horizontal subspaces:
with the projection `π : P → M`, the vertical subspaces `V_p = ker dπ_p` (the fundamental vectors) and the horizontal
subspaces `H_p = ker ω_p` are complementary, `ω` represents the vertical projection, the horizontal distribution is
invariant, `H_{p·k} = dR_k(H_p)`, and the horizontal part of a `C^m` vector field is `C^m` [13]. Over an open cover of
a normed space, the local curvatures (62) of potentials satisfying (38) obey the transition formula (63), `F_j =
Ad_{g_ij} F_i` on the overlaps [14]. For a representation `ρ` of `G` on a normed space `V`, the associated vector
bundle `P ×_ρ V` is the bundle with transition maps `ρ(g_ij)`, and potentials satisfying (38) induce on it a covariant
derivative whose representative in each trivialization is `d + r(A_i)`, `r = dρ_1` (eq. (39)), unique on
differentiable sections [15]. With the adjoint representation, by (63) the local curvatures are the representatives of
one antisymmetric 2-form with values in the adjoint bundle `P ×_Ad g`; the bracket is a continuous bilinear map, and
for `C^{m+1}` potentials the form is `C^m` in every trivialization [16].

Transport along a piecewise `C¹` path solves the same equation with right derivatives at the break points; it
exists, is unique and multiplies along concatenations [17]. The small-loop estimate holds with constants uniform on a
compact set of base points [18], and from it a flat connection has trivial holonomy around every parallelogram and
is path independent on triangles in a convex set where the curvature vanishes [19].

The fine chord polygons of a null-homotopy have trivial transport, and a chord differs from the arc it spans by
second order [20]; hence a connection flat on an open set has trivial holonomy on every piecewise `C¹` loop that is
null-homotopic there, and a connection flat everywhere on every piecewise `C¹` loop [21].

For an abelian connection the transport along a piecewise `C¹` path is the exponential of minus a primitive of
`A(γ)(γ')`; Green's theorem on the square turns the circulation around the boundary of a `C²` map of `[0, 1]²` into
the integral of the curvature, so the `U(1)` holonomy of `A = -i a` around a loop bounding such a square is
`exp(i · flux)`, which agrees with the uniform field computed on the parallelogram [22].

## Lean References

1. Lightlike/Gauge/Connection/Basic.lean - `Gauge.Connection`, `Gauge.curvature`, `Gauge.curvature_antisymm`,
   `Gauge.curvature_congr`, `Gauge.curvature_of_commute`
2. Lightlike/Gauge/Connection/Transport.lean - `Gauge.IsSegmentTransport`, `Gauge.exists_segmentTransport`,
   `Gauge.segmentTransport_unique`, `Gauge.IsSegmentTransport.eq_one_sub_integral`
3. Lightlike/Gauge/Connection/PureGauge.lean - `Gauge.pureGauge`, `Gauge.isSegmentTransport_pureGauge`,
   `Gauge.squareHolonomy_pureGauge`
4. Lightlike/Gauge/Connection/Abelian.lean - `Gauge.lineIntegral`, `Gauge.isSegmentTransport_abelian`,
   `Gauge.squareHolonomy_abelian`, `Gauge.uniformField`, `Gauge.squareHolonomy_uniformField`
5. Lightlike/Gauge/Connection/SmallLoop.lean - `Gauge.squareHolonomy_eq`
6. Lightlike/Gauge/Connection/Local.lean - `Gauge.IsSegmentTransport.congr`, `Gauge.exists_contDiff_eqOn_ball`,
   `Gauge.squareHolonomy_eq_of_contDiffOn`
7. Lightlike/Gauge/Connection/GaugeCovariance.lean - `Gauge.gaugeTransform`, `Gauge.curvature_gaugeTransform`,
   `Gauge.curvature_transition`
8. Lightlike/Gauge/Connection/Principal.lean - `Gauge.connectionForm`, `Gauge.connectionForm_vertical`,
   `Gauge.connectionForm_mul_right`, `Gauge.connectionForm_unitSection`,
   `Gauge.connectionForm_section_eq_gaugeTransform`
9. Lightlike/Gauge/Connection/BundleConnection.lean - `Gauge.localCov`, `Gauge.localCov_isCovariantDerivativeOn`,
   `Gauge.localCov_eq_of_mem`, `Gauge.exists_covariantDerivative_of_local`, `Gauge.covariantDerivative_eq_of_local`
10. Lightlike/Gauge/Connection/PrincipalGlue.lean - `Gauge.PrincipalCocycle`, `Gauge.PrincipalCocycle.mkCore`,
   `Gauge.PrincipalCocycle.total`, `Gauge.PrincipalCocycle.isOpenEmbedding_incl`, `Gauge.PrincipalCocycle.incl_eq_iff`,
   `Gauge.PrincipalCocycle.localTriv`, `Gauge.PrincipalCocycle.transition_eq`, `Gauge.PrincipalCocycle.isManifold`,
   `Gauge.PrincipalCocycle.isManifold_of_contMDiffOn`, `Gauge.PrincipalCocycle.contMDiffOn_localTriv`,
   `Gauge.PrincipalCocycle.contMDiffOn_localTriv_symm`, `Gauge.PrincipalCocycle.act`, `Gauge.PrincipalCocycle.act_incl`,
   `Gauge.PrincipalCocycle.localTriv_act`
11. Lightlike/Gauge/Connection/PrincipalConnection.lean - `Gauge.PrincipalCocycle.localForm`,
   `Gauge.PrincipalCocycle.IsCompatible`, `Gauge.PrincipalCocycle.localForm_transition`,
   `Gauge.PrincipalCocycle.connForm`, `Gauge.PrincipalCocycle.connForm_localTriv_symm`,
   `Gauge.PrincipalCocycle.connForm_unique`, `Gauge.PrincipalCocycle.connForm_act`,
   `Gauge.PrincipalCocycle.connForm_vertical`
12. Lightlike/Gauge/Connection/PrincipalSmooth.lean - `Gauge.tangentCoordChange_prod`,
   `Gauge.PrincipalCocycle.contMDiffAt_rightTrivial_coord`, `Gauge.PrincipalCocycle.contMDiffAt_adjointE_inv`,
   `Gauge.PrincipalCocycle.contMDiffAt_localForm_coord`, `Gauge.PrincipalCocycle.connForm_eq_of_mem`,
   `Gauge.PrincipalCocycle.connForm_contMDiffAt`, `Gauge.PrincipalCocycle.contMDiff_connForm`
13. Lightlike/Gauge/Connection/PrincipalHorizontal.lean - `Gauge.PrincipalCocycle.proj`,
   `Gauge.PrincipalCocycle.proj_act`, `Gauge.PrincipalCocycle.vertical`, `Gauge.PrincipalCocycle.horizontal`,
   `Gauge.PrincipalCocycle.isCompl_vertical_horizontal`, `Gauge.PrincipalCocycle.mem_vertical_iff`,
   `Gauge.PrincipalCocycle.vertProj`, `Gauge.PrincipalCocycle.vertProj_mem_vertical`,
   `Gauge.PrincipalCocycle.sub_vertProj_mem_horizontal`, `Gauge.PrincipalCocycle.horizontal_act`,
   `Gauge.PrincipalCocycle.contMDiffAt_fundamental`, `Gauge.PrincipalCocycle.contMDiffAt_horizontalPart`
14. Lightlike/Gauge/Connection/PrincipalCurvature.lean - `Gauge.lieCurvature_congr`, `Gauge.chart_form`,
   `Gauge.PrincipalCocycle.lieCurvature_transition`
15. Lightlike/Gauge/Connection/PrincipalAssociated.lean - `Gauge.PrincipalCocycle.assocCore`,
   `Gauge.PrincipalCocycle.assocCore_isContMDiff`, `Gauge.PrincipalCocycle.lieRep`,
   `Gauge.PrincipalCocycle.lieRep_adjointE`, `Gauge.PrincipalCocycle.lieRep_rightTrivial`,
   `Gauge.PrincipalCocycle.exists_assocCov`, `Gauge.PrincipalCocycle.assocCov_unique`
16. Lightlike/Gauge/Connection/PrincipalAdjoint.lean - `Gauge.PrincipalCocycle.adRep`,
   `Gauge.PrincipalCocycle.continuous_adRep`, `Gauge.PrincipalCocycle.adjointBundle`,
   `Gauge.PrincipalCocycle.curvatureForm`, `Gauge.PrincipalCocycle.localTriv_curvatureForm`,
   `Gauge.PrincipalCocycle.curvatureForm_antisymm`, `Gauge.PrincipalCocycle.chartMixed`,
   `Gauge.PrincipalCocycle.lieBrCLM`, `Gauge.PrincipalCocycle.lieBr_eq_lieBrCLM`, `Gauge.PrincipalCocycle.curvBilin`,
   `Gauge.PrincipalCocycle.curvBilin_apply`, `Gauge.PrincipalCocycle.contDiffOn_curvBilin`,
   `Gauge.PrincipalCocycle.contDiffOn_curvatureForm`

17. Lightlike/Gauge/Connection/PathTransport.lean - `Gauge.PiecewiseC1`, `Gauge.IsPathTransport`,
   `Gauge.exists_pathTransport`, `Gauge.pathTransport_unique`, `Gauge.IsSegmentTransport.isPathTransport`,
   `Gauge.pathConcat`, `Gauge.pathTransport_trans`
18. Lightlike/Gauge/Connection/SmallLoopUniform.lean - `Gauge.taylor_one_unif`, `Gauge.lipschitz_near_unif`,
   `Gauge.SmallU`, `Gauge.prod_legP_unif`, `Gauge.squareHolonomy_eq_unif`
19. Lightlike/Gauge/Connection/FlatParallelogram.lean - `Gauge.IsSegmentTransport.split`,
   `Gauge.IsSegmentTransport.rev_mul`, `Gauge.IsSegmentTransport.mul_rev`, `Gauge.grid_exchange`,
   `Gauge.holonomy_parallelogram_flat`, `Gauge.transport_triangle_flat`, `Gauge.transport_triangle_convex`

20. Lightlike/Gauge/Connection/FlatHomotopy.lean - `Gauge.chordPolygon_eq_one`, `Gauge.chord_step`,
   `Gauge.norm_sub_oprod_mul_le`
21. Lightlike/Gauge/Connection/FlatHolonomy.lean - `Gauge.holonomy_eq_one_of_flat_nullHomotopic`,
   `Gauge.holonomy_eq_one_of_flat`, `Gauge.piecePartition`

22. Lightlike/Gauge/Connection/AbelianPath.lean - `Gauge.IsPathTransport.eq_exp_of_primitive`,
   `Gauge.circulation_eq_flux`, `Gauge.u1Conn`, `Gauge.fieldStrength`, `Gauge.curvature_u1Conn`,
   `Gauge.holonomy_u1_eq_exp_flux`, `Gauge.uniformField_circulation_eq_flux`

## References

1. G. Svetlichny, Preparation for Gauge Theory, arXiv:math-ph/9902027 (1999), §4.5, Theorem 7 (associated bundles), p. 22; §4.6 pp. 26-31 (connections as horizontal subspaces, pp. 26-27 and 29;
   eqs. (34)-(38), Theorem 10; the induced connection on an associated bundle and eq. (39), p. 31)
   and pp. 40-43 (eqs. (60), (62)-(64); the transition formula (63) and the adjoint bundle, p. 42).
