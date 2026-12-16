# Planar dynamical systems

## Abstract (Alpha)

This API treats autonomous ordinary differential equations in the plane: the classification of hyperbolic
equilibria of planar linear systems by trace and determinant, with their stability; the ω-limit set of a bounded
forward orbit of a C¹ field; transversal sections at regular points and the monotone order of the crossings of an
orbit with a transversal, the topological core of the Poincaré–Bendixson theorem; and the linear centre, which has
no limit cycle.

## Content (Alpha)

For a real 2 × 2 matrix A, the equilibrium of ẋ = Ax is hyperbolic iff det A ≠ 0 and (tr A ≠ 0 or det A < 0); for a
hyperbolic A it is a saddle iff det A < 0, a node iff det A > 0 and tr² ≥ 4 det, and a focus iff det A > 0 and
tr² < 4 det, the type being defined by the eigenvalues; and it is asymptotically stable (every solution tends to 0)
iff tr A < 0 and det A > 0, otherwise some solution is unbounded [1] {1}. A saddle is never asymptotically stable [1].

For a C¹ field on a finite-dimensional real space, the ω-limit set of a bounded forward orbit is non-empty, compact,
connected and invariant: through each of its points runs a solution on the whole line that stays in it [2]. It is
Mathlib's `omegaLimit` of the curve [2]. The invariance uses a cut-off of the field and global solutions of globally
Lipschitz fields [2].

At a regular point of a continuous planar field there is a transversal segment, and a solution near it crosses the
line through it at most once, always in one direction [3]. A closed loop injective on a fundamental interval is a
continuous injective map of the circle [4], the form of the Jordan curve theorem of `Lightlike/PL/JordanCurve.lean`.
The orbit arc between two successive crossings of a set is simple [5]. For a C¹ planar field the orbit arc between
two successive crossings of a transversal and the segment back form a Jordan curve, and the successive crossings of
every orbit with a transversal are all one point (a closed orbit) or strictly monotone along the transversal [6], and they are constant exactly when the orbit is closed, the crossing times having no finite accumulation point while they move [14]
{1}.

A linear centre (tr A = 0, det A > 0) has only periodic solutions and no limit cycle [7] {1}.

A bounded forward orbit approaches its ω-limit set: the distance from it to the ω-limit set tends to 0 [8]. An orbit
of speed at most M that passes close enough to a point of a transversal crosses the transversal within a bounded time
close to that point, and in a bounded time window an orbit crosses a slightly smaller transversal only finitely
often [9]. Any three crossings of an orbit with a transversal are ordered weakly along it, so a transversal meets the ω-limit set
of a bounded forward orbit in at most one point [10]. Through every point of an ω-limit set free of equilibria runs a
periodic solution, and its orbit is the whole ω-limit set [11]. Together: the Poincaré–Bendixson theorem, a bounded
forward orbit of a C¹ planar field whose ω-limit set contains no equilibrium has as ω-limit set the orbit of a
non-constant periodic solution, and approaches it [12] {1}.

For every μ > 0 the van der Pol oscillator ẋ = y, ẏ = μ (1 − x²) y − x has a limit cycle: a non-constant periodic
solution whose orbit is the ω-limit set of a solution through a point off it [13] {1}. The proof applies the
Poincaré–Bendixson theorem with two barriers, a Liénard function that decreases where it is large and the energy
x² + y², which increases near the origin [13]. The hypothesis that the ω-limit set contains no equilibrium is needed:
for ẋ = −x a bounded orbit has the equilibrium as ω-limit set, and the conclusion fails [13].

## Lean References

1. Lightlike/PlanarDynamics/LinearClassification.lean - `PlanarDynamics.isHyperbolic_iff`,
   `PlanarDynamics.isSaddle_iff`, `PlanarDynamics.isNode_iff`, `PlanarDynamics.isFocus_iff`,
   `PlanarDynamics.IsHyperbolic.saddle_or_node_or_focus`, `PlanarDynamics.isAsymptoticallyStable_iff`,
   `PlanarDynamics.exists_unbounded_solution`, `PlanarDynamics.IsSaddle.not_isAsymptoticallyStable`
2. Lightlike/PlanarDynamics/OmegaLimit.lean - `PlanarDynamics.omegaLimit_props`,
   `PlanarDynamics.omegaSet_eq_omegaLimit`, `PlanarDynamics.exists_cutoff`, `PlanarDynamics.exists_global_solution`
3. Lightlike/PlanarDynamics/Transversal.lean - `PlanarDynamics.exists_transversal`,
   `PlanarDynamics.strictMonoOn_phi_comp`, `PlanarDynamics.eq_of_phi_eq_zero`
4. Lightlike/PlanarDynamics/LoopCircle.lean - `PlanarDynamics.exists_circle_param`
5. Lightlike/PlanarDynamics/CrossingArc.lean - `PlanarDynamics.injOn_of_successive`
6. Lightlike/PlanarDynamics/CrossingMonotone.lean - `PlanarDynamics.exists_jordan`,
   `PlanarDynamics.crossings_monotone`, `PlanarDynamics.crossings_const_or_strictMono_or_strictAnti`,
   `PlanarDynamics.crossings_monotone_or_antitone`
7. Lightlike/PlanarDynamics/LinearCentre.lean - `PlanarDynamics.IsCentre.periodic`,
   `PlanarDynamics.IsCentre.not_isLimitCycle`
8. Lightlike/PlanarDynamics/OmegaApproach.lean - `PlanarDynamics.tendsto_infDist_omegaSet`
9. Lightlike/PlanarDynamics/CrossingNear.lean - `PlanarDynamics.exists_crossing_near`,
   `PlanarDynamics.finite_crossings`
10. Lightlike/PlanarDynamics/CrossingOrder.lean - `PlanarDynamics.crossings_between`,
   `PlanarDynamics.omegaSet_inter_transversal_subsingleton`
11. Lightlike/PlanarDynamics/OmegaPeriodic.lean - `PlanarDynamics.exists_periodic_through`,
   `PlanarDynamics.omegaSet_eq_range`
12. Lightlike/PlanarDynamics/PoincareBendixson.lean - `PlanarDynamics.poincare_bendixson`,
   `PlanarDynamics.poincare_bendixson_rotation`
13. Lightlike/PlanarDynamics/VanDerPol.lean - `PlanarDynamics.vanDerPol_limit_cycle`,
   `PlanarDynamics.exists_vdpW_deriv_neg`, `PlanarDynamics.exists_norm_le_of_vdpW_le`,
   `PlanarDynamics.poincare_bendixson_fails_with_equilibrium`
14. Lightlike/PlanarDynamics/CrossingClosed.lean - `PlanarDynamics.crossings_const_iff_closed`,
   `PlanarDynamics.crossings_const_iff_periodic`, `PlanarDynamics.crossings_const_of_periodic`,
   `PlanarDynamics.false_of_bounded_crossing_times`

## References

1. L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer (2001).
