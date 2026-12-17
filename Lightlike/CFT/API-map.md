# Two-dimensional conformal field theory

## Abstract (Alpha)

This API covers the symmetry algebras of two-dimensional conformal field theory: the Witt algebra of
polynomial vector fields on the circle and its central extension, the Virasoro algebra.

## Content (Alpha)

The Witt algebra over a commutative ring is the free module on generators `Lₙ`, `n ∈ ℤ`, with the bracket
`⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ` [1]. The cochains `φ(m) δ_{m+n,0}` with odd `φ` are 2-cochains with values in the
trivial module, and 2-cocycles under a three-term condition on `φ` [1]. The Virasoro cocycle
`(m³ - m)/12 · δ_{m+n,0}` is one, and the Virasoro algebra is the central extension it defines, with
`⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ + (m³ - m)/12 · δ_{m+n,0} C` and `C` central [1] {1}. In characteristic zero the cocycle
`m · δ_{m+n,0}` is a coboundary, the Virasoro cocycle is not, and `m⁵ · δ_{m+n,0}` is not a cocycle [1].
For a highest-weight vector of central charge `c` and weight `h` in a Virasoro module with a contravariant
form, the Gram matrix at level 1 is `2h` and at level 2 it is `(4h + c/2, 6h; 6h, 4h(1 + 2h))`, with determinant
`2(16h³ - 10h² + 2h²c + hc)`, whose zeros for real `c ≤ 1` are `h = 0` and the Kac weights `h₁,₂`, `h₂,₁` [2] {1}.
The Verma module `M(c, h)` is built on the basis of ordered products `L_{-s₁} ⋯ L_{-s_k} v` (multisets of positive
integers), the Virasoro relations are proved on every state, and its Shapovalov form is contravariant with
`B(v, v) = 1`; so the level-2 Gram determinant of `M(c, h)` is `2(16h³ - 10h² + 2h²c + hc)` for every `c, h` in
characteristic zero, with `L₋₂ v` and `L₋₁² v` linearly independent, and at level 1 it is `2h` [3] {1}. At
`c = 1/2` the level-2 determinant vanishes exactly at the Ising weights `h ∈ {0, 1/16, 1/2}` [3]. In characteristic zero every 2-cocycle of the Witt
algebra with trivial coefficients is a unique multiple of the Virasoro cocycle plus a coboundary, so the second
cohomology is one-dimensional, spanned by the class of the Virasoro cocycle [4] {2}; a symmetric form
such as `δ_{m+n,0}` is not even a 2-cochain [4]. The coboundary `m · δ_{m+n,0}` gives a split extension: it is
isomorphic to the trivial one and has a Lie algebra section [4]. The Witt and Virasoro algebras are perfect, every 2-cocycle of the Witt algebra with values in a trivial
module `V` is `vir ⊗ a` plus a coboundary with `a ∈ V` unique, and so the Virasoro algebra is the universal central
extension of the Witt algebra: every central extension of the Witt algebra receives exactly one Lie algebra
homomorphism from it over the Witt algebra [10] {2}. The free boson: on the Fock module of momentum `p`
(basis: multisets of positive integers) the modes satisfy the Heisenberg relations `[a_m, a_n] = m δ_{m+n,0}`, and the
normal-ordered `Lₙ = ½ Σ_k :a_{n-k} a_k:` satisfy the Virasoro relations with central charge `c = 1` on the whole
module, for all `m, n ∈ ℤ`, in characteristic zero; operators satisfying the relations give a Lie algebra homomorphism
from the Virasoro algebra, and with `L₀` shifted by `ε ≠ 0` the central term becomes `(m³ - m)/12 - 2mε`, so no
central charge fits [5] {1}. On fermionic Fock modules (finite sets of modes, with the canonical
anticommutation relations) the bc system of weight `λ` satisfies the Virasoro relations with `c = -2(6λ² - 6λ + 1)`
for every `λ`, `-26` at `λ = 2` [6] {1}, and the Neveu–Schwarz Majorana fermion with `c = 1/2` [7]; on bosonic Fock
modules (multisets of modes) the βγ system with `[γ_m, βₙ] = δ_{m+n,0}` satisfies them with `c = 2(6λ² - 6λ + 1)`,
`11` at `λ = 3/2` [8] {1}. The modes are integer for every `λ`; the central charge does not depend on the sector. The
central charge of a nontrivial module is unique, and the ghost central charges cancel against free fields:
`-26 + 26 · 1 = 0` and `-26 + 11 + 10 · 1 + 10 · ½ = 0`, as sums of central charges of separate modules [9]. Vertex
algebras: fields in modes that are pairwise local and translation covariant, regular on a vacuum killed by the
translation, and whose monomials span the space, extend to a state-field correspondence satisfying the vertex algebra
axioms with locality (the reconstruction theorem) [11], and the free boson at momentum `0` with `ω = ½ a₋₁² |0⟩`,
central charge `1` and the grading by degree is a vertex operator algebra (the Heisenberg vertex operator algebra)
[12]; no source location has been compared with either yet. Its weight spaces have dimension `p(n)`, so its
character is `∏_{n ≥ 1} (1 - qⁿ)⁻¹`, and the field `a(z)` is local with itself of order `2` but not of order `1` [13]. The Kac
determinant at higher levels and tensor products of modules are not covered yet. [TODO]

## Lean References

1. Lightlike/CFT/Virasoro.lean - `Lightlike.CFT.witt`, `Lightlike.CFT.lie_wittL`, `Lightlike.CFT.deltaCochain`,
   `Lightlike.CFT.deltaCochain_mem_twoCocycle`, `Lightlike.CFT.virasoroCocycle`, `Lightlike.CFT.virasoro`,
   `Lightlike.CFT.lie_virL`, `Lightlike.CFT.lie_virC`, `Lightlike.CFT.shiftCochain_eq_d₁₂`,
   `Lightlike.CFT.virasoroCocycle_not_coboundary`, `Lightlike.CFT.quintic_not_cocycle`
2. Lightlike/CFT/KacDeterminant.lean - `Lightlike.CFT.IsHighestWeight`, `Lightlike.CFT.IsContravariant`,
   `Lightlike.CFT.gram_level_one`, `Lightlike.CFT.gram_level_two`, `Lightlike.CFT.det_gram_level_two`,
   `Lightlike.CFT.det_gram_level_two_factor`, `Lightlike.CFT.det_gram_level_two_factor_real`,
   `Lightlike.CFT.triv_highestWeight_contravariant`
3. Lightlike/CFT/Verma.lean - `Lightlike.CFT.verma`, `Lightlike.CFT.rel_single`, `Lightlike.CFT.vL_comm`,
   `Lightlike.CFT.rho`, `Lightlike.CFT.vermaVac_isHighestWeight`, `Lightlike.CFT.shap_contra_single`,
   `Lightlike.CFT.vermaShap`, `Lightlike.CFT.vermaShap_isContravariant`, `Lightlike.CFT.vermaShap_vac`,
   `Lightlike.CFT.verma_level_two_linearIndependent`, `Lightlike.CFT.verma_det_gram_level_two`,
   `Lightlike.CFT.verma_gram_level_one`, `Lightlike.CFT.verma_det_gram_level_two_ising`
4. Lightlike/CFT/WittCohomology.lean - `Lightlike.CFT.witt_twoCocycle_eq`, `Lightlike.CFT.witt_twoCocycle_unique`,
   `Lightlike.CFT.witt_twoCocycle_complex`, `Lightlike.CFT.virasoroCocycle_not_coboundary_complex`,
   `Lightlike.CFT.cv_diag`, `Lightlike.CFT.normalize_L0`, `Lightlike.CFT.symmDelta_not_twoCochain`,
   `Lightlike.CFT.shiftCocycle_split`, `Lightlike.CFT.shiftCocycle_section`,
   `Lightlike.CFT.deltaCochain_mem_twoCocycle_iff`, `Lightlike.CFT.deltaCochain_coboundary_iff`
5. Lightlike/CFT/FreeBoson.lean - `Lightlike.CFT.bosonA`, `Lightlike.CFT.bosonA_comm`, `Lightlike.CFT.bosonNord`,
   `Lightlike.CFT.bosonNordSrc`, `Lightlike.CFT.bosonNord_eq_src`,
   `Lightlike.CFT.bosonL`, `Lightlike.CFT.bosonL_comm_bosonA`, `Lightlike.CFT.bosonL_zero_vac`,
   `Lightlike.CFT.bosonL_comm`, `Lightlike.CFT.IsVirasoroRel`, `Lightlike.CFT.virasoroRep`, `Lightlike.CFT.bosonRep`,
   `Lightlike.CFT.bosonLShift_comm`, `Lightlike.CFT.bosonLShift_not_virasoro`
6. Lightlike/CFT/BcSystem.lean - `Lightlike.CFT.carCre`, `Lightlike.CFT.carAnn`, `Lightlike.CFT.carAnn_cre_self`,
   `Lightlike.CFT.carAnn_cre_ne`, `Lightlike.CFT.carCre_cre`, `Lightlike.CFT.carAnn_ann`, `Lightlike.CFT.bcB`,
   `Lightlike.CFT.bcC`, `Lightlike.CFT.bcB_bcC`, `Lightlike.CFT.bcNord`, `Lightlike.CFT.bcL`,
   `Lightlike.CFT.bcL_comm_bcB`, `Lightlike.CFT.bcL_comm_bcC`, `Lightlike.CFT.bcL_isVirasoroRel`,
   `Lightlike.CFT.bcL_two_isVirasoroRel`
7. Lightlike/CFT/Majorana.lean - `Lightlike.CFT.majPsi`, `Lightlike.CFT.majPsi_anticomm`, `Lightlike.CFT.majL`,
   `Lightlike.CFT.majL_comm_majPsi`, `Lightlike.CFT.majL_isVirasoroRel`, `Lightlike.CFT.majRep`, `Lightlike.CFT.majLSrc`,
   `Lightlike.CFT.majL_eq_src`
8. Lightlike/CFT/BetaGamma.lean - `Lightlike.CFT.ccrCre`, `Lightlike.CFT.ccrAnn`, `Lightlike.CFT.ccrAnn_cre`,
   `Lightlike.CFT.bgB`, `Lightlike.CFT.bgG`, `Lightlike.CFT.bgG_bgB`, `Lightlike.CFT.bgNord`, `Lightlike.CFT.bgL`,
   `Lightlike.CFT.bgL_isVirasoroRel`, `Lightlike.CFT.bgL_three_halves_isVirasoroRel`
9. Lightlike/CFT/FreeFieldCentralCharges.lean - `Lightlike.CFT.bosonicStringSystem_isVirasoroRel`,
   `Lightlike.CFT.superStringSystem_isVirasoroRel`, `Lightlike.CFT.IsVirasoroRel.tensor`, `Lightlike.CFT.IsVirasoroRel.unique`,
   `Lightlike.CFT.free_field_ghost_cancellation`, `Lightlike.CFT.bcL_centralCharge_unique`,
   `Lightlike.CFT.bgL_centralCharge_unique`
10. Lightlike/CFT/WittUniversal.lean - `Lightlike.CFT.virProj`, `Lightlike.CFT.witt_perfect`,
   `Lightlike.CFT.virasoro_perfect`, `Lightlike.CFT.virasoroCocycleVec`, `Lightlike.CFT.witt_twoCocycle_eq_vec`,
   `Lightlike.CFT.witt_twoCocycle_unique_vec`, `Lightlike.CFT.virasoro_isCentralExtension`,
   `Lightlike.CFT.virasoro_universal`
11. Lightlike/CFT/VOAReconstruction.lean - `Lightlike.CFT.vfield_eq_zero`, `Lightlike.CFT.vRecY`,
   `Lightlike.CFT.vReconstruction`, `Lightlike.CFT.vRecY_mode_mem`, `Lightlike.CFT.vToVO`
12. Lightlike/CFT/VOAHeisenberg.lean - `Lightlike.CFT.heisω`, `Lightlike.CFT.heisY_ω`, `Lightlike.CFT.heisenbergVOA`,
   `Lightlike.CFT.heisenberg_isVOA`
13. Lightlike/CFT/VOAHeisenbergChecks.lean - `Lightlike.CFT.finrank_heisenbergVOA_wt`, `Lightlike.CFT.heisenberg_character`,
   `Lightlike.CFT.not_vlocal_bosonA_one`

## References

1. P. Ginsparg, *Applied conformal field theory*, Les Houches lectures (1988), arXiv:hep-th/9108028.
2. M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, §2.1.5.
