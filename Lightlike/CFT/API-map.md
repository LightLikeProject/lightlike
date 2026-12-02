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
isomorphic to the trivial one and has a Lie algebra section [4]. The free boson: on the Fock module of momentum `p`
(basis: multisets of positive integers) the modes satisfy the Heisenberg relations `[a_m, a_n] = m δ_{m+n,0}`, and the
normal-ordered `Lₙ = ½ Σ_k :a_{n-k} a_k:` satisfy the Virasoro relations with central charge `c = 1` on the whole
module, for all `m, n ∈ ℤ`, in characteristic zero; operators satisfying the relations give a Lie algebra homomorphism
from the Virasoro algebra, and with `L₀` shifted by `ε ≠ 0` the central term becomes `(m³ - m)/12 - 2mε`, so no
central charge fits [5] {1}. The Kac determinant at higher levels, and the bc and βγ systems, are not covered yet. [TODO]

## Lean References

1. Lightlike/CFT/Virasoro.lean - `Lightlike.CFT.witt`, `Lightlike.CFT.lie_wittL`, `Lightlike.CFT.deltaCochain`,
   `Lightlike.CFT.deltaCochain_mem_twoCocycle`, `Lightlike.CFT.virasoroCocycle`, `Lightlike.CFT.virasoro`,
   `Lightlike.CFT.lie_virL`, `Lightlike.CFT.lie_virC`, `Lightlike.CFT.shiftCochain_eq_d₁₂`,
   `Lightlike.CFT.virasoroCocycle_not_coboundary`, `Lightlike.CFT.quintic_not_cocycle`
2. Lightlike/CFT/KacDeterminant.lean - `Lightlike.CFT.IsHighestWeight`, `Lightlike.CFT.IsContravariant`,
   `Lightlike.CFT.gram_level_one`, `Lightlike.CFT.gram_level_two`, `Lightlike.CFT.det_gram_level_two`,
   `Lightlike.CFT.det_gram_level_two_factor`, `Lightlike.CFT.triv_highestWeight_contravariant`
3. Lightlike/CFT/Verma.lean - `Lightlike.CFT.verma`, `Lightlike.CFT.rel_single`, `Lightlike.CFT.vL_comm`,
   `Lightlike.CFT.rho`, `Lightlike.CFT.vermaVac_isHighestWeight`, `Lightlike.CFT.shap_contra_single`,
   `Lightlike.CFT.vermaShap_isContravariant`, `Lightlike.CFT.vermaShap_vac`,
   `Lightlike.CFT.verma_level_two_linearIndependent`, `Lightlike.CFT.verma_det_gram_level_two`,
   `Lightlike.CFT.verma_gram_level_one`, `Lightlike.CFT.verma_det_gram_level_two_ising`
4. Lightlike/CFT/WittCohomology.lean - `Lightlike.CFT.witt_twoCocycle_eq`, `Lightlike.CFT.witt_twoCocycle_unique`,
   `Lightlike.CFT.witt_twoCocycle_complex`, `Lightlike.CFT.virasoroCocycle_not_coboundary_complex`,
   `Lightlike.CFT.cv_diag`, `Lightlike.CFT.normalize_L0`, `Lightlike.CFT.symmDelta_not_twoCochain`,
   `Lightlike.CFT.shiftCocycle_split`, `Lightlike.CFT.shiftCocycle_section`
5. Lightlike/CFT/FreeBoson.lean - `Lightlike.CFT.bosonA`, `Lightlike.CFT.bosonA_comm`, `Lightlike.CFT.bosonNord`,
   `Lightlike.CFT.bosonL`, `Lightlike.CFT.bosonL_comm_bosonA`, `Lightlike.CFT.bosonL_zero_vac`,
   `Lightlike.CFT.bosonL_comm`, `Lightlike.CFT.IsVirasoroRel`, `Lightlike.CFT.virasoroRep`, `Lightlike.CFT.bosonRep`,
   `Lightlike.CFT.bosonLShift_comm`, `Lightlike.CFT.bosonLShift_not_virasoro`

## References

1. P. Ginsparg, *Applied conformal field theory*, Les Houches lectures (1988), arXiv:hep-th/9108028.
2. M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, §2.1.5.
