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
The universality of the Virasoro extension (the second cohomology of the Witt algebra is one-dimensional)
and the Kac determinant are not covered yet. [TODO]

## Lean References

1. Lightlike/CFT/Virasoro.lean - `Lightlike.CFT.witt`, `Lightlike.CFT.lie_wittL`, `Lightlike.CFT.deltaCochain`,
   `Lightlike.CFT.deltaCochain_mem_twoCocycle`, `Lightlike.CFT.virasoroCocycle`, `Lightlike.CFT.virasoro`,
   `Lightlike.CFT.lie_virL`, `Lightlike.CFT.lie_virC`, `Lightlike.CFT.shiftCochain_eq_d₁₂`,
   `Lightlike.CFT.virasoroCocycle_not_coboundary`, `Lightlike.CFT.quintic_not_cocycle`

## References

1. P. Ginsparg, *Applied conformal field theory*, Les Houches lectures (1988), arXiv:hep-th/9108028.
