import Lightlike.OperatorAlgebras.StoneVN

/-!
# Dereziński's Theorem 4 fails on the zero Hilbert space

J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation
relations*, arXiv:math-ph/0511030, Theorem 4 (the Stone–von Neumann theorem), p. 12: for a regular
representation of the CCR of a finite-dimensional symplectic space on `H`, there are a Hilbert space `K`
and a unitary `U : L²(X) ⊗ K → H` intertwining it with the Schrödinger representation, and, as printed,
"The representation of the CCR (18) is irreducible iff K = ℂ". Irreducible is defined on p. 10: "the only
closed subspace of H preserved by W^π(y) for all y ∈ Y is {0} and H".

On `H = {0}` the printed equivalence fails. The only subspace is `{0} = H`, so every representation is
irreducible (`CCRRep.isIrreducible_of_subsingleton`), but the multiplicity space is `{0}`, not `ℂ`. In
the library the representation space is `K` and the multiplicity space is the range `vnRange R` of the
projection `P₀` (`Lightlike/OperatorAlgebras/StoneVN.lean`). On the zero space that range has dimension
`0` (`finrank_vnRange_of_subsingleton`), and a representation on the zero space exists
(`zeroRep`), so "irreducible iff the multiplicity space is ℂ" is false there
(`not_isIrreducible_iff_finrank_vnRange_zeroRep`). The library's form of Theorem 4,
`isIrreducible_iff_finrank_vnRange`, assumes `Nontrivial K` for this reason. Only this degenerate case is
affected. Many authors exclude the zero space from the definition of a representation.
-/

namespace Lightlike.OperatorAlgebras

open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- **On the zero space every CCR representation is irreducible**: the only submodule is `⊥`, so the
condition of Dereziński's p. 10 definition holds. -/
theorem CCRRep.isIrreducible_of_subsingleton {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Subsingleton K] (R : CCRRep h K) : R.IsIrreducible :=
  fun _ _ _ => Or.inl (Subsingleton.elim _ _)

/-- **The representation of the Weyl relations on the zero space**: every Weyl unitary is the identity,
and every relation holds because the space has one vector. -/
noncomputable def zeroRep (h : Type*) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    CCRRep h (EuclideanSpace ℂ (Fin 0)) where
  W _ := LinearIsometryEquiv.refl ℂ _
  W_zero := rfl
  weyl _ _ _ := Subsingleton.elim _ _
  continuous_line _ _ := continuous_const

variable [FiniteDimensional ℂ h] [MeasurableSpace h] [BorelSpace h]

/-- **On the zero space the multiplicity space `vnRange R` is `{0}`**, of dimension `0`, not `1`. -/
theorem finrank_vnRange_of_subsingleton {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Subsingleton K] (R : CCRRep h K) : Module.finrank ℂ (vnRange R) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- **Theorem 4 of Dereziński as printed fails on the zero space**: the representation `zeroRep h` is
irreducible, but its multiplicity space `vnRange` is not one-dimensional, so "irreducible iff `K = ℂ`" is
false. -/
theorem not_isIrreducible_iff_finrank_vnRange_zeroRep :
    ¬ ((zeroRep h).IsIrreducible ↔ Module.finrank ℂ (vnRange (zeroRep h)) = 1) := by
  rw [finrank_vnRange_of_subsingleton]
  simpa using CCRRep.isIrreducible_of_subsingleton (zeroRep h)

end Lightlike.OperatorAlgebras
