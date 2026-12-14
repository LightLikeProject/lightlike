import Lightlike.OperatorAlgebras.FockExists
import Lightlike.OperatorAlgebras.FockIrreducible

/-!
# The Fock representation of every complex inner product space is irreducible

`fockRepOf h` (`FockExists.lean`) is a Fock representation on the reproducing kernel Hilbert space `FockSpace h`,
which is complete; every Fock representation on a complete space has a trivial commutant (`commutant_scalar`,
`FockIrreducible.lean`). So every bounded operator commuting with all the Weyl unitaries of `fockRepOf h` is a
scalar: with `fockRepOf_regular`, the representation is regular and irreducible (Dereziński's Theorem 21).
-/

namespace Lightlike.OperatorAlgebras

universe u

/-- **The Fock representation is irreducible**: a bounded operator on `FockSpace h` commuting with every Weyl
unitary `W f` of `fockRepOf h` is a scalar multiple of the identity. -/
theorem fockRepOf_irreducible (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (C : FockSpace h →L[ℂ] FockSpace h) (hC : ∀ f ψ, C ((fockRepOf h).W f ψ) = (fockRepOf h).W f (C ψ)) :
    ∃ c : ℂ, ∀ ψ, C ψ = c • ψ :=
  commutant_scalar (fockRepOf h) C hC

/-- Non-vacuity: the identity commutes with every Weyl unitary, and is the scalar `1`. -/
example (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    ∃ c : ℂ, ∀ ψ, (ContinuousLinearMap.id ℂ (FockSpace h)) ψ = c • ψ :=
  fockRepOf_irreducible h _ fun _ _ => rfl

end Lightlike.OperatorAlgebras
