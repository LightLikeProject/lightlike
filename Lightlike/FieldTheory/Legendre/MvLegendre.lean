import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Data.Matrix.Mul

/-!
# The formal Legendre transform in several variables

For a formal power series `W(J)` in commuting indeterminates `J_1, …, J_n` and a **source map** `J(φ)`, a family of
series without constant term with `(∂_i W)(J(φ)) = φ_i` for every `i` (the compositional inverse of the gradient map
`J ↦ ∇W(J)`), the formal Legendre transform is `Γ(φ) = Σ_i J_i(φ) φ_i − W(J(φ))` (`mvLegendre`).

* `MvPowerSeries.pderiv_subst`: **the chain rule** `∂_k (f ∘ a) = Σ_j (∂_j f ∘ a) ∂_k a_j` for substitution of power
  series. It is first checked on polynomials, then extended by continuity in the product topology, where polynomials
  are dense.
* `pderiv_mvLegendre`: **`∂_k Γ = J_k`**, the Legendre duality.
* `hessian_mvLegendre`: **`Hess W(0) · Hess Γ(0) = 1`**: the 1PI two-point function is the inverse propagator.

The existence and uniqueness of the source map (a formal inverse function theorem in several variables, for `W` without
linear term and with an invertible Hessian at `0`) are not proved here; the one-variable case is `legendreSource` in
`FormalLegendre.lean`.

STATEMENT FIRST: the proofs are `sorry`.

## References

* B. Jackson, A. Kempf, A. Morales, *A robust test for quantum fields*, J. Phys. A 50 (2017) (the formal Legendre
  transform, Theorem 1).
-/

open MvPowerSeries

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

/-- **The chain rule for substitution**: `∂_k (f ∘ a) = Σ_j (∂_j f ∘ a) · ∂_k a_j`. -/
theorem pderiv_subst [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) (k : τ) :
    pderiv k (subst a f) = ∑ j, subst a (pderiv j f) * pderiv k (a j) := by
  sorry

end MvPowerSeries

namespace Lightlike.FieldTheory

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A **source map** for `W`: series `J_i(φ)` without constant term with `(∂_i W)(J(φ)) = φ_i`. -/
structure IsSourceMap (W : MvPowerSeries (Fin n) R) (J : Fin n → MvPowerSeries (Fin n) R) : Prop where
  constantCoeff : ∀ i, constantCoeff (J i) = 0
  spec : ∀ i, subst J (pderiv i W) = X i

/-- **The formal Legendre transform** `Γ(φ) = Σ_i J_i(φ) φ_i − W(J(φ))` for a source map `J`. -/
noncomputable def mvLegendre (W : MvPowerSeries (Fin n) R) (J : Fin n → MvPowerSeries (Fin n) R) :
    MvPowerSeries (Fin n) R :=
  ∑ i, J i * X i - subst J W

/-- **The Legendre duality** `∂_k Γ = J_k`. -/
theorem pderiv_mvLegendre {W : MvPowerSeries (Fin n) R} {J : Fin n → MvPowerSeries (Fin n) R}
    (hJ : IsSourceMap W J) (k : Fin n) : pderiv k (mvLegendre W J) = J k := by
  sorry

/-- **The inverse propagator**: the Hessians at `0` satisfy `Hess W(0) · Hess Γ(0) = 1`, with
`Hess F(0)_{ij} = [∂_i ∂_j F](0)`. -/
theorem hessian_mvLegendre {W : MvPowerSeries (Fin n) R} {J : Fin n → MvPowerSeries (Fin n) R}
    (hJ : IsSourceMap W J) :
    (Matrix.of fun i j => constantCoeff (pderiv j (pderiv i W))) *
        (Matrix.of fun i j => constantCoeff (pderiv j (pderiv i (mvLegendre W J)))) = 1 := by
  sorry

end Lightlike.FieldTheory
