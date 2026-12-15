import Lightlike.OperatorAlgebras.StoneVNSymplectic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Schrödinger representation and the Schrödinger form of the Stone-von Neumann theorem

Let `X` be a finite-dimensional real inner product space with its Lebesgue measure, and `X^#` its dual. The form
`ω((η₁, q₁), (η₂, q₂)) = η₁ q₂ - η₂ q₁` (Dereziński, eq. (16)) is symplectic on `X^# ⊕ X` (`omega`). The
**Schrödinger representation** (Dereziński, eq. (17)) is `(η, q) ↦ e^{i(ηx + qD)}` on `L²(X)`, `x` the position
and `D = -i∇` the momentum. Since `[ηx, qD] = -i ηq` is central, `e^{i(ηx + qD)} = e^{iηq/2} e^{iηx} e^{iqD}` and
`e^{iqD}` is the translation by `q`, so

  `(W(η, q) ψ)(x) = e^{i(η x + η q / 2)} ψ(x + q)`  (`schW`, `schW_apply`).

* `schrodingerRep`: this is a regular representation of the Weyl relations of `(X^# ⊕ X, ω)`, in the library's
  convention `W y W y' = e^{-iω(y, y')/2} W (y + y')` (Dereziński, p. 11).
* `schrodingerRep_isIrreducible`: it is irreducible (Dereziński, Theorem 3, p. 11).
* `stone_von_neumann_schrodinger`: every regular representation of the Weyl relations of `(X^# ⊕ X, ω)` on a
  Hilbert space is a Hilbert sum of closed invariant subspaces, on each of which it is unitarily equivalent to the
  Schrödinger representation (Dereziński, Theorem 4, p. 12, with `L²(X) ⊗ K` written as a Hilbert sum of copies of
  `L²(X)`); `isIrreducible_iff_schrodinger`: on a nonzero space it is irreducible iff it is unitarily equivalent to
  the Schrödinger representation.

STATEMENT FIRST: the proofs are `sorry`.

## References

* J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation relations*,
  Lecture Notes in Physics 695 (2006), Theorem 3, p. 11, and Theorem 4, p. 12.
-/

open MeasureTheory

universe u uK

namespace Lightlike.OperatorAlgebras.Schrodinger

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- `L²(X)` for the Lebesgue measure of the inner product space `X`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure X)

/-- **The symplectic form** `ω((η₁, q₁), (η₂, q₂)) = η₁ q₂ - η₂ q₁` on `X^# ⊕ X` (Dereziński, eq. (16)). -/
noncomputable def omega : LinearMap.BilinForm ℝ (Module.Dual ℝ X × X) :=
  LinearMap.mk₂ ℝ (fun a b => a.1 b.2 - b.1 a.2)
    (fun a a' b => by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c a b => by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun a b b' => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c a b => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- The phase `e^{i(η x + η q / 2)}` of the Schrödinger Weyl operator `W(η, q)` at `x`. -/
noncomputable def phase (y : Module.Dual ℝ X × X) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((y.1 x + y.1 y.2 / 2 : ℝ) : ℂ))

theorem memLp_weyl (y : Module.Dual ℝ X × X) (ψ : L2 X) :
    MemLp (fun x => phase X y x * (ψ : X → ℂ) (x + y.2)) 2 (volume : Measure X) := by
  sorry

/-- The function `x ↦ e^{i(η x + η q / 2)} ψ(x + q)` as an element of `L²(X)`. -/
noncomputable def weylFun (y : Module.Dual ℝ X × X) (ψ : L2 X) : L2 X :=
  (memLp_weyl X y ψ).toLp _

/-- **The Schrödinger Weyl operator** `W(η, q) = e^{i(ηx + qD)}` on `L²(X)`:
`(W(η, q) ψ)(x) = e^{i(η x + η q / 2)} ψ(x + q)`, with inverse `W(-η, -q)`. -/
noncomputable def schW (y : Module.Dual ℝ X × X) : L2 X ≃ₗᵢ[ℂ] L2 X where
  toFun := weylFun X y
  invFun := weylFun X (-y)
  map_add' := by sorry
  map_smul' := by sorry
  left_inv := by sorry
  right_inv := by sorry
  norm_map' := by sorry

theorem schW_apply (y : Module.Dual ℝ X × X) (ψ : L2 X) :
    (schW X y ψ : X → ℂ) =ᵐ[volume] fun x => phase X y x * (ψ : X → ℂ) (x + y.2) :=
  (memLp_weyl X y ψ).coeFn_toLp

/-- `ω` is symplectic. -/
theorem isSymplecticForm_omega : IsSymplecticForm (omega X) := by
  sorry

/-- **The Schrödinger representation** `(η, q) ↦ e^{i(ηx + qD)}` is a regular representation of the Weyl relations
of `(X^# ⊕ X, ω)` on `L²(X)` (Dereziński, eq. (17)). -/
noncomputable def schrodingerRep : SympCCRRep (omega X) (L2 X) where
  W := schW X
  W_zero := by sorry
  weyl := by sorry
  continuous_line := by sorry

/-- **The Schrödinger representation is irreducible** (Dereziński, Theorem 3, p. 11). -/
theorem schrodingerRep_isIrreducible : (schrodingerRep X).IsIrreducible := by
  sorry

variable {X}
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The Stone-von Neumann theorem in Schrödinger form** (Dereziński, Theorem 4, p. 12): a regular representation of
the Weyl relations of `(X^# ⊕ X, ω)` on a Hilbert space `K` is a Hilbert sum of closed invariant subspaces `M i`, on
each of which it is unitarily equivalent to the Schrödinger representation `e^{i(ηx + qD)}` on `L²(X)`. -/
theorem stone_von_neumann_schrodinger (R : SympCCRRep (omega X) K) :
    ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
      (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
      IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
      ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] L2 X, ∀ v φ, ((U.symm (schW X v φ) : M i) : K) = R.W v (U.symm φ) := by
  sorry

/-- **Irreducibility in Schrödinger form** (Dereziński, Theorem 4, p. 12, "irreducible iff `K = ℂ`"): a regular
representation of the Weyl relations of `(X^# ⊕ X, ω)` on a nonzero Hilbert space is irreducible iff it is unitarily
equivalent to the Schrödinger representation. -/
theorem isIrreducible_iff_schrodinger [Nontrivial K] (R : SympCCRRep (omega X) K) :
    R.IsIrreducible ↔ ∃ U : K ≃ₗᵢ[ℂ] L2 X, ∀ v ψ, U (R.W v ψ) = schW X v (U ψ) := by
  sorry

end Lightlike.OperatorAlgebras.Schrodinger
