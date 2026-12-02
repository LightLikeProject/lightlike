import Lightlike.FieldTheory.RootedTrees.Birkhoff
import Mathlib.RingTheory.LaurentSeries

/-!
# Minimal subtraction on Laurent series

The minimal-subtraction scheme takes the pole part of a Laurent series, `T(Σ aₙ zⁿ) = Σ_{n<0} aₙ zⁿ`
(`minimalSubtraction`, Mathlib's `HahnSeries.truncLT 0`). It is a Rota–Baxter projection (`minimalSubtractionRB`): the
pole parts and the power series are both closed under products, and an idempotent with that splitting is Rota–Baxter
(`RotaBaxterProj.ofSplit`). It is neither `0` nor the identity (`minimalSubtraction_ne_zero`,
`minimalSubtraction_ne_id`). With it, `birkhoff_decomposition` gives the Birkhoff decomposition of every character of
the Connes–Kreimer Hopf algebra with values in Laurent series (`birkhoff_minimalSubtraction`).

Laurent series over a field of characteristic zero carry two `ℚ`-algebra structures that are not definitionally equal:
the synthesized one goes through the algebra of power series, and Mathlib's `HahnSeries.instAlgebra` acts on the
coefficients. This file uses the second as a local instance, so that the pole part `HahnSeries.truncLTLinearMap ℚ 0` is
`ℚ`-linear for the algebra structure in which the characters take their values.

## References

* A. Connes, D. Kreimer, arXiv:hep-th/9912092, eqs. (21)–(23) (`T` the projection onto the pole part).
-/

namespace Lightlike.FieldTheory.RootedTrees

open WithConv

namespace RotaBaxterProj

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- An idempotent `T` such that the products of two elements of `T(A)` lie in `T(A)` and the products of two elements of
`(1 − T)(A)` lie in `(1 − T)(A)` is a Rota–Baxter projection. -/
def ofSplit (T : A →ₗ[ℚ] A) (idem : ∀ a, T (T a) = T a)
    (hneg : ∀ x y, T (T x * T y) = T x * T y) (hpos : ∀ x y, T ((x - T x) * (y - T y)) = 0) :
    RotaBaxterProj A where
  T := T
  idem := idem
  rb := fun x y => by
    have e1 : x * y = T x * T y + T x * (y - T y) + (x - T x) * T y + (x - T x) * (y - T y) := by ring
    have e2 : T x * y + x * T y = T x * T y + T x * T y + T x * (y - T y) + (x - T x) * T y := by ring
    rw [e1, e2]
    simp only [map_add, hneg, hpos]
    ring

end RotaBaxterProj

variable {K : Type*} [Field K] [CharZero K]

attribute [local instance 2000] HahnSeries.instAlgebra

/-- **The minimal-subtraction projection** on Laurent series: the pole part `Σ_{n<0} aₙ zⁿ`. -/
noncomputable def minimalSubtraction : LaurentSeries K →ₗ[ℚ] LaurentSeries K :=
  HahnSeries.truncLTLinearMap ℚ 0

theorem minimalSubtraction_coeff (f : LaurentSeries K) (n : ℤ) :
    (minimalSubtraction f).coeff n = if n < 0 then f.coeff n else 0 := by
  simp [minimalSubtraction, HahnSeries.coeff_truncLT]

/-- A product of two Laurent series with only negative powers has only negative powers. -/
theorem coeff_mul_eq_zero_of_neg {f g : LaurentSeries K} (hf : ∀ n, 0 ≤ n → f.coeff n = 0)
    (hg : ∀ n, 0 ≤ n → g.coeff n = 0) (n : ℤ) (hn : 0 ≤ n) : (f * g).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨hi, hj, hs⟩ := Finset.mem_addAntidiagonal.mp hij
  have hi' : ij.1 < 0 := by
    by_contra h; exact hi (hf _ (not_lt.mp h))
  have hj' : ij.2 < 0 := by
    by_contra h; exact hj (hg _ (not_lt.mp h))
  omega

/-- A product of two Laurent series with only non-negative powers has only non-negative powers. -/
theorem coeff_mul_eq_zero_of_pos {f g : LaurentSeries K} (hf : ∀ n, n < 0 → f.coeff n = 0)
    (hg : ∀ n, n < 0 → g.coeff n = 0) (n : ℤ) (hn : n < 0) : (f * g).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨hi, hj, hs⟩ := Finset.mem_addAntidiagonal.mp hij
  have hi' : 0 ≤ ij.1 := by
    by_contra h; exact hi (hf _ (not_le.mp h))
  have hj' : 0 ≤ ij.2 := by
    by_contra h; exact hj (hg _ (not_le.mp h))
  omega

/-- **Minimal subtraction is a Rota–Baxter projection.** -/
noncomputable def minimalSubtractionRB : RotaBaxterProj (LaurentSeries K) :=
  RotaBaxterProj.ofSplit minimalSubtraction
    (fun a => by ext n; simp only [minimalSubtraction_coeff]; split_ifs <;> rfl)
    (fun x y => by
      ext n
      rw [minimalSubtraction_coeff]
      split_ifs with h
      · rfl
      · refine (coeff_mul_eq_zero_of_neg (fun m hm => ?_) (fun m hm => ?_) n (not_lt.mp h)).symm <;>
          simp [minimalSubtraction_coeff, not_lt.mpr hm])
    (fun x y => by
      ext n
      rw [minimalSubtraction_coeff]
      split_ifs with h
      · refine coeff_mul_eq_zero_of_pos (fun m hm => ?_) (fun m hm => ?_) n h <;>
          simp [minimalSubtraction_coeff, hm]
      · rfl)

theorem minimalSubtractionRB_T : (minimalSubtractionRB (K := K)).T = minimalSubtraction := rfl

/-- **Minimal subtraction is not zero**: it keeps the pole `z⁻¹`. -/
theorem minimalSubtraction_ne_zero : (minimalSubtraction : LaurentSeries K →ₗ[ℚ] LaurentSeries K) ≠ 0 := by
  intro h
  have := congrArg (fun f => (f (HahnSeries.single (-1 : ℤ) (1 : K))).coeff (-1)) h
  simp [minimalSubtraction_coeff] at this

/-- **Minimal subtraction is not the identity**: it kills the constant `1`. -/
theorem minimalSubtraction_ne_id :
    (minimalSubtraction : LaurentSeries K →ₗ[ℚ] LaurentSeries K) ≠ LinearMap.id := by
  intro h
  have := congrArg (fun f => (f (1 : LaurentSeries K)).coeff 0) h
  simp [minimalSubtraction_coeff, HahnSeries.coeff_one] at this

/-- **The Birkhoff decomposition in minimal subtraction**: every character `φ` of the Connes–Kreimer Hopf algebra with
values in Laurent series is `φ₋^{*−1} * φ₊`, with `φ₋ = −T(φ̄)` the counterterm (pole parts) and `φ₊ = (1 − T)(φ̄)`
the renormalized character (power series) on `ker ε`, `T` the pole part. -/
theorem birkhoff_minimalSubtraction (φ : Forests →ₐ[ℚ] LaurentSeries K) :
    let R := minimalSubtractionRB (K := K)
    toConv φ = toConv ((counterChar R.T φ).comp antipode) * toConv (renormChar R.T φ) ∧
      (∀ x, counit x = 0 → counterChar R.T φ x = -R.T (prepMap R.T φ x) ∧
        renormChar R.T φ x = prepMap R.T φ x - R.T (prepMap R.T φ x)) ∧
      (∀ x, counit x = 0 → (∀ n, 0 ≤ n → (counterChar R.T φ x).coeff n = 0) ∧
        (∀ n, n < 0 → (renormChar R.T φ x).coeff n = 0)) := by
  intro R
  obtain ⟨h1, -, -, h4, h5⟩ := birkhoff_decomposition R φ
  refine ⟨h1, h4, fun x hx => ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
  · obtain ⟨a, ha⟩ := (h5 x hx).1
    rw [← ha, minimalSubtractionRB_T, minimalSubtraction_coeff, if_neg (not_lt.mpr hn)]
  · obtain ⟨a, ha⟩ := (h5 x hx).2
    rw [← ha, minimalSubtractionRB_T]
    simp [minimalSubtraction_coeff, hn]

end Lightlike.FieldTheory.RootedTrees
