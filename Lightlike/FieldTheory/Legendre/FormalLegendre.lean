import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination

/-!
# The formal Legendre transform of a generating function

For a formal power series `W(J)` over a commutative `ℚ`-algebra `R` (for the zero-dimensional quartic model
`R = ℚ⟦g⟧`, so each coefficient of `Jⁿ` is a series in the coupling) with no linear term (no one-point function: the
even case) and an invertible propagator `W''(0) = 2·[J²]W`, the field `φ = W′(J)` has a compositional inverse
`J(φ)` (Mathlib's `PowerSeries.substInvOfIsUnit`), and the **formal Legendre transform** is
`Γ(φ) = J(φ) φ − W(J(φ))` (`legendre`).

* `legendreSource_spec`, `legendreSource_unique`: `J(φ)` is the unique series without constant term with
  `W′(J(φ)) = φ`.
* `derivative_legendre`: **`Γ′ = J`** (the Legendre duality), from the chain rule `derivative_subst`.
* `constantCoeff_legendre`: `Γ(0) = −W(0)`.
* `legendre_propagator`: `Γ''(0) · W''(0) = 1`: the 1PI two-point function is the inverse propagator.
* **Trust check, the quartic model to first order** (`legendre_quartic`): over the dual numbers `ℚ[ε]` (`ε` the coupling
  `g`, `ε² = 0`), `W = J²/2 − ε (J⁴ + 6J² + 3)/24` (first order of `log ∫ e^{−x²/2 − g x⁴/4! + J x}`, normalised) has
  `Γ = φ²/2 + ε (φ⁴ + 6φ² + 3)/24`: the 1PI four-point vertex is `Γ''''(0) = g`, the 1PI two-point function is
  `Γ''(0) = 1 + g/2` (the tadpole), and the vacuum term is `g/8` (`legendre_quartic_vertices`).

The involution (the transform of `Γ` is `W − W(0)`) is not proved here.
-/

open PowerSeries

namespace Lightlike.FieldTheory

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The hypotheses of the formal Legendre transform: no one-point function (`[J]W = 0`, the even case) and an invertible
propagator (`[J²]W` a unit, so `W''(0) = 2·[J²]W` is). -/
structure LegendreData (W : R⟦X⟧) : Prop where
  one_point : coeff 1 W = 0
  propagator : IsUnit (coeff 2 W)

lemma isUnit_natCast_succ (n : ℕ) : IsUnit ((n : R) + 1) := by
  have h : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [h]
  exact (isUnit_iff_ne_zero.mpr (by positivity)).map _

lemma constantCoeff_derivative (W : R⟦X⟧) : constantCoeff (d⁄dX W) = coeff 1 W := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp

lemma coeff_one_derivative (W : R⟦X⟧) : coeff 1 (d⁄dX W) = 2 * coeff 2 W := by
  rw [coeff_derivative]
  norm_num
  ring

lemma isUnit_coeff_one_derivative {W : R⟦X⟧} (h : LegendreData W) : IsUnit (coeff 1 (d⁄dX W)) := by
  rw [coeff_one_derivative]
  have h2 : IsUnit (2 : R) := by simpa [one_add_one_eq_two] using isUnit_natCast_succ (R := R) 1
  exact h2.mul h.propagator

lemma constantCoeff_derivative_eq_zero {W : R⟦X⟧} (h : LegendreData W) : constantCoeff (d⁄dX W) = 0 := by
  rw [constantCoeff_derivative, h.one_point]

/-- **The source as a function of the field**: the compositional inverse `J(φ)` of `φ = W′(J)`. -/
noncomputable def legendreSource (W : R⟦X⟧) (h : LegendreData W) : R⟦X⟧ :=
  (d⁄dX W).substInvOfIsUnit (isUnit_coeff_one_derivative h)

/-- **The formal Legendre transform** `Γ(φ) = J(φ) φ − W(J(φ))`. -/
noncomputable def legendre (W : R⟦X⟧) (h : LegendreData W) : R⟦X⟧ :=
  X * legendreSource W h - W.subst (legendreSource W h)

lemma hasSubst_legendreSource {W : R⟦X⟧} (h : LegendreData W) : HasSubst (legendreSource W h) :=
  HasSubst.substInvOfIsUnit _ _

/-- `W′(J(φ)) = φ`. -/
theorem legendreSource_spec {W : R⟦X⟧} (h : LegendreData W) : (d⁄dX W).subst (legendreSource W h) = X :=
  subst_substInvOfIsUnit_right _ (constantCoeff_derivative_eq_zero h) _

/-- **Uniqueness of the source**: a series `Q` without constant term with `W′(Q) = X` is `J(φ)`. -/
theorem legendreSource_unique {W : R⟦X⟧} (h : LegendreData W) {Q : R⟦X⟧} (hQ : constantCoeff Q = 0)
    (hWQ : (d⁄dX W).subst Q = X) : Q = legendreSource W h :=
  eq_substInvOfIsUnit_of_subst_eq_X _ (constantCoeff_derivative_eq_zero h) _
    (HasSubst.of_constantCoeff_zero' hQ) hWQ

/-- **The Legendre duality `Γ′ = J`.** -/
theorem derivative_legendre {W : R⟦X⟧} (h : LegendreData W) : d⁄dX (legendre W h) = legendreSource W h := by
  rw [legendre, map_sub, Derivation.leibniz, derivative_subst (hasSubst_legendreSource h), legendreSource_spec h,
    derivative_X, smul_eq_mul, smul_eq_mul]
  ring

/-- `Γ(0) = −W(0)`. -/
theorem constantCoeff_legendre {W : R⟦X⟧} (h : LegendreData W) :
    constantCoeff (legendre W h) = -constantCoeff W := by
  have hc : constantCoeff (legendreSource W h) = 0 := constantCoeff_substInvOfIsUnit _ _
  have := constantCoeff_subst_of_constantCoeff_zero (S := R) hc W
  rw [legendre, map_sub, map_mul, constantCoeff_X, zero_mul, zero_sub]
  congr 1

/-- **The inverse propagator**: `Γ''(0) · W''(0) = 1`, i.e. `(2 [φ²]Γ) (2 [J²]W) = 1`. -/
theorem legendre_propagator {W : R⟦X⟧} (h : LegendreData W) :
    (2 * coeff 2 (legendre W h)) * (2 * coeff 2 W) = 1 := by
  have h1 : coeff 1 (legendreSource W h) = 2 * coeff 2 (legendre W h) := by
    rw [← derivative_legendre h, coeff_one_derivative]
  have h2 := coeff_one_substInvOfIsUnit (d⁄dX W) (isUnit_coeff_one_derivative h)
  rw [← h1, ← coeff_one_derivative]
  simp only [legendreSource] at h2 ⊢
  rw [h2]
  exact (isUnit_coeff_one_derivative h).unit.inv_mul

/-- Two series over a `ℚ`-algebra with the same derivative and the same constant term are equal. -/
lemma eq_of_derivative_eq {f g : R⟦X⟧} (hD : d⁄dX f = d⁄dX g) (hc : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  rcases n with _ | n
  · simpa using hc
  · have := congrArg (coeff n) hD
    rw [coeff_derivative, coeff_derivative] at this
    exact (isUnit_natCast_succ n).mul_left_cancel (by rw [mul_comm, this, mul_comm])

/-! ### The quartic model to first order in the coupling -/

section quartic

/-- The coupling `g` to first order: `ε` in the dual numbers `ℚ[ε]`. -/
noncomputable abbrev gε : DualNumber ℚ := DualNumber.eps

/-- A rational number in `ℚ[ε]`. -/
noncomputable abbrev qd (x : ℚ) : DualNumber ℚ := algebraMap ℚ (DualNumber ℚ) x

lemma ofNat_mul_qd (n : ℕ) [n.AtLeastTwo] (x : ℚ) : (OfNat.ofNat n : DualNumber ℚ) * qd x = qd (n * x) := by
  rw [qd, qd, map_mul, map_natCast]
  rfl

/-- The coupling over `24`, the weight of the quartic vertex. -/
noncomputable def e24 : DualNumber ℚ := qd (1 / 24) * gε

/-- The coupling over `6`. -/
noncomputable def e6 : DualNumber ℚ := qd (1 / 6) * gε

lemma two_mul_half : (2 : DualNumber ℚ) * qd (1 / 2) = 1 := by rw [ofNat_mul_qd]; norm_num

lemma four_mul_e24 : (4 : DualNumber ℚ) * e24 = e6 := by
  rw [e24, e6, ← mul_assoc, ofNat_mul_qd]; norm_num

lemma twentyfour_mul_e24 : (24 : DualNumber ℚ) * e24 = gε := by
  rw [e24, ← mul_assoc, ofNat_mul_qd]; norm_num

lemma twelve_mul_e24 : (12 : DualNumber ℚ) * e24 = qd (1 / 2) * gε := by
  rw [e24, ← mul_assoc, ofNat_mul_qd]; norm_num

lemma three_mul_e24 : (3 : DualNumber ℚ) * e24 = qd (1 / 8) * gε := by
  rw [e24, ← mul_assoc, ofNat_mul_qd]; norm_num

lemma e6_mul_e6 : e6 * e6 = 0 := by
  rw [e6, show qd (1 / 6) * gε * (qd (1 / 6) * gε) = qd (1 / 6) * qd (1 / 6) * (gε * gε) by ring,
    DualNumber.eps_mul_eps, mul_zero]

/-- `W = J²/2 − ε (J⁴ + 6J² + 3)/24`: the connected generating function of the quartic model to first order. -/
noncomputable def quarticW : (DualNumber ℚ)⟦X⟧ :=
  C (qd (1 / 2)) * X ^ 2 - C e24 * (X ^ 4 + C 6 * X ^ 2 + C 3)

/-- The expected `Γ = φ²/2 + ε (φ⁴ + 6φ² + 3)/24`. -/
noncomputable def quarticΓ : (DualNumber ℚ)⟦X⟧ :=
  C (qd (1 / 2)) * X ^ 2 + C e24 * (X ^ 4 + C 6 * X ^ 2 + C 3)

/-- The expected source `J(φ) = φ + ε (φ³ + 3φ)/6`. -/
noncomputable def quarticJ : (DualNumber ℚ)⟦X⟧ := X + C e6 * (X ^ 3 + C 3 * X)

lemma C_half_mul_two : C (qd (1 / 2)) * 2 = (1 : (DualNumber ℚ)⟦X⟧) := by
  rw [← map_ofNat C 2, ← map_mul, mul_comm, two_mul_half, map_one]

lemma C_e24_mul_four : C e24 * 4 = (C e6 : (DualNumber ℚ)⟦X⟧) := by
  rw [← map_ofNat C 4, ← map_mul, mul_comm, four_mul_e24]

lemma C_e6_sq : C e6 * C e6 = (0 : (DualNumber ℚ)⟦X⟧) := by
  rw [← map_mul, e6_mul_e6, map_zero]

lemma coeff_quarticW_one : coeff 1 quarticW = 0 := by
  simp only [quarticW, map_sub, map_add, mul_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

lemma coeff_quarticW_two : coeff 2 quarticW = qd (1 / 2) - e24 * 6 := by
  simp only [quarticW, map_sub, map_add, mul_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

lemma legendreData_quarticW : LegendreData quarticW := by
  refine ⟨coeff_quarticW_one, ?_⟩
  rw [coeff_quarticW_two, sub_eq_add_neg]
  have hu : IsUnit (qd (1 / 2)) := (isUnit_iff_ne_zero.mpr (by norm_num)).map _
  have hn : IsNilpotent (-(e24 * 6)) :=
    ⟨2, by
      have e : gε * gε = 0 := DualNumber.eps_mul_eps
      rw [e24]
      linear_combination (qd (1 / 24) * 6) ^ 2 * e⟩
  exact hn.isUnit_add_left_of_commute hu (Commute.all _ _)

lemma derivative_quarticW : d⁄dX quarticW = X - C e6 * (X ^ 3 + C 3 * X) := by
  simp only [quarticW, map_sub, map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X,
    smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
  simp only [map_ofNat]
  norm_num
  linear_combination X * C_half_mul_two - (X ^ 3 + 3 * X) * C_e24_mul_four

lemma derivative_quarticΓ : d⁄dX quarticΓ = quarticJ := by
  simp only [quarticΓ, quarticJ, map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X,
    smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
  simp only [map_ofNat]
  norm_num
  linear_combination X * C_half_mul_two + (X ^ 3 + 3 * X) * C_e24_mul_four

lemma quarticJ_spec : (d⁄dX quarticW).subst quarticJ = X := by
  have hJ : HasSubst quarticJ := HasSubst.of_constantCoeff_zero' (by simp [quarticJ])
  have hC : ∀ r : DualNumber ℚ, substAlgHom hJ (C r) = C r := fun r => by
    rw [coe_substAlgHom, subst_C]
    rfl
  rw [derivative_quarticW, ← coe_substAlgHom hJ]
  simp only [map_sub, map_mul, map_pow, map_add, substAlgHom_X hJ, hC]
  unfold quarticJ
  simp only [map_ofNat]
  linear_combination
    (-(X ^ 3 + 3 * X) * ((X + C e6 * (X ^ 3 + 3 * X)) ^ 2 + (X + C e6 * (X ^ 3 + 3 * X)) * X + X ^ 2 + 3)) *
      C_e6_sq

/-- **The quartic model to first order**: the formal Legendre transform of `W = J²/2 − ε (J⁴ + 6J² + 3)/24` is
`Γ = φ²/2 + ε (φ⁴ + 6φ² + 3)/24`. -/
theorem legendre_quartic : legendre quarticW legendreData_quarticW = quarticΓ := by
  have hJ : quarticJ = legendreSource quarticW legendreData_quarticW :=
    legendreSource_unique legendreData_quarticW (by simp [quarticJ]) quarticJ_spec
  refine eq_of_derivative_eq ?_ ?_
  · rw [derivative_legendre, derivative_quarticΓ, hJ]
  · rw [constantCoeff_legendre]
    simp only [quarticW, quarticΓ, map_sub, map_add, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    norm_num

/-- **The 1PI vertices of the quartic model at first order**: the four-point vertex `4! [φ⁴]Γ = g`, the inverse
propagator with the tadpole `2 [φ²]Γ = 1 + g/2`, and the vacuum figure-eight `Γ(0) = g/8`. -/
theorem legendre_quartic_vertices :
    24 * coeff 4 (legendre quarticW legendreData_quarticW) = gε ∧
      2 * coeff 2 (legendre quarticW legendreData_quarticW) = 1 + qd (1 / 2) * gε ∧
      constantCoeff (legendre quarticW legendreData_quarticW) = qd (1 / 8) * gε := by
  rw [legendre_quartic]
  refine ⟨?_, ?_, ?_⟩
  · simp only [quarticΓ, map_add, mul_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
    linear_combination twentyfour_mul_e24
  · simp only [quarticΓ, map_add, mul_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
    linear_combination two_mul_half + twelve_mul_e24
  · simp only [quarticΓ, map_add, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    norm_num
    linear_combination three_mul_e24

end quartic

end Lightlike.FieldTheory
