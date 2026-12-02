import Mathlib
import Lightlike.TuraevViro.CraneYetter

/-!
# The Crane–Yetter weights at `q = e^{iπ/4}` on colourings by `{0, 1}`: support and the primitive values

Two ingredients for evaluating the Crane–Yetter state sum exactly at `r = 4` on colourings by `{0, 1}`.

* **Support.** A colouring with nonzero weight satisfies, on every tetrahedron `t = {v₀ < v₁ < v₂ < v₃}`, the parity
  conditions of its two theta graphs: `c(t) + c(t∖v₀) + c(t∖v₂)` and `c(t) + c(t∖v₁) + c(t∖v₃)` are even
  (`tet_parity_of_weight_ne_zero`), for every `r`. On colourings by `{0, 1}` the colour of `t` is then forced and the
  colours of the triangles form a `ℤ/2` 2-cocycle.
* **Primitive values at `r = 4`.** With `ζ = e^{iπ/16}` (`zeta32`, `zeta32_pow_sixteen : ζ¹⁶ = -1`), the half twist is
  `qHalf 4 = ζ²` (`qHalf_four`), the braiding eigenvalue is `Rbr 4 a b c = ± ζ^k` (`Rbr_four`), and the quantum
  integers are `[1] = 1`, `[2] = √2`, `[3] = 1`, `[4] = 0` with `√2 = ζ⁴ - ζ¹²` (`sqrt_two_eq_zeta32`). So every
  weight at `r = 4` is a rational function of `ζ`, and an identity between two of them is a polynomial identity modulo
  `ζ¹⁶ + 1`.
-/

open Finset Lightlike.Pentagon Lightlike.FourD Complex

noncomputable section

namespace Lightlike.TV

/-! ### Support -/

lemma qAdm_of_tlTheta_ne_zero {r a b c : ℕ} (h : tlTheta r a b c ≠ 0) : qAdm r a b c := by
  by_contra hn
  exact h (by simp [tlTheta, hn])

lemma parity_of_tlTheta_ne_zero {r a b c : ℕ} (h : tlTheta r a b c ≠ 0) : (a + b + c) % 2 = 0 :=
  (qAdm_of_tlTheta_ne_zero h).1.1

variable {V : Type*} [LinearOrder V]

/-- **A tetrahedron of nonzero weight satisfies the parity of its two theta graphs.** -/
lemma tet_parity_of_cyTetWeight_ne_zero {r : ℕ} {col : Finset V → ℕ} {t : Finset V} (h4 : #t = 4)
    (h : cyTetWeight r col t ≠ 0) :
    (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0 ∧
      (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0 := by
  unfold cyTetWeight at h
  rw [dite_eq_left h4] at h
  simp only at h
  have hθ : tlTheta r (col t) (col (t.erase (t.orderEmbOfFin h4 0))) (col (t.erase (t.orderEmbOfFin h4 2))) *
      tlTheta r (col t) (col (t.erase (t.orderEmbOfFin h4 1))) (col (t.erase (t.orderEmbOfFin h4 3))) ≠ 0 := by
    intro h0; rw [h0, div_zero] at h; exact h rfl
  exact ⟨parity_of_tlTheta_ne_zero (left_ne_zero_of_mul hθ), parity_of_tlTheta_ne_zero (right_ne_zero_of_mul hθ)⟩

/-- **A colouring of nonzero weight satisfies the theta parities on every tetrahedron.** -/
theorem tet_parity_of_weight_ne_zero {r : ℕ} {K : Complex4 V} {o : Finset V → ℤ} {col : Finset V → ℕ}
    (h : craneYetterWeight r K o col ≠ 0) {t : Finset V} (ht : t ∈ K.tets) (h4 : #t = 4) :
    (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0 ∧
      (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0 := by
  unfold craneYetterWeight at h
  have hAB : (∏ f ∈ K.tris, (tlDelta r (col f) : ℂ)) * (∏ t ∈ K.tets, (cyTetWeight r col t : ℂ)) ≠ 0 :=
    left_ne_zero_of_mul h
  have hT : (∏ t ∈ K.tets, (cyTetWeight r col t : ℂ)) ≠ 0 := right_ne_zero_of_mul hAB
  have ht' : (cyTetWeight r col t : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 hT t ht
  exact tet_parity_of_cyTetWeight_ne_zero h4 (by exact_mod_cast ht')

/-! ### The primitive values at `r = 4` -/

/-- **The 32nd root of unity** `ζ = e^{iπ/16}`; `q = e^{iπ/4} = ζ⁴`. -/
def zeta32 : ℂ := Complex.exp (Complex.I * Real.pi / 16)

lemma zeta32_pow (k : ℕ) : zeta32 ^ k = Complex.exp (Complex.I * Real.pi * k / 16) := by
  rw [zeta32, ← Complex.exp_nat_mul]; congr 1; ring

/-- `ζ¹⁶ = -1`: `ζ = e^{iπ/16}` is a primitive 32nd root of unity. -/
lemma zeta32_pow_sixteen : zeta32 ^ 16 = -1 := by
  rw [zeta32_pow]
  have : Complex.I * Real.pi * ((16 : ℕ) : ℂ) / 16 = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma zeta32_ne_zero : zeta32 ≠ 0 := Complex.exp_ne_zero _

/-- `qHalf 4 = ζ²`. -/
lemma qHalf_four : qHalf 4 = zeta32 ^ 2 := by
  rw [qHalf, zeta32_pow]; congr 1; push_cast; ring

lemma zeta32_zpow (k : ℤ) : zeta32 ^ k = Complex.exp (Complex.I * Real.pi * k / 16) := by
  rw [zeta32, ← Complex.exp_int_mul]; congr 1; ring

/-- `√2 = ζ⁴ - ζ¹²`, i.e. `2 cos(π/4)`. -/
lemma sqrt_two_eq_zeta32 : ((Real.sqrt 2 : ℝ) : ℂ) = zeta32 ^ 4 - zeta32 ^ 12 := by
  have e4 : zeta32 ^ 4 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [zeta32_pow]
    have : Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 16 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
  have e12 : zeta32 ^ 12 = ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [zeta32_pow]
    have : Complex.I * Real.pi * ((12 : ℕ) : ℂ) / 16 = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [e4, e12]
  push_cast
  ring

/-- **The braiding eigenvalue at `r = 4`** is `± ζ^k`, `k = c(c+2) - a(a+2) - b(b+2)`. -/
lemma Rbr_four (a b c : ℕ) :
    Rbr 4 a b c = (-1 : ℂ) ^ ((a + b - c) / 2) *
      zeta32 ^ ((((c * (c + 2) : ℕ) : ℤ) - ((a * (a + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ))) := by
  rw [Rbr, zeta32_zpow]
  congr 2
  push_cast
  ring

lemma qnum_four_one : qnum 4 1 = 1 := qnum_one (by norm_num)

lemma qnum_four_two : qnum 4 2 = Real.sqrt 2 := by
  have h1 : Real.sin (2 * Real.pi / 4) = 1 := by rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [qnum, show ((2 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = 2 * Real.pi / 4 by push_cast; ring, h1,
    show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four]
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma qnum_four_three : qnum 4 3 = 1 := by
  have := qnum_sub (r := 4) (n := 1) (by norm_num) (by norm_num)
  rw [show 4 - 1 = 3 from rfl] at this
  rw [this, qnum_four_one]

lemma qnum_four_four : qnum 4 4 = 0 := qnum_self (by norm_num)

end Lightlike.TV
