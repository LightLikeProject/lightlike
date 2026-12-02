import Mathlib
import Lightlike.TuraevViro.CraneYetterVertexFour

/-!
# The factors of the Crane–Yetter weight at `q = e^{iπ/4}` on colourings by `{0, 1}`

On a colouring by `{0, 1}` that satisfies the theta parities, every factor of `craneYetterWeight 4` is a monomial in
`√2` and `ζ = e^{iπ/16}`: the triangle factor `Δ = (-√2)^c` (`tlDelta_four_le_one`), the theta graph `(-√2)^e` with
`e = [a + b + c > 0]` (`tlTheta_four_le_one`), hence the tetrahedron factor `Δ_i/(θ₁θ₂)` (`cyTetWeight_four`), and the
complex conjugate of `ζ` is `ζ³¹` (`conj_zeta32`), which gives the vertex on a 4-simplex of orientation `-1`.
-/

open Finset Lightlike.TV

noncomputable section

namespace Lightlike.TV
/-- The signed dimension at `r = 4` of a colour `≤ 1`: `Δ = (-√2)^c`. -/
lemma tlDelta_four_le_one {c : ℕ} (hc : c ≤ 1) : ((tlDelta 4 c : ℝ) : ℂ) = (-((Real.sqrt 2 : ℝ) : ℂ)) ^ c := by
  interval_cases c
  · simp [tlDelta, qnum_four_one]
  · simp [tlDelta, qnum_four_two]
/-- The theta graph at `r = 4` on an even triad of colours `≤ 1`: `θ = (-√2)^e`, `e = [a + b + c > 0]`. -/
lemma tlTheta_four_le_one {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hp : (a + b + c) % 2 = 0) :
    tlTheta 4 a b c = (-Real.sqrt 2) ^ (if a + b + c = 0 then 0 else 1) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> (try norm_num at hp) <;>
    norm_num [tlTheta, qAdm, Lightlike.Pentagon.Tri, qfact_four_zero, qfact_four_one, qfact_four_two]

/-- The complex conjugate of `ζ = e^{iπ/16}` is `ζ³¹ = ζ⁻¹`. -/
lemma conj_zeta32 : (starRingEnd ℂ) zeta32 = zeta32 ^ 31 := by
  have h32 : zeta32 ^ 32 = 1 := by rw [show 32 = 16 * 2 by norm_num, pow_mul, zeta32_pow_sixteen]; norm_num
  rw [zeta32, ← Complex.exp_conj]
  have : (starRingEnd ℂ) (Complex.I * Real.pi / 16) = -(Complex.I * Real.pi / 16) := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [this, Complex.exp_neg, ← zeta32]
  field_simp [zeta32_ne_zero]
  exact h32.symm

variable {V : Type*} [LinearOrder V]

/-- **The tetrahedron factor at `r = 4`** on a colouring by `{0, 1}` with the theta parities:
`Δ_i / (θ₁ θ₂) = (-√2)^i / ((-√2)^{e₁} (-√2)^{e₂})`. -/
lemma cyTetWeight_four {col : Finset V → ℕ} {t : Finset V} (h4 : #t = 4) (hc : ∀ f, col f ≤ 1)
    (p1 : (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0)
    (p2 : (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0) :
    cyTetWeight 4 col t = (-Real.sqrt 2) ^ col t /
      ((-Real.sqrt 2) ^ (if col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2)) = 0
          then 0 else 1) *
        (-Real.sqrt 2) ^ (if col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3)) = 0
          then 0 else 1)) := by
  unfold cyTetWeight
  rw [dite_eq_left h4]
  simp only
  rw [tlTheta_four_le_one (hc _) (hc _) (hc _) p1, tlTheta_four_le_one (hc _) (hc _) (hc _) p2]
  have hd := tlDelta_four_le_one (hc t)
  have : tlDelta 4 (col t) = (-Real.sqrt 2) ^ col t := by exact_mod_cast hd
  rw [this]

end Lightlike.TV
