import Lightlike.GR.ParkeTaylorAll

/-!
# A BCFW shift with a boundary term misses the amplitude

The BCFW recursion reads `A(0) = −Σ_P Res_{z = z_P} A(z)/z` over the finite poles `z_P ≠ 0` of the shifted amplitude,
which holds when `A(z) → 0` as `z → ∞` (no boundary term). For the MHV amplitudes the `[+, −⟩` shift (a positive
square spinor and a negative angle spinor) has a boundary term (Elvang-Huang (3.11)), and the residue sum misses the
amplitude. This file shows it on an explicit four-gluon point.

The Parke-Taylor amplitude `⟨01⟩⁴/(⟨01⟩⟨12⟩⟨23⟩⟨30⟩)` (negative gluons `0, 1`) at `λ = (1, 0), (0, 1), (1, 1), (1, 2)`:

* under the **bad shift** `|0̂⟩ = |0⟩ − z|2⟩` (a `[2, 0⟩` shift: `2` positive, `0` negative) it is `(1 − z)³/(2 − z)`
  (`badAmp_eq`), which grows like `z²` (`badAmp_not_vanish`); `A(z)/z` is holomorphic off `{0, 2}`, the residue at
  `2` is `1/2` and `A(0) = 1/2`, so `A(0) ≠ −Res₂` (`badShift_residue_misses`);
* under the **good shift** `|2̂⟩ = |2⟩ − z|1⟩` (a `[1, 2⟩` shift: `1` negative, `2` positive) it is `1/(2(1 + z))`
  (`goodAmp_eq`), which tends to `0`; `A(z)/z` is holomorphic off `{0, −1}`, the residue at `−1` is `−1/2`, so
  `A(0) = −Res₋₁` (`goodShift_residue_recovers`), the control.

Residues of simple poles are limits `lim_{z → p, z ≠ p} (z − p) A(z)/z`. Numerical check before the proof (Python,
exact fractions): bad shift `A(0) = 1/2`, pole `a = 2`, `Res = 1/2`, `A(0) + Res = 1`, `A(10⁶) ≈ 10¹²`; good shift pole
`b = −1`, `Res = −1/2`, `A(0) + Res = 0`, `A(10⁶) ≈ 5·10⁻⁷`.
-/

open Filter Topology

noncomputable section

namespace Lightlike.SpinorHelicity

/-- The angle spinors of the four-gluon point. -/
def pt4 : Fin 4 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

/-- The bad shift `|0̂⟩ = |0⟩ − z|2⟩`. -/
def badLt (z : ℂ) : Fin 4 → Fin 2 → ℂ := ![pt4 0 - z • pt4 2, pt4 1, pt4 2, pt4 3]

/-- The good shift `|2̂⟩ = |2⟩ − z|1⟩`. -/
def goodLt (z : ℂ) : Fin 4 → Fin 2 → ℂ := ![pt4 0, pt4 1, pt4 2 - z • pt4 1, pt4 3]

/-- The Parke-Taylor amplitude with negative gluons `0, 1` under the bad shift. -/
def badAmp (z : ℂ) : ℂ := parkeTaylor (badLt z 0) (badLt z 1) (badLt z)

/-- The Parke-Taylor amplitude with negative gluons `0, 1` under the good shift. -/
def goodAmp (z : ℂ) : ℂ := parkeTaylor (goodLt z 0) (goodLt z 1) (goodLt z)

/-- The cyclic denominator of four gluons. -/
lemma cycDen_fourGluons (s : Fin 4 → Fin 2 → ℂ) :
    cycDen s = angleBr (s 0) (s 1) * angleBr (s 1) (s 2) * angleBr (s 2) (s 3) * angleBr (s 3) (s 0) := by
  simp [cycDen, Fin.prod_univ_four]

/-- **The amplitude under the bad shift** is `(1 − z)³/(2 − z)`. -/
lemma badAmp_eq (z : ℂ) : badAmp z = (1 - z) ^ 3 / (2 - z) := by
  have e0 : angleBr (badLt z 0) (badLt z 1) = 1 - z := by simp [badLt, pt4, angleBr_eq]
  have e1 : angleBr (badLt z 1) (badLt z 2) = -1 := by simp [badLt, pt4, angleBr_eq]
  have e2 : angleBr (badLt z 2) (badLt z 3) = 1 := by simp [badLt, pt4, angleBr_eq]; norm_num
  have e3 : angleBr (badLt z 3) (badLt z 0) = z - 2 := by simp [badLt, pt4, angleBr_eq]; ring
  unfold badAmp parkeTaylor
  rw [cycDen_fourGluons, e0, e1, e2, e3]
  by_cases h1 : z = 1
  · subst h1; norm_num
  by_cases h2 : z = 2
  · subst h2; norm_num
  have h1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h2' : (2 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have h2'' : z - 2 ≠ 0 := sub_ne_zero.2 h2
  field_simp
  ring

/-- **The amplitude under the good shift** is `1/(2(1 + z))`. -/
lemma goodAmp_eq (z : ℂ) : goodAmp z = 1 / (2 * (1 + z)) := by
  have e0 : angleBr (goodLt z 0) (goodLt z 1) = 1 := by simp [goodLt, pt4, angleBr_eq]
  have e1 : angleBr (goodLt z 1) (goodLt z 2) = -1 := by simp [goodLt, pt4, angleBr_eq]
  have e2 : angleBr (goodLt z 2) (goodLt z 3) = 1 + z := by simp [goodLt, pt4, angleBr_eq]; ring
  have e3 : angleBr (goodLt z 3) (goodLt z 0) = -2 := by simp [goodLt, pt4, angleBr_eq]
  unfold goodAmp parkeTaylor
  rw [cycDen_fourGluons, e0, e1, e2, e3]
  congr 1 <;> ring

/-- **The bad-shift amplitude does not vanish at infinity**: `‖A(z)‖ ≥ 1` at points of arbitrarily large modulus. -/
theorem badAmp_not_vanish (R : ℝ) : ∃ z : ℂ, R < ‖z‖ ∧ 1 ≤ ‖badAmp z‖ := by
  set x : ℝ := max R 3 + 1 with hxdef
  have hx3 : 3 ≤ max R 3 := le_max_right _ _
  have hxR : R ≤ max R 3 := le_max_left _ _
  have h2 : 0 < x - 2 := by linarith
  refine ⟨(x : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · rw [badAmp_eq]
    have hr : ((1 - (x : ℂ)) ^ 3 / (2 - (x : ℂ))) = (((x - 1) ^ 3 / (x - 2) : ℝ) : ℂ) := by
      push_cast
      rw [show (1 - (x : ℂ)) ^ 3 = -(((x : ℂ) - 1) ^ 3) by ring, show (2 : ℂ) - x = -((x : ℂ) - 2) by ring,
        neg_div_neg_eq]
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos (by linarith) 3) h2),
      le_div_iff₀ h2]
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x - 2), mul_pos h2 h2]

/-- `A(z)/z` for the bad shift is holomorphic off its poles `0` and `2`. -/
theorem badShift_differentiableOn : DifferentiableOn ℂ (fun z => badAmp z / z) {0, 2}ᶜ := by
  have h : (fun z => badAmp z / z) = fun z => (1 - z) ^ 3 / ((2 - z) * z) := by
    funext z; rw [badAmp_eq, div_div]
  rw [h]
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hz.2)) hz.1

/-- The residue of `A(z)/z` at the bad-shift pole `z = 2` is `1/2`. -/
theorem badShift_residue_two : Tendsto (fun z => (z - 2) * (badAmp z / z)) (𝓝[≠] 2) (𝓝 (1 / 2)) := by
  have hc : ContinuousAt (fun z : ℂ => -(1 - z) ^ 3 / z) 2 :=
    ContinuousAt.div (by fun_prop) continuousAt_id two_ne_zero
  have hv : -(1 - (2 : ℂ)) ^ 3 / 2 = 1 / 2 := by norm_num
  have ht := hc.tendsto
  rw [hv] at ht
  refine Tendsto.congr' ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz2 : (2 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [badAmp_eq]
  by_cases h0 : z = 0
  · subst h0; simp
  · field_simp
    ring

/-- **A shift with a boundary term misses the amplitude** (the bad `[2, 0⟩` shift of the four-gluon Parke-Taylor
amplitude at the explicit point): the shifted amplitude does not vanish at infinity, `A(z)/z` is holomorphic off
`{0, 2}`, its residue at the only pole `z = 2 ≠ 0` is `1/2`, and `A(0) = 1/2 ≠ −1/2`: the residue sum of the BCFW
recursion misses the amplitude. -/
theorem badShift_residue_misses :
    (∀ R : ℝ, ∃ z : ℂ, R < ‖z‖ ∧ 1 ≤ ‖badAmp z‖) ∧
      DifferentiableOn ℂ (fun z => badAmp z / z) {0, 2}ᶜ ∧
      Tendsto (fun z => (z - 2) * (badAmp z / z)) (𝓝[≠] 2) (𝓝 (1 / 2)) ∧
      badAmp 0 ≠ -(1 / 2) := by
  refine ⟨badAmp_not_vanish, badShift_differentiableOn, badShift_residue_two, ?_⟩
  rw [badAmp_eq]; norm_num

/-- The good-shift amplitude tends to `0` at infinity. -/
theorem goodAmp_vanish (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖goodAmp z‖ < ε := by
  refine ⟨1 + 1 / ε, fun z hz => ?_⟩
  rw [goodAmp_eq]
  have hle : ‖z‖ ≤ ‖1 + z‖ + 1 := by
    have := norm_sub_le (1 + z) 1
    simpa using this
  have h1 : 1 / ε < ‖1 + z‖ := by linarith
  have hpos : 0 < ‖1 + z‖ := lt_trans (by positivity) h1
  rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at h1
  nlinarith

/-- `A(z)/z` for the good shift is holomorphic off its poles `0` and `−1`. -/
theorem goodShift_differentiableOn : DifferentiableOn ℂ (fun z => goodAmp z / z) {0, -1}ᶜ := by
  have h : (fun z => goodAmp z / z) = fun z => 1 / (2 * (1 + z) * z) := by
    funext z; rw [goodAmp_eq, div_div]
  rw [h]
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  have h1 : (1 : ℂ) + z ≠ 0 := fun h => hz.2 (by linear_combination h)
  exact mul_ne_zero (mul_ne_zero two_ne_zero h1) hz.1

/-- The residue of `A(z)/z` at the good-shift pole `z = −1` is `−1/2`. -/
theorem goodShift_residue : Tendsto (fun z => (z - (-1)) * (goodAmp z / z)) (𝓝[≠] (-1)) (𝓝 (-1 / 2)) := by
  have hc : ContinuousAt (fun z : ℂ => 1 / (2 * z)) (-1) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hv : (1 : ℂ) / (2 * -1) = -1 / 2 := by norm_num
  have ht := hc.tendsto
  rw [hv] at ht
  refine Tendsto.congr' ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1 : (1 : ℂ) + z ≠ 0 := fun h => hz (Set.mem_singleton_iff.2 (by linear_combination h))
  rw [goodAmp_eq]
  by_cases h0 : z = 0
  · subst h0; simp
  · field_simp
    ring

/-- **Control: a good shift recovers the amplitude** (the `[1, 2⟩` shift of the same amplitude): the shifted
amplitude tends to `0` at infinity, `A(z)/z` is holomorphic off `{0, −1}`, its residue at the only pole `z = −1` is
`−1/2`, and `A(0) = 1/2 = −Res₋₁`. -/
theorem goodShift_residue_recovers :
    (∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖goodAmp z‖ < ε) ∧
      DifferentiableOn ℂ (fun z => goodAmp z / z) {0, -1}ᶜ ∧
      Tendsto (fun z => (z - (-1)) * (goodAmp z / z)) (𝓝[≠] (-1)) (𝓝 (-1 / 2)) ∧
      goodAmp 0 = -(-1 / 2) := by
  refine ⟨goodAmp_vanish, goodShift_differentiableOn, goodShift_residue, ?_⟩
  rw [goodAmp_eq]; norm_num

end Lightlike.SpinorHelicity
