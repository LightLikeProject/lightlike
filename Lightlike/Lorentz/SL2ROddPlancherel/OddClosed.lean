import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockDefs
import Lightlike.Lorentz.SL2ROddPlancherel.OddCasimir
import Lightlike.Lorentz.SL2ROddPlancherel.ComplexFourier

/-!
# The closed forms of the odd block profiles

A profile of ladder type `(l, r)` with `l + r = ±p`, `p` a natural number, has the closed form
`sinh^p ξ · u(cosh ξ)` with `u` smooth on `(-1, ∞)` and vanishing for large arguments (`Closed p`).  The ladder steps
preserve the closed form and change the order `p` by `±1`:

* a raising step `ladUp λ r` of a profile of order `p = λ + r` gives order `p + 1`, `ũ = u' + r u / (v + 1)`;
* a raising step of a profile of order `p + 1 = -(λ + r)` gives order `p`, `ũ = ((p + 1 - λ) v - r) u + (v² - 1) u'`.
-/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The derivative of a closed form on `ξ > 0`. -/
lemma hasDerivAt_closedForm {u : ℝ → ℂ} (hu : ContDiffOn ℝ ∞ u (Ioi (-1))) (p : ℕ) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => ((Real.sinh ξ ^ p : ℝ) : ℂ) * u (Real.cosh ξ))
      (((p : ℂ) * ((Real.sinh ξ : ℝ) : ℂ) ^ (p - 1) * ((Real.cosh ξ : ℝ) : ℂ)) * u (Real.cosh ξ) +
        ((Real.sinh ξ ^ p : ℝ) : ℂ) * (((Real.sinh ξ : ℝ) : ℂ) * deriv u (Real.cosh ξ))) ξ := by
  have hc1 : (-1 : ℝ) < Real.cosh ξ := by linarith [Real.one_le_cosh ξ]
  have hud : DifferentiableAt ℝ u (Real.cosh ξ) :=
    ((hu.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hc1))
  have h1 : HasDerivAt (fun ξ : ℝ => Real.sinh ξ ^ p) ((p : ℝ) * Real.sinh ξ ^ (p - 1) * Real.cosh ξ) ξ :=
    (Real.hasDerivAt_sinh ξ).pow p
  have h2 : HasDerivAt (fun ξ : ℝ => u (Real.cosh ξ)) (Real.sinh ξ • deriv u (Real.cosh ξ)) ξ :=
    hud.hasDerivAt.scomp ξ (Real.hasDerivAt_cosh ξ)
  rw [Complex.real_smul] at h2
  exact (h1.ofReal_comp.mul h2).congr_deriv (by push_cast; ring)

/-- The algebra of a raising step of order `p = λ + r`, for `p = q + 1`. -/
lemma alg_pos_succ (s c a r U U' : ℂ) (q : ℕ) (hs : s ≠ 0) (hc1 : c + 1 ≠ 0) (hrel : c ^ 2 - s ^ 2 = 1)
    (hp : (q : ℂ) + 1 = a + r) :
    ((q : ℂ) + 1) * s ^ q * c * U + s ^ (q + 1) * (s * U') - (a * (c / s) + r / s) * (s ^ (q + 1) * U) =
      s ^ (q + 1 + 1) * (U' + r / (c + 1) * U) := by
  have hq : (q : ℂ) = a + r - 1 := by linear_combination hp
  rw [hq]
  field_simp
  linear_combination (r * s ^ (q + 1) * U) * hrel

/-- The algebra of a raising step of order `0 = λ + r`. -/
lemma alg_pos_zero (s c a r U U' : ℂ) (hs : s ≠ 0) (hc1 : c + 1 ≠ 0) (hrel : c ^ 2 - s ^ 2 = 1)
    (hp : (0 : ℂ) = a + r) :
    (a * (c / s) + r / s) * (1 * U) * (-1) + 1 * (s * U') = s ^ (0 + 1) * (U' + r / (c + 1) * U) := by
  have ha : a = -r := by linear_combination -hp
  rw [ha]
  field_simp
  linear_combination (r * U) * hrel

lemma contDiffOn_oneAdd_inv (r : ℝ) :
    ContDiffOn ℝ ∞ (fun v : ℝ => ((r / (v + 1) : ℝ) : ℂ)) (Ioi (-1)) := by
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
  refine contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) fun v hv => ?_
  have : (-1 : ℝ) < v := hv
  linarith

/-- The derivative of a function vanishing for large arguments vanishes there too. -/
lemma deriv_eq_zero_of_large {u : ℝ → ℂ} {R : ℝ} (hR : ∀ v, R < v → u v = 0) {v : ℝ} (hv : R < v) :
    deriv u v = 0 := by
  have : u =ᶠ[nhds v] fun _ => (0 : ℂ) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy using hR y hy
  rw [this.deriv_eq]; simp

/-- **A raising step of order `p = λ + r` raises the order**: `ũ = u' + r u / (v + 1)`. -/
lemma closed_ladUp_pos {a r : ℝ} {p : ℕ} (hp : (p : ℝ) = a + r) {f : ℝ → ℂ} (hf : Closed p f) :
    Closed (p + 1) (ladUp a r f) := by
  obtain ⟨u, hu, ⟨R, hR⟩, hfu⟩ := hf
  refine ⟨fun v => deriv u v + ((r / (v + 1) : ℝ) : ℂ) * u v, ?_, ⟨R, fun v hv => ?_⟩, fun ξ hξ => ?_⟩
  · exact (hu.deriv_of_isOpen isOpen_Ioi (by simp)).add ((contDiffOn_oneAdd_inv r).mul hu)
  · simp [deriv_eq_zero_of_large hR hv, hR v hv]
  · have hfeq : f =ᶠ[nhds ξ] fun ξ : ℝ => ((Real.sinh ξ ^ p : ℝ) : ℂ) * u (Real.cosh ξ) := by
      filter_upwards [Ioi_mem_nhds hξ] with y hy using hfu y hy
    have hs : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.2 hξ).ne'
    have hsC : ((Real.sinh ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    have hc1 : ((Real.cosh ξ : ℝ) : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < Real.cosh ξ + 1 := by linarith [Real.cosh_pos ξ]
      exact_mod_cast this.ne'
    have hrel : ((Real.cosh ξ : ℝ) : ℂ) ^ 2 - ((Real.sinh ξ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq ξ
    unfold ladUp
    rw [hfeq.deriv_eq, (hasDerivAt_closedForm hu p ξ).deriv, hfu ξ hξ]
    simp only [ladCoeff]
    have hpC : (p : ℂ) = (a : ℂ) + r := by exact_mod_cast hp
    rcases p with _ | q
    · have := alg_pos_zero ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a r (u (Real.cosh ξ))
        (deriv u (Real.cosh ξ)) hsC hc1 hrel (by simpa using hpC)
      push_cast at this ⊢
      linear_combination this
    · have := alg_pos_succ ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a r (u (Real.cosh ξ))
        (deriv u (Real.cosh ξ)) q hsC hc1 hrel (by push_cast at hpC; exact hpC)
      push_cast at this ⊢
      linear_combination this

/-- The algebra of a raising step of a profile of order `p + 1`. -/
lemma alg_down (s c a r U U' : ℂ) (p : ℕ) (hs : s ≠ 0) (hrel : c ^ 2 - s ^ 2 = 1) :
    (((p + 1 : ℕ) : ℂ) * s ^ (p + 1 - 1) * c) * U + s ^ (p + 1) * (s * U') -
        (a * (c / s) + r / s) * (s ^ (p + 1) * U) =
      s ^ p * ((((p : ℂ) + 1 - a) * c - r) * U + (c ^ 2 - 1) * U') := by
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  linear_combination (-(s ^ p) * U' * s) * hrel

/-- **A raising step lowers the order of a profile of negative type**: for any `a, r`,
`Closed (p + 1) f → Closed p (ladUp a r f)`, with `ũ = ((p + 1 - a) v - r) u + (v² - 1) u'`. -/
lemma closed_ladUp_down (a r : ℝ) {p : ℕ} {f : ℝ → ℂ} (hf : Closed (p + 1) f) :
    Closed p (ladUp a r f) := by
  obtain ⟨u, hu, ⟨R, hR⟩, hfu⟩ := hf
  refine ⟨fun v => (((p + 1 - a) * v - r : ℝ) : ℂ) * u v + ((v ^ 2 - 1 : ℝ) : ℂ) * deriv u v, ?_,
    ⟨R, fun v hv => ?_⟩, fun ξ hξ => ?_⟩
  · have e1 : ContDiffOn ℝ ∞ (fun v : ℝ => (((p + 1 - a) * v - r : ℝ) : ℂ)) (Ioi (-1)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const)))
    have e2 : ContDiffOn ℝ ∞ (fun v : ℝ => ((v ^ 2 - 1 : ℝ) : ℂ)) (Ioi (-1)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_id.pow 2).sub contDiffOn_const))
    exact (e1.mul hu).add (e2.mul (hu.deriv_of_isOpen isOpen_Ioi (by simp)))
  · simp [deriv_eq_zero_of_large hR hv, hR v hv]
  · have hfeq : f =ᶠ[nhds ξ] fun ξ : ℝ => ((Real.sinh ξ ^ (p + 1) : ℝ) : ℂ) * u (Real.cosh ξ) := by
      filter_upwards [Ioi_mem_nhds hξ] with y hy using hfu y hy
    have hsC : ((Real.sinh ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 hξ).ne'
    have hrel : ((Real.cosh ξ : ℝ) : ℂ) ^ 2 - ((Real.sinh ξ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq ξ
    unfold ladUp
    rw [hfeq.deriv_eq, (hasDerivAt_closedForm hu (p + 1) ξ).deriv, hfu ξ hξ]
    simp only [ladCoeff]
    have := alg_down ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a r (u (Real.cosh ξ))
      (deriv u (Real.cosh ξ)) p hsC hrel
    push_cast at this ⊢
    linear_combination this

/-- The algebra of a lowering step of order `p = -(a + b) = q + 1`. -/
lemma alg_dn_succ (s c a b U U' : ℂ) (q : ℕ) (hs : s ≠ 0) (hc1 : c + 1 ≠ 0) (hrel : c ^ 2 - s ^ 2 = 1)
    (hp : (q : ℂ) + 1 = -(a + b)) :
    -(((q : ℂ) + 1) * s ^ q * c * U + s ^ (q + 1) * (s * U')) - (a * (c / s) + b / s) * (s ^ (q + 1) * U) =
      s ^ (q + 1 + 1) * (-U' + b / (c + 1) * U) := by
  have hq : (q : ℂ) = -(a + b) - 1 := by linear_combination hp
  rw [hq]
  field_simp
  linear_combination (b * s ^ (q + 1) * U) * hrel

/-- The algebra of a lowering step of order `0 = -(a + b)`. -/
lemma alg_dn_zero (s c a b U U' : ℂ) (hs : s ≠ 0) (hc1 : c + 1 ≠ 0) (hrel : c ^ 2 - s ^ 2 = 1)
    (hp : (0 : ℂ) = -(a + b)) :
    -(0 * c * U + 1 * (s * U')) - (a * (c / s) + b / s) * (1 * U) = s ^ (0 + 1) * (-U' + b / (c + 1) * U) := by
  have ha : a = -b := by linear_combination hp
  subst ha
  field_simp
  linear_combination (b * U) * hrel

/-- **A lowering step of order `p = -(a + b)` raises the order**: `ũ = -u' + b u / (v + 1)`. -/
lemma closed_ladDown_neg {a b : ℝ} {p : ℕ} (hp : (p : ℝ) = -(a + b)) {f : ℝ → ℂ} (hf : Closed p f) :
    Closed (p + 1) (ladDown a b f) := by
  obtain ⟨u, hu, ⟨R, hR⟩, hfu⟩ := hf
  refine ⟨fun v => -deriv u v + ((b / (v + 1) : ℝ) : ℂ) * u v, ?_, ⟨R, fun v hv => ?_⟩, fun ξ hξ => ?_⟩
  · exact (hu.deriv_of_isOpen isOpen_Ioi (by simp)).neg.add ((contDiffOn_oneAdd_inv b).mul hu)
  · simp [deriv_eq_zero_of_large hR hv, hR v hv]
  · have hfeq : f =ᶠ[nhds ξ] fun ξ : ℝ => ((Real.sinh ξ ^ p : ℝ) : ℂ) * u (Real.cosh ξ) := by
      filter_upwards [Ioi_mem_nhds hξ] with y hy using hfu y hy
    have hsC : ((Real.sinh ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 hξ).ne'
    have hc1 : ((Real.cosh ξ : ℝ) : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < Real.cosh ξ + 1 := by linarith [Real.cosh_pos ξ]
      exact_mod_cast this.ne'
    have hrel : ((Real.cosh ξ : ℝ) : ℂ) ^ 2 - ((Real.sinh ξ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq ξ
    unfold ladDown
    rw [hfeq.deriv_eq, (hasDerivAt_closedForm hu p ξ).deriv, hfu ξ hξ]
    simp only [ladCoeff]
    have hpC : (p : ℂ) = -((a : ℂ) + b) := by exact_mod_cast hp
    rcases p with _ | q
    · have := alg_dn_zero ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a b (u (Real.cosh ξ))
        (deriv u (Real.cosh ξ)) hsC hc1 hrel (by simpa using hpC)
      push_cast at this ⊢
      linear_combination this
    · have := alg_dn_succ ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a b (u (Real.cosh ξ))
        (deriv u (Real.cosh ξ)) q hsC hc1 hrel (by push_cast at hpC; exact hpC)
      push_cast at this ⊢
      linear_combination this

/-- The base profile has the closed form of order `0`. -/
lemma closed_prof0 {G : ℝ → ℂ} (h : IsGen G) : Closed 0 (prof0 G) := by
  obtain ⟨hG, hc⟩ := h
  obtain ⟨T, hT0, hT⟩ := exists_zero_of_abs_gt hc
  refine ⟨fun v => ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) * G v, ?_, ⟨T, fun v hv => ?_⟩, fun ξ hξ => ?_⟩
  · have e : ContDiffOn ℝ ∞ (fun v : ℝ => Real.sqrt (2 * (1 + v))) (Ioi (-1)) :=
      (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).sqrt fun v hv => by
        have : (-1 : ℝ) < v := hv
        simp only [id]
        intro h0
        linarith
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn e).mul hG.contDiffOn
  · show ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) * G v = 0
    rw [hT v (by rw [abs_of_pos (by linarith)]; exact hv), mul_zero]
  · have hc2 : (2 * Real.cosh (ξ / 2)) ^ 2 = 2 * (1 + Real.cosh ξ) := by
      have hc : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2 := by
        conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
        exact Real.cosh_two_mul _
      have hpq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
      rw [hc]; linear_combination (2 : ℝ) * hpq
    simp only [prof0, pow_zero, Complex.ofReal_one, one_mul]
    rw [← hc2, Real.sqrt_sq (by positivity)]

/-- The closed form of the lowering chain `oppLow G l`: order `l`. -/
lemma closed_oppLow {G : ℝ → ℂ} (h : IsGen G) (l : ℕ) : Closed l (oppLow G l) := by
  induction l with
  | zero => exact closed_prof0 h
  | succ l ih =>
    refine closed_ladDown_neg ?_ ih
    ring

/-- **The closed form of every opposite-sign block**: order `|s - l|`. -/
lemma closed_oppProf {G : ℝ → ℂ} (h : IsGen G) (s l : ℕ) :
    Closed (Int.natAbs ((s : ℤ) - l)) (oppProf G s l) := by
  induction s with
  | zero => simpa [oppProf] using closed_oppLow h l
  | succ s ih =>
    rcases le_or_gt l s with hls | hls
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hls
      have e1 : Int.natAbs (((l + d : ℕ) : ℤ) - l) = d := by simp
      have e2 : Int.natAbs ((((l + d : ℕ) + 1 : ℕ) : ℤ) - l) = d + 1 := by
        rw [show ((((l + d : ℕ) + 1 : ℕ) : ℤ) - l) = ((d + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
      rw [e1] at ih
      rw [e2]
      refine closed_ladUp_pos ?_ ih
      push_cast; ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hls
      have e1 : Int.natAbs ((s : ℤ) - ((s + d + 1 : ℕ) : ℤ)) = d + 1 := by
        rw [show ((s : ℤ) - ((s + d + 1 : ℕ) : ℤ)) = -((d + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      have e2 : Int.natAbs (((s + 1 : ℕ) : ℤ) - ((s + d + 1 : ℕ) : ℤ)) = d := by
        rw [show (((s + 1 : ℕ) : ℤ) - ((s + d + 1 : ℕ) : ℤ)) = -(d : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      rw [e1] at ih
      rw [e2]
      exact closed_ladUp_down _ _ ih

/-- The closed form of the same-sign chain `sameLow G k`: order `k + 1`. -/
lemma closed_sameLow {G : ℝ → ℂ} (h : IsGen G) (k : ℕ) : Closed (k + 1) (sameLow G k) := by
  induction k with
  | zero =>
    refine closed_ladUp_pos (p := 0) ?_ (closed_prof0 h)
    norm_num
  | succ k ih =>
    refine closed_ladUp_pos (p := k + 1) ?_ ih
    push_cast; ring

/-- **The closed form of every same-sign block**: order `j + k + 1`. -/
lemma closed_sameProf {G : ℝ → ℂ} (h : IsGen G) (j k : ℕ) : Closed (j + k + 1) (sameProf G j k) := by
  induction j with
  | zero => simpa [sameProf] using closed_sameLow h k
  | succ j ih =>
    have := closed_ladUp_pos (a := 1 / 2 + j) (r := 1 / 2 + k) (p := j + k + 1) (by push_cast; ring) ih
    simpa [sameProf, add_assoc, add_comm, add_left_comm] using this

end Lightlike.Lorentz.SL2ROddPlancherel
