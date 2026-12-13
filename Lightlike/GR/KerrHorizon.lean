import Lightlike.GR.Kerr

/-!
# Kerr: the horizon, its angular velocity and surface gravity, and the sign of `a`

For `0 < M`, `|a| ≤ M`, the outer horizon is `r₊ = M + √(M² - a²)` (`kerrRplus`), a root of
`Δ = r² - 2Mr + a²` with `r₊² + a² = 2 M r₊` (`kerrΔ_rplus`, `rplus_sq_add`). With
`Ω_H = a/(2 M r₊)` (`kerrOmega`) the Killing field `χ = ∂_t + Ω_H ∂_φ` has vanishing norm on `r = r₊` for
every `θ` (`kerr_chi_null`), where the metric is read off from the Boyer–Lindquist form. The surface gravity,
as the standard value `κ = Δ'(r₊)/(2 (r₊² + a²))`, is `√(M² - a²)/(2 M r₊)` (`kerrKappa_eq`); for `a = 0` the
horizon is `r₊ = 2M`, `Ω_H = 0`, `κ = 1/(4M)` (`kerr_schwarzschild_limit`).

Reversing the sign of `g_{tφ}` alone is the substitution `a ↦ -a` (`kerrMetric_neg`): that metric is again Kerr.

Gap row GE6. Definition of `κ` through `Δ'(r₊)/(2(r₊²+a²))` is the standard closed form, not derived here from
`χ^μ ∇_μ χ^ν = κ χ^ν` (the Boyer–Lindquist chart is singular at the horizon). Compared with Visser, *The Kerr spacetime: A brief
introduction* (arXiv:0706.0622v3): `r₊`, `Ω_H = a/(2 m r₊)` (eq. 112) and the null generator `(1, 0, 0, Ω_H)` (eqs. 113-114, p. 26);
the surface gravity: E. Altas, arXiv:2208.12993 (EPJ C 83, 2023), section "Application to the Kerr black hole", eq. (29) `κ = (r_H² − a²)/(2 r_H (r_H² + a²))` with `ζ = ∂_t + Ω_H ∂_φ` (27), `Ω_H = a/(r_H² + a²)` (28): `kerrKappa_eq_altas`. Visser has no `κ`.
-/

open Matrix Real

noncomputable section

namespace Lightlike

variable (M a : ℝ)

/-- The outer horizon radius `r₊ = M + √(M² - a²)`. -/
def kerrRplus : ℝ := M + √(M ^ 2 - a ^ 2)

/-- The angular velocity of the horizon `Ω_H = a/(2 M r₊)`. -/
def kerrOmega : ℝ := a / (2 * M * kerrRplus M a)

/-- The surface gravity `κ = Δ'(r₊)/(2 (r₊² + a²))` with `Δ' = 2r - 2M`. -/
def kerrKappa : ℝ := (2 * kerrRplus M a - 2 * M) / (2 * (kerrRplus M a ^ 2 + a ^ 2))

lemma rplus_sq_add (h : a ^ 2 ≤ M ^ 2) : kerrRplus M a ^ 2 + a ^ 2 = 2 * M * kerrRplus M a := by
  have hs : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  unfold kerrRplus
  nlinarith [hs]

/-- `r₊` is a root of `Δ`. -/
lemma kerrΔ_rplus (h : a ^ 2 ≤ M ^ 2) : kerrRplus M a ^ 2 - 2 * M * kerrRplus M a + a ^ 2 = 0 := by
  have := rplus_sq_add M a h
  linarith

/-- **Surface gravity.** `κ = √(M² - a²)/(2 M r₊)`. -/
theorem kerrKappa_eq (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrKappa M a = √(M ^ 2 - a ^ 2) / (2 * M * kerrRplus M a) := by
  have h1 := rplus_sq_add M a h
  unfold kerrKappa
  rw [h1]
  have : 2 * kerrRplus M a - 2 * M = 2 * √(M ^ 2 - a ^ 2) := by unfold kerrRplus; ring
  rw [this]
  have hr : 0 < kerrRplus M a := by
    unfold kerrRplus; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  field_simp

/-- **Surface gravity in the form `(r₊² - a²)/(2 r₊ (r₊² + a²))`** (Altas, arXiv:2208.12993, eq. (29)). -/
theorem kerrKappa_eq_altas (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrKappa M a = (kerrRplus M a ^ 2 - a ^ 2) / (2 * kerrRplus M a * (kerrRplus M a ^ 2 + a ^ 2)) := by
  have h1 := rplus_sq_add M a h
  have hr : 0 < kerrRplus M a := by
    unfold kerrRplus; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  unfold kerrKappa
  rw [h1]
  field_simp
  nlinarith [h1]

/-- **The Killing field `χ = ∂_t + Ω_H ∂_φ` is null on the horizon**, for every `θ`:
`g_tt + 2 Ω_H g_{tφ} + Ω_H² g_{φφ} = 0` at `r = r₊`. -/
theorem kerr_chi_null (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) (t : ℝ) :
    let y : Fin 4 → ℝ := ![0, kerrRplus M a, t, 0]
    kerrMetric M a y 0 0 + 2 * kerrOmega M a * kerrMetric M a y 0 3 +
      kerrOmega M a ^ 2 * kerrMetric M a y 3 3 = 0 := by
  intro y
  have hr : 0 < kerrRplus M a := by
    unfold kerrRplus; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  have h1 := rplus_sq_add M a h
  have hS : 0 < kerrRplus M a ^ 2 + a ^ 2 * cos t ^ 2 := by positivity
  have hc := sin_sq_add_cos_sq t
  have hMr : 2 * M * kerrRplus M a ≠ 0 := by positivity
  simp only [kerrMetric, kerrS, kerrOmega, y]
  simp
  field_simp
  set r := kerrRplus M a
  have hc2 : cos t ^ 2 = 1 - sin t ^ 2 := by linarith
  rw [hc2]
  have hM2 : 2 * M * r = r ^ 2 + a ^ 2 := h1.symm
  rw [show (2 : ℝ) ^ 2 * M ^ 2 * r ^ 2 = (2 * M * r) ^ 2 by ring]
  rw [hM2]
  ring

/-- At any nonzero root `r` of `Δ = r² - 2Mr + a²`, the field `∂_t + (a/(2Mr)) ∂_φ` is null, for every `θ`. -/
theorem kerr_chi_null_of_root {r : ℝ} (hM : M ≠ 0) (hr : r ≠ 0) (hroot : r ^ 2 + a ^ 2 = 2 * M * r) (t : ℝ) :
    let y : Fin 4 → ℝ := ![0, r, t, 0]
    kerrMetric M a y 0 0 + 2 * (a / (2 * M * r)) * kerrMetric M a y 0 3 +
      (a / (2 * M * r)) ^ 2 * kerrMetric M a y 3 3 = 0 := by
  intro y
  have hS : r ^ 2 + a ^ 2 * cos t ^ 2 ≠ 0 := by positivity
  have hc := sin_sq_add_cos_sq t
  have hMr : 2 * M * r ≠ 0 := by positivity
  simp only [kerrMetric, kerrS, y]
  simp
  field_simp
  have hc2 : cos t ^ 2 = 1 - sin t ^ 2 := by linarith
  rw [hc2]
  rw [show (2 : ℝ) ^ 2 * M ^ 2 * r ^ 2 = (2 * M * r) ^ 2 by ring]
  rw [← hroot]
  ring

/-- The inner horizon radius `r₋ = M - √(M² - a²)`. -/
def kerrRminus : ℝ := M - √(M ^ 2 - a ^ 2)

lemma rminus_sq_add (h : a ^ 2 ≤ M ^ 2) : kerrRminus M a ^ 2 + a ^ 2 = 2 * M * kerrRminus M a := by
  have hs : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  unfold kerrRminus
  nlinarith [hs]

/-- **The field `χ₋ = ∂_t + Ω₋ ∂_φ`, `Ω₋ = a/(2 M r₋)`, is null on the inner horizon `r = r₋`**, for every `θ`, when
`0 < M`, `a² ≤ M²` and `a ≠ 0` (for `a = 0`, `r₋ = 0` is the Schwarzschild singularity). -/
theorem kerr_chi_null_inner (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) (ha : a ≠ 0) (t : ℝ) :
    let y : Fin 4 → ℝ := ![0, kerrRminus M a, t, 0]
    kerrMetric M a y 0 0 + 2 * (a / (2 * M * kerrRminus M a)) * kerrMetric M a y 0 3 +
      (a / (2 * M * kerrRminus M a)) ^ 2 * kerrMetric M a y 3 3 = 0 := by
  have hroot := rminus_sq_add M a h
  have hr : kerrRminus M a ≠ 0 := by
    intro h0
    rw [h0] at hroot
    exact ha (by nlinarith [sq_nonneg a])
  exact kerr_chi_null_of_root M a hM.ne' hr hroot t

/-- **`a = 0`.** The horizon is `r₊ = 2M`, `Ω_H = 0` and `κ = 1/(4M)`. -/
theorem kerr_schwarzschild_limit (hM : 0 < M) :
    kerrRplus M 0 = 2 * M ∧ kerrOmega M 0 = 0 ∧ kerrKappa M 0 = 1 / (4 * M) := by
  have hr : kerrRplus M 0 = 2 * M := by
    unfold kerrRplus
    rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]; ring
  refine ⟨hr, by simp [kerrOmega], ?_⟩
  unfold kerrKappa
  rw [hr]
  field_simp
  ring

/-- **Reversing the sign of `g_{tφ}` is `a ↦ -a`.** -/
theorem kerrMetric_neg (y : Fin 4 → ℝ) (i j : Fin 4) :
    kerrMetric M (-a) y i j =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -kerrMetric M a y i j else kerrMetric M a y i j := by
  fin_cases i <;> fin_cases j <;> simp [kerrMetric, kerrS, kerrD] <;> ring

end Lightlike

section

open Matrix

namespace Lightlike

/-- **The Kerr metric component `g_tt = -(Δ - a² sin²θ)/ρ²` (Carroll, eq. (7.125)).** -/
theorem kerrMetric_tt_eq_of_ne (M a : ℝ) {y : Fin 4 → ℝ} (hS : kerrS a y ≠ 0) :
    kerrMetric M a y 0 0 = -(kerrD M a y - a ^ 2 * Real.sin (y 2) ^ 2) / kerrS a y := by
  have hS2 : kerrS a y = y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2 := rfl
  have hD2 : kerrD M a y = y 1 ^ 2 - 2 * M * y 1 + a ^ 2 := rfl
  have hc := Real.sin_sq_add_cos_sq (y 2)
  simp [kerrMetric]
  field_simp
  rw [hS2, hD2, show Real.cos (y 2) ^ 2 = 1 - Real.sin (y 2) ^ 2 by linarith]
  ring

/-- `g_tt = -(Δ - a² sin²θ)/ρ²` for `r > 0`; the form off the ring singularity is `kerrMetric_tt_eq_of_ne`. -/
theorem kerrMetric_tt_eq (M a : ℝ) {y : Fin 4 → ℝ} (hr : 0 < y 1) :
    kerrMetric M a y 0 0 = -(kerrD M a y - a ^ 2 * Real.sin (y 2) ^ 2) / kerrS a y :=
  kerrMetric_tt_eq_of_ne M a (kerrS_pos a hr).ne'

end Lightlike

end

section

open Matrix

namespace Lightlike

/-- **On the outer-horizon radius condition `Δ = 0`, `g_tt = a² sin²θ/ρ² ≥ 0` (Carroll, eq. (7.126)).** -/
theorem kerrMetric_tt_of_kerrD_eq_zero (M a : ℝ) {y : Fin 4 → ℝ} (hr : 0 < y 1) (hD : kerrD M a y = 0) :
    kerrMetric M a y 0 0 = a ^ 2 * Real.sin (y 2) ^ 2 / kerrS a y ∧ 0 ≤ kerrMetric M a y 0 0 := by
  have hS : kerrS a y ≠ 0 := (kerrS_pos a hr).ne'
  have hS2 : kerrS a y = y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2 := rfl
  have hD2 : kerrD M a y = y 1 ^ 2 - 2 * M * y 1 + a ^ 2 := rfl
  have hc : Real.cos (y 2) ^ 2 = 1 - Real.sin (y 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (y 2); linarith
  have hD' : y 1 ^ 2 - 2 * M * y 1 + a ^ 2 = 0 := by rw [← hD2]; exact hD
  have hgtt : kerrMetric M a y 0 0 = a ^ 2 * Real.sin (y 2) ^ 2 / kerrS a y := by
    simp [kerrMetric]
    field_simp
    rw [hS2, hc]
    linarith [hD']
  exact ⟨hgtt, by
    rw [hgtt]
    exact div_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (Real.sin (y 2)))) (kerrS_pos a hr).le⟩

/-- **`g_tt = a² sin²θ/ρ² ≥ 0` at every zero of `Δ`** where the metric is defined (`ρ² ≠ 0`), `r` of any sign: the value of
(7.125)/(7.126) at `Δ = 0` (Carroll). -/
theorem kerrMetric_tt_of_kerrD_eq_zero_of_ne (M a : ℝ) {y : Fin 4 → ℝ} (hS : kerrS a y ≠ 0) (hD : kerrD M a y = 0) :
    kerrMetric M a y 0 0 = a ^ 2 * Real.sin (y 2) ^ 2 / kerrS a y ∧ 0 ≤ kerrMetric M a y 0 0 := by
  have hgtt : kerrMetric M a y 0 0 = a ^ 2 * Real.sin (y 2) ^ 2 / kerrS a y := by
    rw [kerrMetric_tt_eq_of_ne M a hS, hD, zero_sub, neg_neg]
  have hS0 : 0 ≤ kerrS a y := by
    show 0 ≤ y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2
    positivity
  exact ⟨hgtt, by rw [hgtt]; exact div_nonneg (by positivity) hS0⟩

end Lightlike

end

section

open Matrix

namespace Lightlike

/-- **For `M = 0` the Kerr metric is `-dt² + (ρ²/(r²+a²)) dr² + ρ² dθ² + (r²+a²) sin²θ dφ²` (Carroll, eq. (7.117)).** -/
theorem kerrMetric_zero_mass (a : ℝ) {y : Fin 4 → ℝ} (hr : 0 < y 1) :
    kerrMetric 0 a y = Matrix.diagonal ![-1, kerrS a y / (y 1 ^ 2 + a ^ 2), kerrS a y,
      (y 1 ^ 2 + a ^ 2) * Real.sin (y 2) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrMetric, kerrD, diagonal_apply] <;>
    try field_simp <;>
    try ring

end Lightlike

end

section

open Matrix

namespace Lightlike

/-- **The irreducible mass: `M_irr² = A/(16π) = (r₊² + a²)/4 = (M² + √(M⁴ - (Ma)²))/2` for `A = 4π(r₊² + a²)` (Carroll, eqs. (7.148), (7.149), `G = 1`).** -/
theorem kerr_irreducibleMass_sq_eq (M a : ℝ) (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    (4 * Real.pi * (kerrRplus M a ^ 2 + a ^ 2)) / (16 * Real.pi) =
        (M ^ 2 + Real.sqrt (M ^ 4 - (M * a) ^ 2)) / 2 := by
  have h1 := rplus_sq_add M a h
  have hMnn : (0:ℝ) ≤ M := hM.le
  have hmy : (0:ℝ) ≤ M ^ 2 - a ^ 2 := by linarith [h]
  have hs2 : (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hmy
  have hsM : Real.sqrt (M ^ 4 - (M * a) ^ 2) = M * Real.sqrt (M ^ 2 - a ^ 2) := by
    have hp : (0:ℝ) ≤ M * Real.sqrt (M ^ 2 - a ^ 2) :=
      mul_nonneg hMnn (Real.sqrt_nonneg (M ^ 2 - a ^ 2))
    have hE : M ^ 4 - (M * a) ^ 2 = (M * Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 := by
      rw [show (M * Real.sqrt (M ^ 2 - a ^ 2)) ^ 2
          = M ^ 2 * (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 by ring, hs2]
      ring
    rw [hE, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
  have h16pi : (16:ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  rw [hsM, h1]
  unfold kerrRplus
  field_simp
  ring

end Lightlike

end

section

open Matrix

namespace Lightlike

/-- **Extreme Kerr: the energy extractable by the Penrose process is `M - M_irr = (1 - 1/√2) M`, about 29 % of `M` (Carroll, eqs. (7.149), (7.152) and the sentence after it, `G = 1`).** -/
theorem kerr_extremal_extractable_energy (M : ℝ) (hM : 0 < M) :
    M - Real.sqrt ((kerrRplus M M ^ 2 + M ^ 2) / 4) = (1 - Real.sqrt 2 / 2) * M ∧
      0.29 < 1 - Real.sqrt 2 / 2 ∧ 1 - Real.sqrt 2 / 2 < 0.30 := by
  have hs2' : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : kerrRplus M M = M := by
    unfold kerrRplus
    rw [sub_self, Real.sqrt_zero, add_zero]
  have hkey : kerrRplus M M ^ 2 + M ^ 2 = 2 * M ^ 2 := by rw [hr]; ring
  have hp : (0:ℝ) ≤ M * Real.sqrt 2 / 2 :=
    div_nonneg (mul_nonneg hM.le (Real.sqrt_nonneg 2)) (by norm_num)
  have hE : M ^ 2 / 2 = (M * Real.sqrt 2 / 2) ^ 2 := by
    rw [show (M * Real.sqrt 2 / 2) ^ 2 = M ^ 2 * Real.sqrt 2 ^ 2 / 4 by ring, hs2']
    ring
  have h2 : Real.sqrt ((kerrRplus M M ^ 2 + M ^ 2) / 4) = M * Real.sqrt 2 / 2 := by
    rw [hkey, show 2 * M ^ 2 / 4 = M ^ 2 / 2 by ring, hE, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    ring
  · have hhigh : Real.sqrt 2 < (142:ℝ)/100 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hprod : (0:ℝ) ≤ (Real.sqrt 2 - (142:ℝ)/100) * (Real.sqrt 2 + (142:ℝ)/100) :=
        mul_nonneg (sub_nonneg.mpr hcon)
          (add_nonneg (Real.sqrt_nonneg 2) (by norm_num : (0:ℝ) ≤ (142:ℝ)/100))
      have hexp : (Real.sqrt 2 - (142:ℝ)/100) * (Real.sqrt 2 + (142:ℝ)/100)
          = Real.sqrt 2 ^ 2 - ((142:ℝ)/100) ^ 2 := by ring
      rw [hexp] at hprod
      have h142 : 2 < ((142:ℝ)/100) ^ 2 := by norm_num
      linarith [hs2', hprod, h142]
    linarith [hhigh]
  · have hlow : (14:ℝ)/10 < Real.sqrt 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hprod : (0:ℝ) ≤ ((14:ℝ)/10 - Real.sqrt 2) * ((14:ℝ)/10 + Real.sqrt 2) :=
        mul_nonneg (sub_nonneg.mpr hcon)
          (add_nonneg (by norm_num : (0:ℝ) ≤ (14:ℝ)/10) (Real.sqrt_nonneg 2))
      have hexp : ((14:ℝ)/10 - Real.sqrt 2) * ((14:ℝ)/10 + Real.sqrt 2)
          = ((14:ℝ)/10) ^ 2 - Real.sqrt 2 ^ 2 := by ring
      rw [hexp] at hprod
      have h14 : ((14:ℝ)/10) ^ 2 < 2 := by norm_num
      linarith [hs2', hprod, h14]
    linarith [hlow]

end Lightlike

end
