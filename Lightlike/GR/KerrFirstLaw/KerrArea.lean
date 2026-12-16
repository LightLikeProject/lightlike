import Mathlib
import Lightlike.GR.KerrHorizon

/-!
# Kerr horizon area, angular momentum and the Smarr formula (G1-066)

For `0 < M`, `a² ≤ M²` (geometric units `G = c = 1`) the event horizon of Kerr sits at `r = r₊`
(`kerrRplus`); its area is `A = 4π (r₊² + a²)` (`kerrArea`), the angular momentum is `J = M a`
(`kerrJ`).  With `Ω_H = a/(2 M r₊)` (`kerrOmega`) and `κ` (`kerrKappa`) of `Lightlike/GR/KerrHorizon.lean` we prove
the **Smarr formula** `M = 2 Ω_H J + κ A / (4π)` (`kerr_smarr`).  Source: carlip-2014 (Section 2).

Trust controls: with the wrong area `4π r₊²` the formula fails for `a ≠ 0` (`kerr_smarr_wrongArea_fails`
in `Lightlike/GR/KerrControl.lean`).
-/

noncomputable section

namespace Lightlike.GR.KerrFirstLaw

open Lightlike Real

/-- Area of the Kerr event horizon, `A = 4π (r₊² + a²)`. -/
def kerrArea (M a : ℝ) : ℝ := 4 * π * (kerrRplus M a ^ 2 + a ^ 2)

/-- Angular momentum of Kerr, `J = M a`. -/
def kerrJ (M a : ℝ) : ℝ := M * a

lemma kerrRplus_pos {M a : ℝ} (hM : 0 < M) : 0 < kerrRplus M a := by
  unfold kerrRplus
  have := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  linarith

/-- The area in terms of `r₊`: `A = 8π M r₊`. -/
lemma kerrArea_eq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) : kerrArea M a = 8 * π * M * kerrRplus M a := by
  unfold kerrArea
  rw [rplus_sq_add M a h]
  ring

/-- `κ A / (4π) = √(M² - a²)`. -/
lemma kerr_kappa_area {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrKappa M a * kerrArea M a / (4 * π) = √(M ^ 2 - a ^ 2) := by
  have hr := kerrRplus_pos (a := a) hM
  rw [kerrKappa_eq M a hM h, kerrArea_eq h]
  field_simp
  ring

/-- `2 Ω_H J = M - √(M² - a²)`. -/
lemma kerr_rotation_term {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    2 * kerrOmega M a * kerrJ M a = M - √(M ^ 2 - a ^ 2) := by
  have hr := kerrRplus_pos (a := a) hM
  have hs : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hrr : kerrRplus M a = M + √(M ^ 2 - a ^ 2) := rfl
  unfold kerrOmega kerrJ
  field_simp
  rw [hrr]
  nlinarith [hs]

/-- **Smarr formula for Kerr**: `M = 2 Ω_H J + κ A / (4π)`. -/
theorem kerr_smarr {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    M = 2 * kerrOmega M a * kerrJ M a + kerrKappa M a * kerrArea M a / (4 * π) := by
  rw [kerr_rotation_term hM h, kerr_kappa_area hM h]
  ring

/-! ### Kerr–Newman

For charge `Q` with `0 < M` and `a² + Q² ≤ M²`: `r₊ = M + √(M² − a² − Q²)` (`knRplus`), `A = 4π (r₊² + a²)`, `Ω_H = a/(r₊² + a²)`,
`κ = (r₊ − M)/(r₊² + a²)`, `Φ_H = Q r₊/(r₊² + a²)`, and the **Smarr formula** `M = 2 Ω_H J + κ A/(4π) + Φ_H Q` (`kn_smarr`)
(carlip-2014, Section 2). At `Q = 0` these are the Kerr closed forms (`knRplus_zero`, `knKappa_zero`, `knOmega_zero`). -/

/-- The outer horizon radius of Kerr–Newman, `r₊ = M + √(M² − a² − Q²)`. -/
def knRplus (M a Q : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 - Q ^ 2)

/-- The horizon area of Kerr–Newman, `A = 4π (r₊² + a²)`. -/
def knArea (M a Q : ℝ) : ℝ := 4 * π * (knRplus M a Q ^ 2 + a ^ 2)

/-- The angular velocity of the horizon, `Ω_H = a/(r₊² + a²)`. -/
def knOmega (M a Q : ℝ) : ℝ := a / (knRplus M a Q ^ 2 + a ^ 2)

/-- The surface gravity, `κ = (r₊ − M)/(r₊² + a²)`. -/
def knKappa (M a Q : ℝ) : ℝ := (knRplus M a Q - M) / (knRplus M a Q ^ 2 + a ^ 2)

/-- The electric potential of the horizon, `Φ_H = Q r₊/(r₊² + a²)`. -/
def knPhi (M a Q : ℝ) : ℝ := Q * knRplus M a Q / (knRplus M a Q ^ 2 + a ^ 2)

/-- At `Q = 0`, `r₊` is the Kerr outer horizon. -/
lemma knRplus_zero (M a : ℝ) : knRplus M a 0 = kerrRplus M a := by
  simp [knRplus, kerrRplus]

/-- At `Q = 0`, `κ` is the Kerr surface gravity. -/
lemma knKappa_zero (M a : ℝ) : knKappa M a 0 = kerrKappa M a := by
  rw [knKappa, knRplus_zero, kerrKappa]
  by_cases h : kerrRplus M a ^ 2 + a ^ 2 = 0
  · simp [h]
  · field_simp

/-- At `Q = 0`, `Ω_H` is the Kerr angular velocity `a/(2 M r₊)`. -/
lemma knOmega_zero {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) : knOmega M a 0 = kerrOmega M a := by
  rw [knOmega, knRplus_zero, rplus_sq_add M a h, kerrOmega]

/-- `r₊ > 0` for `M > 0`. -/
lemma knRplus_pos {M a Q : ℝ} (hM : 0 < M) : 0 < knRplus M a Q := by
  unfold knRplus
  have := Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)
  linarith

/-- **Smarr formula for Kerr–Newman**: `M = 2 Ω_H J + κ A/(4π) + Φ_H Q`. -/
theorem kn_smarr {M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M = 2 * knOmega M a Q * kerrJ M a + knKappa M a Q * knArea M a Q / (4 * π) + knPhi M a Q * Q := by
  have hr := knRplus_pos (a := a) (Q := Q) hM
  unfold knOmega knKappa knArea knPhi kerrJ
  unfold knRplus at hr ⊢
  set s := √(M ^ 2 - a ^ 2 - Q ^ 2) with hsdef
  have hs : s ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt (by linarith)
  have hD : (M + s) ^ 2 + a ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg a)).ne'
  have key : 2 * M * a ^ 2 + s * ((M + s) ^ 2 + a ^ 2) + Q ^ 2 * (M + s) = M * ((M + s) ^ 2 + a ^ 2) := by
    linear_combination (M + s) * hs
  calc M = M * ((M + s) ^ 2 + a ^ 2) / ((M + s) ^ 2 + a ^ 2) := (mul_div_cancel_right₀ M hD).symm
    _ = (2 * M * a ^ 2 + s * ((M + s) ^ 2 + a ^ 2) + Q ^ 2 * (M + s)) / ((M + s) ^ 2 + a ^ 2) := by rw [key]
    _ = _ := by field_simp; ring

end Lightlike.GR.KerrFirstLaw

/-! Deprecated names (kept for one release) -/

@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerrArea := _root_.Lightlike.GR.KerrFirstLaw.kerrArea
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerrArea_eq := _root_.Lightlike.GR.KerrFirstLaw.kerrArea_eq
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerrJ := _root_.Lightlike.GR.KerrFirstLaw.kerrJ
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerrRplus_pos := _root_.Lightlike.GR.KerrFirstLaw.kerrRplus_pos
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerr_kappa_area := _root_.Lightlike.GR.KerrFirstLaw.kerr_kappa_area
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerr_rotation_term := _root_.Lightlike.GR.KerrFirstLaw.kerr_rotation_term
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerr_smarr := _root_.Lightlike.GR.KerrFirstLaw.kerr_smarr
