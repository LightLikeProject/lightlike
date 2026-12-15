import Mathlib
import Lightlike.GR.KerrFirstLaw.KerrArea

/-!
# First law of Kerr black-hole mechanics (G1-066)

For a differentiable one-parameter family of Kerr black holes `t ↦ (M t, a t)` with `0 < M t`
and `(a t)² < (M t)²` (non-extremal), the horizon area `A = kerrArea` and the angular momentum
`J = kerrJ` are differentiable and
`dM = κ/(8π) dA + Ω_H dJ`   (`kerr_first_law`).
Source: carlip-2014 (Section 2).
-/

noncomputable section

namespace Lightlike.GR.KerrFirstLaw

open Lightlike Real

/-- **First law for Kerr** (curve form): along a differentiable family of non-extremal Kerr
black holes, `dM/dt = κ/(8π) · dA/dt + Ω_H · dJ/dt`, with `A = kerrArea`, `J = kerrJ`. -/
theorem kerr_first_law {M a : ℝ → ℝ} {M' a' : ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (ha : HasDerivAt a a' t)
    (hpos : 0 < M t) (hlt : a t ^ 2 < M t ^ 2) :
    ∃ A' J' : ℝ,
      HasDerivAt (fun u => kerrArea (M u) (a u)) A' t ∧
      HasDerivAt (fun u => kerrJ (M u) (a u)) J' t ∧
      M' = kerrKappa (M t) (a t) / (8 * π) * A' + kerrOmega (M t) (a t) * J' := by
  have hD : HasDerivAt (fun u => M u ^ 2 - a u ^ 2)
      (2 * M t * M' - 2 * a t * a') t := by
    have h1 := (hM.pow 2)
    have h2 := (ha.pow 2)
    convert h1.sub h2 using 1
    simp
  have hne : M t ^ 2 - a t ^ 2 ≠ 0 := by linarith
  have hS := hD.sqrt hne
  set s := √(M t ^ 2 - a t ^ 2) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs : s ^ 2 = M t ^ 2 - a t ^ 2 := Real.sq_sqrt (by linarith)
  set s' := (2 * M t * M' - 2 * a t * a') / (2 * s) with hs'def
  have hR : HasDerivAt (fun u => kerrRplus (M u) (a u)) (M' + s') t := hM.add hS
  have hA : HasDerivAt (fun u => kerrArea (M u) (a u))
      (4 * π * (2 * kerrRplus (M t) (a t) * (M' + s') + 2 * a t * a')) t := by
    have h := ((hR.mul hR).add (ha.mul ha)).const_mul (4 * π)
    have hf : (fun u => kerrArea (M u) (a u)) =
        fun u => 4 * π * (kerrRplus (M u) (a u) * kerrRplus (M u) (a u) + a u * a u) := by
      funext u
      unfold kerrArea
      ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hJ : HasDerivAt (fun u => kerrJ (M u) (a u)) (M' * a t + M t * a') t := by
    have h := hM.mul ha
    exact h
  refine ⟨_, _, hA, hJ, ?_⟩
  have hr : kerrRplus (M t) (a t) = M t + s := rfl
  rw [kerrKappa_eq _ _ hpos (by linarith), hr]
  unfold kerrOmega
  rw [hr, hs'def, ← hsdef]
  have hr0 : 0 < M t + s := by linarith
  field_simp
  linear_combination (-8 * M') * hs

/-! ### Kerr–Newman: `dM = κ/(8π) dA + Ω_H dJ + Φ_H dQ` (carlip-2014, (2.1)) -/

/-- **First law for Kerr–Newman** (curve form): along a differentiable family of non-extremal Kerr–Newman black holes,
`dM/dt = κ/(8π) · dA/dt + Ω_H · dJ/dt + Φ_H · dQ/dt`, with `A = knArea`, `J = kerrJ = M a`. -/
theorem kn_first_law {M a Q : ℝ → ℝ} {M' a' Q' : ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (ha : HasDerivAt a a' t) (hQ : HasDerivAt Q Q' t)
    (hpos : 0 < M t) (hlt : a t ^ 2 + Q t ^ 2 < M t ^ 2) :
    ∃ A' J' : ℝ,
      HasDerivAt (fun u => knArea (M u) (a u) (Q u)) A' t ∧
      HasDerivAt (fun u => kerrJ (M u) (a u)) J' t ∧
      M' = knKappa (M t) (a t) (Q t) / (8 * π) * A' + knOmega (M t) (a t) (Q t) * J' +
        knPhi (M t) (a t) (Q t) * Q' := by
  have hD : HasDerivAt (fun u => M u ^ 2 - a u ^ 2 - Q u ^ 2)
      (2 * M t * M' - 2 * a t * a' - 2 * Q t * Q') t := by
    have h := ((hM.mul hM).sub (ha.mul ha)).sub (hQ.mul hQ)
    have hf : (fun u => M u ^ 2 - a u ^ 2 - Q u ^ 2) = fun u => M u * M u - a u * a u - Q u * Q u := by
      funext u; ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hne : M t ^ 2 - a t ^ 2 - Q t ^ 2 ≠ 0 := by linarith
  have hS := hD.sqrt hne
  set s := √(M t ^ 2 - a t ^ 2 - Q t ^ 2) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set s' := (2 * M t * M' - 2 * a t * a' - 2 * Q t * Q') / (2 * s) with hs'def
  have hR : HasDerivAt (fun u => knRplus (M u) (a u) (Q u)) (M' + s') t := hM.add hS
  have hA : HasDerivAt (fun u => knArea (M u) (a u) (Q u))
      (4 * π * (2 * knRplus (M t) (a t) (Q t) * (M' + s') + 2 * a t * a')) t := by
    have h := ((hR.mul hR).add (ha.mul ha)).const_mul (4 * π)
    have hf : (fun u => knArea (M u) (a u) (Q u)) =
        fun u => 4 * π * (knRplus (M u) (a u) (Q u) * knRplus (M u) (a u) (Q u) + a u * a u) := by
      funext u
      unfold knArea
      ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hJ : HasDerivAt (fun u => kerrJ (M u) (a u)) (M' * a t + M t * a') t := hM.mul ha
  refine ⟨_, _, hA, hJ, ?_⟩
  have hr : knRplus (M t) (a t) (Q t) = M t + s := rfl
  have hs0 : s ≠ 0 := hspos.ne'
  have hss' : s * s' = M t * M' - a t * a' - Q t * Q' := by
    rw [hs'def]
    field_simp
  have hr0 : 0 < M t + s := by linarith
  have hDp : (M t + s) ^ 2 + a t ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg (a t))).ne'
  have key : s * ((M t + s) * (M' + s') + a t * a') + a t * (M' * a t + M t * a') + Q t * (M t + s) * Q' =
      M' * ((M t + s) ^ 2 + a t ^ 2) := by
    linear_combination (M t + s) * hss'
  unfold knKappa knOmega knPhi
  rw [hr]
  calc M' = M' * ((M t + s) ^ 2 + a t ^ 2) / ((M t + s) ^ 2 + a t ^ 2) := (mul_div_cancel_right₀ M' hDp).symm
    _ = (s * ((M t + s) * (M' + s') + a t * a') + a t * (M' * a t + M t * a') + Q t * (M t + s) * Q') /
          ((M t + s) ^ 2 + a t ^ 2) := by rw [key]
    _ = _ := by field_simp; ring

/-- **First law for Kerr–Newman, extremal families included**: along a differentiable family with `0 < M` and
`a² + Q² ≤ M²` near `t`, along which `√(M² − a² − Q²)` (hence `r₊`) is differentiable at `t`,
`dM/dt = κ/(8π) · dA/dt + Ω_H · dJ/dt + Φ_H · dQ/dt`. At an extremal point `κ = 0`. -/
theorem kn_first_law_of_le {M a Q : ℝ → ℝ} {M' a' Q' s' : ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (ha : HasDerivAt a a' t) (hQ : HasDerivAt Q Q' t)
    (hpos : 0 < M t) (hle : ∀ᶠ u in nhds t, a u ^ 2 + Q u ^ 2 ≤ M u ^ 2)
    (hS : HasDerivAt (fun u => √(M u ^ 2 - a u ^ 2 - Q u ^ 2)) s' t) :
    ∃ A' J' : ℝ,
      HasDerivAt (fun u => knArea (M u) (a u) (Q u)) A' t ∧
      HasDerivAt (fun u => kerrJ (M u) (a u)) J' t ∧
      M' = knKappa (M t) (a t) (Q t) / (8 * π) * A' + knOmega (M t) (a t) (Q t) * J' +
        knPhi (M t) (a t) (Q t) * Q' := by
  have hD : HasDerivAt (fun u => M u ^ 2 - a u ^ 2 - Q u ^ 2)
      (2 * M t * M' - 2 * a t * a' - 2 * Q t * Q') t := by
    have h := ((hM.mul hM).sub (ha.mul ha)).sub (hQ.mul hQ)
    have hf : (fun u => M u ^ 2 - a u ^ 2 - Q u ^ 2) = fun u => M u * M u - a u * a u - Q u * Q u := by
      funext u; ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hev : (fun u => M u ^ 2 - a u ^ 2 - Q u ^ 2) =ᶠ[nhds t]
      fun u => √(M u ^ 2 - a u ^ 2 - Q u ^ 2) * √(M u ^ 2 - a u ^ 2 - Q u ^ 2) :=
    hle.mono fun u hu => (Real.mul_self_sqrt (by linarith)).symm
  have hsq := (hS.mul hS).congr_of_eventuallyEq hev
  have huniq := hD.unique hsq
  set s := √(M t ^ 2 - a t ^ 2 - Q t ^ 2) with hsdef
  have hss' : s * s' = M t * M' - a t * a' - Q t * Q' := by linarith
  have hR : HasDerivAt (fun u => knRplus (M u) (a u) (Q u)) (M' + s') t := hM.add hS
  have hA : HasDerivAt (fun u => knArea (M u) (a u) (Q u))
      (4 * π * (2 * knRplus (M t) (a t) (Q t) * (M' + s') + 2 * a t * a')) t := by
    have h := ((hR.mul hR).add (ha.mul ha)).const_mul (4 * π)
    have hf : (fun u => knArea (M u) (a u) (Q u)) =
        fun u => 4 * π * (knRplus (M u) (a u) (Q u) * knRplus (M u) (a u) (Q u) + a u * a u) := by
      funext u
      unfold knArea
      ring
    rw [hf]
    exact h.congr_deriv (by ring)
  have hJ : HasDerivAt (fun u => kerrJ (M u) (a u)) (M' * a t + M t * a') t := hM.mul ha
  refine ⟨_, _, hA, hJ, ?_⟩
  have hr : knRplus (M t) (a t) (Q t) = M t + s := rfl
  have hr0 : 0 < M t + s := by have := Real.sqrt_nonneg (M t ^ 2 - a t ^ 2 - Q t ^ 2); linarith
  have hDp : (M t + s) ^ 2 + a t ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg (a t))).ne'
  have key : s * ((M t + s) * (M' + s') + a t * a') + a t * (M' * a t + M t * a') + Q t * (M t + s) * Q' =
      M' * ((M t + s) ^ 2 + a t ^ 2) := by
    linear_combination (M t + s) * hss'
  unfold knKappa knOmega knPhi
  rw [hr]
  calc M' = M' * ((M t + s) ^ 2 + a t ^ 2) / ((M t + s) ^ 2 + a t ^ 2) := (mul_div_cancel_right₀ M' hDp).symm
    _ = (s * ((M t + s) * (M' + s') + a t * a') + a t * (M' * a t + M t * a') + Q t * (M t + s) * Q') /
          ((M t + s) ^ 2 + a t ^ 2) := by rw [key]
    _ = _ := by field_simp; ring

end Lightlike.GR.KerrFirstLaw

/-! Deprecated names (kept for one release) -/

@[deprecated (since := "0.4.0")] alias _root_.Lightlike.Rows.G1_066.kerr_first_law := _root_.Lightlike.GR.KerrFirstLaw.kerr_first_law
