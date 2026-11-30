import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.KTypeLR
import Lightlike.Lorentz.SL2RPlancherel.LadderLocal
import Lightlike.Lorentz.SL2RPlancherel.LadderRecursion

/-!
# The integral identity of a raising step, for profiles with continuous extension

For continuous `H₀, H₁, K₀ : ℝ → ℂ` with `H₀` of class `C²` on `(0, ∞)`, `H₁ = ladUp a r H₀` and
`K₀ = radialCasimir a r H₀` on `(0, ∞)`, and `H₀ = 0` beyond `B`,
`∫_0^B |H₁|² sinh = ∫_0^B H₀ conj(K₀ + a (a + 1) H₀) sinh` (`step_interval_identity`): the adjointness of the ladders
(`ladder_adjoint_boundary`) on `[ε, B]`, the Casimir factorisation `ladDown_ladUp_local`, and the limit `ε → 0`
(the boundary term carries the factor `sinh ε`).  This is the identity behind the Plancherel weights
`(a + 1/2)² + ρ²` of the raising steps of every block.
-/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The integral identity of a raising step on `[0, B]`**. -/
theorem step_interval_identity (a r : ℝ) {B : ℝ} (hB : 0 < B) {H0 H1 K0 : ℝ → ℂ}
    (c0 : Continuous H0) (c1 : Continuous H1) (cK : Continuous K0)
    (s0 : ContDiffOn ℝ 2 H0 (Ioi 0)) (s1 : ContDiffOn ℝ 1 H1 (Ioi 0))
    (hH1 : ∀ ξ : ℝ, 0 < ξ → ladUp a r H0 ξ = H1 ξ)
    (hK : ∀ ξ : ℝ, 0 < ξ → radialCasimir a r H0 ξ = K0 ξ)
    (hBl : ∀ ξ : ℝ, B ≤ ξ → H0 ξ = 0) :
    ∫ ξ in (0 : ℝ)..B, H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in (0 : ℝ)..B, H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
        (Real.sinh ξ : ℂ) := by
  have cs : Continuous (fun ξ : ℝ => (Real.sinh ξ : ℂ)) := Complex.continuous_ofReal.comp Real.continuous_sinh
  have cc : ∀ g : ℝ → ℂ, Continuous g → Continuous (fun ξ => (starRingEnd ℂ) (g ξ)) :=
    fun g hg => Complex.continuous_conj.comp hg
  have f1c : Continuous (fun ξ : ℝ => H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ)) :=
    (c1.mul (cc _ c1)).mul cs
  have f2c : Continuous (fun ξ : ℝ => H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
      (Real.sinh ξ : ℂ)) :=
    (c0.mul (cc _ (cK.add (continuous_const.mul c0)))).mul cs
  have bdc : Continuous (fun x : ℝ => H0 x * (starRingEnd ℂ) (H1 x) * (Real.sinh x : ℂ)) :=
    (c0.mul (cc _ c1)).mul cs
  have key : ∀ x ∈ Ioc (0 : ℝ) B,
      (∫ ξ in x..B, H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ)) +
        H0 x * (starRingEnd ℂ) (H1 x) * (Real.sinh x : ℂ) =
      ∫ ξ in x..B, H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
        (Real.sinh ξ : ℂ) := by
    intro x hx
    have h0a := hx.1
    have haB := hx.2
    have hpos : ∀ y ∈ uIcc x B, 0 < y := fun y hy => by
      rw [uIcc_of_le haB] at hy; exact lt_of_lt_of_le h0a hy.1
    have hadj := ladder_adjoint_boundary a r h0a haB (F := H0) (G := H1) (s0.of_le (by simp)) s1
    have hL : (∫ ξ in x..B, ladUp a r H0 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ)) =
        ∫ ξ in x..B, H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ) :=
      intervalIntegral.integral_congr (fun y hy => by
        show ladUp a r H0 y * (starRingEnd ℂ) (H1 y) * (Real.sinh y : ℂ) =
          H1 y * (starRingEnd ℂ) (H1 y) * (Real.sinh y : ℂ)
        rw [hH1 y (hpos y hy)])
    have hR : (∫ ξ in x..B, H0 ξ * (starRingEnd ℂ) (ladDown (a + 1) r H1 ξ) * (Real.sinh ξ : ℂ)) =
        ∫ ξ in x..B, H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
          (Real.sinh ξ : ℂ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      have hy0 := hpos y hy
      have hev : H1 =ᶠ[nhds y] ladUp a r H0 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy0) (fun z hz => (hH1 z hz).symm)
      have hld : ladDown (a + 1) r H1 y = ladDown (a + 1) r (ladUp a r H0) y := by
        unfold ladDown
        rw [hev.deriv_eq, hev.self_of_nhds]
      show H0 y * (starRingEnd ℂ) (ladDown (a + 1) r H1 y) * (Real.sinh y : ℂ) = _
      rw [hld, ladDown_ladUp_local a r s0 hy0, hK y hy0]
    rw [hL, hR] at hadj
    have hBz : H0 B = 0 := hBl B le_rfl
    rw [hBz] at hadj
    simp only [zero_mul] at hadj
    linear_combination hadj
  have hlim : (∫ ξ in (0 : ℝ)..B, H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ)) +
        H0 0 * (starRingEnd ℂ) (H1 0) * (Real.sinh 0 : ℂ) =
      ∫ ξ in (0 : ℝ)..B, H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
        (Real.sinh ξ : ℂ) := by
    have e := Set.EqOn.closure (s := Ioc (0 : ℝ) B)
      (f := fun x => (∫ ξ in x..B, H1 ξ * (starRingEnd ℂ) (H1 ξ) * (Real.sinh ξ : ℂ)) +
        H0 x * (starRingEnd ℂ) (H1 x) * (Real.sinh x : ℂ))
      (g := fun x => ∫ ξ in x..B, H0 ξ * (starRingEnd ℂ) (K0 ξ + ((a * (a + 1) : ℝ) : ℂ) * H0 ξ) *
        (Real.sinh ξ : ℂ))
      key ((continuous_integral_lower f1c B).add bdc) (continuous_integral_lower f2c B)
    have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) B) := by
      rw [closure_Ioc hB.ne]; exact ⟨le_rfl, hB.le⟩
    exact e h0
  simpa using hlim

end Lightlike.Lorentz.SL2ROddPlancherel
