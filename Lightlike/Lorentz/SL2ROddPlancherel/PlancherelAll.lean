import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddInt
import Lightlike.Lorentz.SL2RPlancherel.PlancherelEvenInt

/-!
# The Plancherel formula for `L²(SL(2,ℝ))`

For a smooth compactly supported `f` on `SL(2,ℝ)` (`f = F ∘ entries` with `F` smooth), Parseval for the `K × K` decomposition
(`norm_sq_eq_tsum_kkL2`) together with the vanishing of the components of mixed parity (`kkL2_eq_zero_of_odd`) splits the norm
into the even and the odd `K`-types, and the Plancherel identities of the even (`tsum_norm_sq_kkL2_even`) and the odd
(`tsum_norm_sq_kkL2_odd`) `K`-types give (`plancherel_sl2r`)
`‖f‖² = (2π)² ∫ ρ tanh(πρ) / (π² (2π)⁴) ‖π^{even}_{2ρ}(f)‖²_HS dρ + (2π)² ∫ ρ coth(πρ) / (π² (2π)⁴) ‖π^{odd}_{2ρ}(f)‖²_HS dρ`
`  + ∑_ν (‖P_{D̄_{2ν+2}} f‖² + ‖P_{D_{2ν+2}} f‖²) + ∑_ν (‖P_{D̄_{2ν+3}} f‖² + ‖P_{D_{2ν+3}} f‖²)`.
The discrete terms are the squared norms of the projections onto the isotypic subspaces of the holomorphic and antiholomorphic
discrete series, each `(n-1)/(8π²)` times the Hilbert–Schmidt norm of the operator (`norm_sq_starProjection_discrete_eq`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **Parity splitting of the sum over the `K × K` components.** -/
theorem tsum_kkL2_parity (F : Lp ℂ 2 haarR) :
    ∑' m : Fin 2 → ℤ, ‖kkL2 F m‖ ^ 2 =
      ∑' p : ℤ × ℤ, ‖kkL2 F (evenIdx p)‖ ^ 2 + ∑' p : ℤ × ℤ, ‖kkL2 F (oddIdx p)‖ ^ 2 := by
  classical
  have hS := summable_norm_sq_kkL2 F
  set g : (Fin 2 → ℤ) → ℝ := fun m => ‖kkL2 F m‖ ^ 2 with hg
  set gE : (Fin 2 → ℤ) → ℝ := fun m => if Even (m 0) ∧ Even (m 1) then g m else 0 with hgE
  set gO : (Fin 2 → ℤ) → ℝ := fun m => if Odd (m 0) ∧ Odd (m 1) then g m else 0 with hgO
  have hzero : ∀ m : Fin 2 → ℤ, Odd (m 0 - m 1) → g m = 0 := by
    intro m h
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> simp
    simp only [hg]
    rw [hm, kkL2_eq_zero_of_odd h F]
    simp
  have hsplit : ∀ m, g m = gE m + gO m := by
    intro m
    by_cases hE : Even (m 0) ∧ Even (m 1)
    · have hO : ¬ (Odd (m 0) ∧ Odd (m 1)) := fun h => (Int.not_even_iff_odd.2 h.1) hE.1
      simp only [hgE, hgO, hE, hO, and_self, ↓reduceIte, add_zero]
    · by_cases hO : Odd (m 0) ∧ Odd (m 1)
      · simp only [hgE, hgO, hE, hO, and_self, ↓reduceIte, zero_add]
      · have hodd : Odd (m 0 - m 1) := by
          rcases Int.even_or_odd (m 0) with h0 | h0 <;> rcases Int.even_or_odd (m 1) with h1 | h1
          · exact absurd ⟨h0, h1⟩ hE
          · exact Even.sub_odd h0 h1
          · exact Odd.sub_even h0 h1
          · exact absurd ⟨h0, h1⟩ hO
        simp only [hgE, hgO, hE, hO, ↓reduceIte, add_zero]
        exact hzero m hodd
  have hSE : Summable gE := hS.of_nonneg_of_le (fun m => by simp only [hgE]; split_ifs <;> positivity)
    (fun m => by rw [hsplit m]; have : 0 ≤ gO m := by simp only [hgO]; split_ifs <;> positivity
                 linarith)
  have hSO : Summable gO := hS.of_nonneg_of_le (fun m => by simp only [hgO]; split_ifs <;> positivity)
    (fun m => by rw [hsplit m]; have : 0 ≤ gE m := by simp only [hgE]; split_ifs <;> positivity
                 linarith)
  have hsuppE : Function.support gE ⊆ Set.range evenIdx := fun m hm => by
    simp only [Function.mem_support, hgE] at hm
    split_ifs at hm with h
    · obtain ⟨a, ha⟩ := h.1
      obtain ⟨b, hb⟩ := h.2
      exact ⟨(a, b), by ext i; fin_cases i <;> simp [evenIdx] <;> omega⟩
    · exact absurd rfl hm
  have hsuppO : Function.support gO ⊆ Set.range oddIdx := fun m hm => by
    simp only [Function.mem_support, hgO] at hm
    split_ifs at hm with h
    · obtain ⟨a, ha⟩ := h.1
      obtain ⟨b, hb⟩ := h.2
      exact ⟨(a, b), by ext i; fin_cases i <;> simp [oddIdx] <;> omega⟩
    · exact absurd rfl hm
  have hE : ∑' m, gE m = ∑' p : ℤ × ℤ, ‖kkL2 F (evenIdx p)‖ ^ 2 := by
    rw [← evenIdx_injective.tsum_eq hsuppE]
    refine tsum_congr fun p => ?_
    simp only [hgE, hg]
    have : Even (evenIdx p 0) ∧ Even (evenIdx p 1) :=
      ⟨⟨p.1, by simp [evenIdx]; ring⟩, ⟨p.2, by simp [evenIdx]; ring⟩⟩
    rw [if_pos this]
  have hO : ∑' m, gO m = ∑' p : ℤ × ℤ, ‖kkL2 F (oddIdx p)‖ ^ 2 := by
    rw [← oddIdx_injective.tsum_eq hsuppO]
    refine tsum_congr fun p => ?_
    simp only [hgO, hg]
    have : Odd (oddIdx p 0) ∧ Odd (oddIdx p 1) :=
      ⟨⟨p.1, by simp [oddIdx]⟩, ⟨p.2, by simp [oddIdx]⟩⟩
    rw [if_pos this]
  rw [← hE, ← hO, ← hSE.tsum_add hSO]
  exact tsum_congr hsplit

/-- **The Plancherel formula for `L²(SL(2,ℝ))`** for a smooth compactly supported `f`: the principal series with density
`ρ tanh(πρ)` (even) and `ρ coth(πρ)` (odd), over all `K`-types, plus the holomorphic and antiholomorphic discrete series. -/
theorem plancherel_sl2r {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    ‖hf.toLp f‖ ^ 2 =
      (2 * π) ^ 2 * (∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (π * ρ) / (π ^ 2 * (2 * π) ^ 4) *
          ∑' p : ℤ × ℤ, ‖piCoeff (2 * ρ) f p.1 p.2‖ ^ 2) +
      (2 * π) ^ 2 * (∫ ρ in Ioi (0 : ℝ), rhoCothR ρ / (π ^ 2 * (2 * π) ^ 4) *
          ∑' p : ℤ × ℤ, ‖piCoeffO (2 * ρ) f p.1 p.2‖ ^ 2) +
      ((∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) by omega)).starProjection (hf.toLp f)‖ ^ 2 +
          ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) by omega)).starProjection (hf.toLp f)‖ ^ 2) +
        (∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection (hf.toLp f)‖ ^ 2 +
          ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection (hf.toLp f)‖ ^ 2)) := by
  have e1 := tsum_norm_sq_kkL2_even hF hfF hc hf
  have e2 := tsum_norm_sq_kkL2_odd hF hfF hc hf
  have c1 := tsum_contEven_eq_integral hF hfF hc hf
  have c2 := tsum_contOdd_eq_integral hF hfF hc hf
  rw [c1] at e1
  rw [c2] at e2
  rw [norm_sq_eq_tsum_kkL2 (hf.toLp f), tsum_kkL2_parity, mul_add]
  linarith [e1, e2]

end Lightlike.Lorentz.SL2ROddPlancherel
