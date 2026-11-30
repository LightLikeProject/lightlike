import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.Ladder
import Lightlike.Lorentz.SL2ROddPlancherel.OddAssembly

/-!
# The odd `K`-type blocks: profiles and claims

For `G` smooth with compact support (a *generator*), the odd base block has the radial profile
`prof0 G ξ = 2 cosh(ξ/2) G(cosh ξ)` of ladder type `(1/2, -1/2)` (the radial coefficient of the `K`-type `(1, 1)`);
`odd_plancherel_G` is its Plancherel identity.  All other odd blocks are obtained by ladder steps, the second index
moving with swapped arguments (`radialCasimir` is symmetric in `l, r`):

* opposite-sign block `(1/2 + s, -(1/2 + l))`: `oppProf G s l` (`l` lowering steps of the second index, then `s` raising
  steps of the first); its Plancherel weight is `Wn s ρ * Wn l ρ`;
* same-sign block `(1/2 + j, 1/2 + k)`: `sameProf G j k` (one crossing step `r : -1/2 → 1/2`, then raising steps);
  its Plancherel weight is `ρ² * Wn j ρ * Wn k ρ`,

with `Wn n ρ = ∏_{i<n} ((i+1)² + ρ²)`: a raising step at index `λ` multiplies the weight by `(λ + 1/2)² + ρ²`, a lowering
step by `(λ - 1/2)² + ρ²` (`ladDown_ladUp`, `ladUp_ladDown`).
`OppClaim s l` and `SameClaim j k` are the norm identities of the blocks on generators.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- A generator: smooth with compact support. -/
def IsGen (G : ℝ → ℂ) : Prop := ContDiff ℝ ∞ G ∧ HasCompactSupport G

/-- The base profile (ladder type `(1/2, -1/2)`). -/
def prof0 (G : ℝ → ℂ) (ξ : ℝ) : ℂ := ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * G (Real.cosh ξ)

/-- The Plancherel weight of `n` ladder steps of the odd series: `∏_{i<n} ((i + 1)² + ρ²)`. -/
def Wn (n : ℕ) (ρ : ℝ) : ℝ := ∏ i ∈ Finset.range n, (((i : ℝ) + 1) ^ 2 + ρ ^ 2)

lemma Wn_zero (ρ : ℝ) : Wn 0 ρ = 1 := by simp [Wn]

lemma Wn_succ (n : ℕ) (ρ : ℝ) : Wn (n + 1) ρ = Wn n ρ * (((n : ℝ) + 1) ^ 2 + ρ ^ 2) := by
  simp [Wn, Finset.prod_range_succ]

lemma Wn_pos (n : ℕ) (ρ : ℝ) : 0 < Wn n ρ := Finset.prod_pos fun i _ => by positivity

/-- The profile of the opposite-sign block `(1/2, -(1/2 + l))`: `l` lowering steps of the second index. -/
def oppLow (G : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => prof0 G
  | l + 1 => ladDown (-(1 / 2 : ℝ) - l) (1 / 2) (oppLow G l)

/-- The profile of the opposite-sign block `(1/2 + s, -(1/2 + l))`. -/
def oppProf (G : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, l => oppLow G l
  | s + 1, l => ladUp (1 / 2 + s) (-(1 / 2 : ℝ) - l) (oppProf G s l)

/-- The profile of the same-sign block `(1/2, 1/2 + k)`: the crossing step, then raising steps of the second index. -/
def sameLow (G : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => ladUp (-(1 / 2 : ℝ)) (1 / 2) (prof0 G)
  | k + 1 => ladUp (1 / 2 + k) (1 / 2) (sameLow G k)

/-- The profile of the same-sign block `(1/2 + j, 1/2 + k)`. -/
def sameProf (G : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, k => sameLow G k
  | j + 1, k => ladUp (1 / 2 + j) (1 / 2 + k) (sameProf G j k)

/-- The odd spectral density `ρ coth(πρ)`, as a real function. -/
def rhoCothR (ρ : ℝ) : ℝ := ρ * (Real.cosh (Real.pi * ρ) / Real.sinh (Real.pi * ρ))

/-- **The norm identity of the opposite-sign block `(1/2 + s, -(1/2 + l))` on generators.** -/
def OppClaim (s l : ℕ) : Prop := ∀ G : ℝ → ℂ, IsGen G →
  IntegrableOn (fun ρ : ℝ => rhoCothR ρ * (Wn s ρ * Wn l ρ) * ‖oddHat (abelTransform G) ρ‖ ^ 2) (Ioi 0) ∧
    Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), ‖oppProf G s l ξ‖ ^ 2 * Real.sinh ξ =
      (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * (Wn s ρ * Wn l ρ) * ‖oddHat (abelTransform G) ρ‖ ^ 2

/-- **The norm identity of the same-sign block `(1/2 + j, 1/2 + k)` on generators.** -/
def SameClaim (j k : ℕ) : Prop := ∀ G : ℝ → ℂ, IsGen G →
  IntegrableOn (fun ρ : ℝ => rhoCothR ρ * (ρ ^ 2 * Wn j ρ * Wn k ρ) * ‖oddHat (abelTransform G) ρ‖ ^ 2) (Ioi 0) ∧
    Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), ‖sameProf G j k ξ‖ ^ 2 * Real.sinh ξ =
      (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * (ρ ^ 2 * Wn j ρ * Wn k ρ) * ‖oddHat (abelTransform G) ρ‖ ^ 2

/-- The regularity class of a profile of type `(l, r)`, `l + r = ±p`: `sinh^p ξ · u(cosh ξ)` with `u` smooth on
`(-1, ∞)` and vanishing for large arguments. -/
def Closed (p : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ u : ℝ → ℂ, ContDiffOn ℝ ∞ u (Ioi (-1)) ∧ (∃ R : ℝ, ∀ v, R < v → u v = 0) ∧
    ∀ ξ : ℝ, 0 < ξ → f ξ = ((Real.sinh ξ ^ p : ℝ) : ℂ) * u (Real.cosh ξ)

end Lightlike.Lorentz.SL2ROddPlancherel
