import Mathlib

/-!
# The Koszul resolution of the smooth functions on a regular level set

Let `Φ = (Φ₁, …, Φ_k) : E → ℝᵏ` be smooth on a finite-dimensional real vector space `E`, with `0` a regular value
(the derivative of `Φ` is onto at every zero). For a Hamiltonian action with moment map `μ`, `Φ` is the list of
components of `μ` in a basis of the dual of the Lie algebra; the group plays no role in this statement.

The Koszul complex of `Φ` over `C^∞(E)` has the chains `ω = Σ_S ω_S e_S`, one smooth coefficient for each subset
`S ⊆ {1, …, k}` (the degree of `e_S` is `|S|`), and the differential is the contraction with `Φ`,
`(dω)_S = Σ_{i ∉ S} ε(i, S) Φ_i ω_{S ∪ {i}}`, where `ε(i, S) = (-1)^{#{j ∈ S | j < i}}` is the sign of moving `e_i` to
its place in `e_{S ∪ {i}}`.

The Koszul complex is an acyclic resolution of the smooth functions on `M₀ = Φ⁻¹(0)`
(Figueroa-O'Farrill–Kimura, *Homological approach to symplectic reduction*, Corollary 2.14):
* `d² = 0`;
* it is exact in every positive degree;
* in degree `0` the image of `d` is the ideal of the smooth functions that vanish on `M₀`;
* restriction to `M₀` is onto the smooth functions on `M₀`, i.e. the functions on `M₀` that near each point of `M₀`
  agree with a smooth function on `E`.

Together, `H₀ = C^∞(E) / (Φ₁, …, Φ_k) ≅ C^∞(M₀)` and `Hₚ = 0` for `p > 0`.
-/

namespace Lightlike.Gauge.BRST

open Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The sign `ε(i, S) = (-1)^{#{j ∈ S | j < i}}` of moving `e_i` to its place in `e_{S ∪ {i}}`. -/
def koszulSign (S : Finset (Fin k)) (i : Fin k) : ℝ := (-1) ^ (S.filter (· < i)).card

/-- **The Koszul differential** of `Φ`, the contraction with `Φ`: `(dc)_S = Σ_{i ∉ S} ε(i, S) Φ_i c_{S ∪ {i}}`. -/
def koszulD (Φ : E → Fin k → ℝ) (c : Finset (Fin k) → E → ℝ) (S : Finset (Fin k)) (x : E) : ℝ :=
  ∑ i ∈ Sᶜ, koszulSign S i * Φ x i * c (insert i S) x

/-- **The Koszul resolution** (Figueroa-O'Farrill–Kimura, Corollary 2.14). If `0` is a regular value of the smooth
map `Φ : E → ℝᵏ`, the Koszul complex of the components of `Φ` over the smooth functions on `E` is an acyclic
resolution of the smooth functions on `Φ⁻¹(0)`. -/
theorem koszul_resolution {Φ : E → Fin k → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hreg : ∀ x, Φ x = 0 → Function.Surjective (fderiv ℝ Φ x)) :
    (∀ c : Finset (Fin k) → E → ℝ, koszulD Φ (koszulD Φ c) = 0) ∧
    (∀ p : ℕ, 0 < p → ∀ c : Finset (Fin k) → E → ℝ, (∀ S, ContDiff ℝ ∞ (c S)) → (∀ S, S.card ≠ p → c S = 0) →
      koszulD Φ c = 0 → ∃ b : Finset (Fin k) → E → ℝ, (∀ S, ContDiff ℝ ∞ (b S)) ∧
        (∀ S, S.card ≠ p + 1 → b S = 0) ∧ koszulD Φ b = c) ∧
    (∀ f : E → ℝ, ContDiff ℝ ∞ f → ((∀ x, Φ x = 0 → f x = 0) ↔
      ∃ c : Finset (Fin k) → E → ℝ, (∀ S, ContDiff ℝ ∞ (c S)) ∧ (∀ S, S.card ≠ 1 → c S = 0) ∧
        koszulD Φ c ∅ = f)) ∧
    (∀ f : E → ℝ, (∀ z, Φ z = 0 → ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ᶠ y in 𝓝 z, Φ y = 0 → F y = f y) →
      ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ z, Φ z = 0 → F z = f z) := by
  sorry

end Lightlike.Gauge.BRST
