import Mathlib

/-!
# The Koszul resolution of the smooth functions on a regular level set

Let `Φ = (Φ₁, …, Φ_k) : M → ℝᵏ` be smooth on a smooth manifold `M` (Hausdorff, second countable, without boundary,
modelled on a finite-dimensional real vector space `E`), with `0` a regular value (the differential of `Φ` is onto at
every zero). For a Hamiltonian action with moment map `μ`, `Φ` is the list of
components of `μ` in a basis of the dual of the Lie algebra; the group plays no role in this statement.

The Koszul complex of `Φ` over `C^∞(M)` has the chains `ω = Σ_S ω_S e_S`, one smooth coefficient for each subset
`S ⊆ {1, …, k}` (the degree of `e_S` is `|S|`), and the differential is the contraction with `Φ`,
`(dω)_S = Σ_{i ∉ S} ε(i, S) Φ_i ω_{S ∪ {i}}`, where `ε(i, S) = (-1)^{#{j ∈ S | j < i}}` is the sign of moving `e_i` to
its place in `e_{S ∪ {i}}`.

The Koszul complex is an acyclic resolution of the smooth functions on `M₀ = Φ⁻¹(0)`
(Figueroa-O'Farrill–Kimura, *Homological approach to symplectic reduction*, Corollary 2.14):
* `d² = 0`;
* it is exact in every positive degree;
* in degree `0` the image of `d` is the ideal of the smooth functions that vanish on `M₀`;
* restriction to `M₀` is onto the smooth functions on `M₀`, i.e. the functions on `M₀` that near each point of `M₀`
  agree with a smooth function on `M`.

Together, `H₀ = C^∞(M) / (Φ₁, …, Φ_k) ≅ C^∞(M₀)` and `Hₚ = 0` for `p > 0`. The theorem is `koszul_resolution`
(`Lightlike/Gauge/BRST/KoszulResolution.lean`); this file has the definitions.
-/

namespace Lightlike.Gauge.BRST

open Filter Topology
open scoped ContDiff Manifold

variable {X : Type*} {k : ℕ}

/-- The sign `ε(i, S) = (-1)^{#{j ∈ S | j < i}}` of moving `e_i` to its place in `e_{S ∪ {i}}`. -/
def koszulSign (S : Finset (Fin k)) (i : Fin k) : ℝ := (-1) ^ (S.filter (· < i)).card

/-- **The Koszul differential** of `Φ`, the contraction with `Φ`: `(dc)_S = Σ_{i ∉ S} ε(i, S) Φ_i c_{S ∪ {i}}`. -/
def koszulD (Φ : X → Fin k → ℝ) (c : Finset (Fin k) → X → ℝ) (S : Finset (Fin k)) (x : X) : ℝ :=
  ∑ i ∈ Sᶜ, koszulSign S i * Φ x i * c (insert i S) x

end Lightlike.Gauge.BRST
