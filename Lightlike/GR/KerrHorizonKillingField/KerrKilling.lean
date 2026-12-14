import Lightlike.GR.KerrRicci
import Lightlike.GR.KerrHorizon
import Lightlike.Spacetime.CoordKilling
import Lightlike.Spacetime.NondegOpen

/-!
# The horizon Killing field of Kerr

On the Kerr domain `kerrU M a` (Boyer–Lindquist coordinates) as a manifold (`kerrOpen`), with the Kerr metric as a
nondegenerate metric on it (`kerrNondeg`, through `openNondeg`):

* `kerr_coordField_killing`: the coordinate fields `∂_t` and `∂_φ` of every chart are Killing fields for the
  Levi-Civita connection, since the components of the Kerr metric do not depend on `t` and `φ` (`pd_kerrMetric`);
* `kerr_chi_isKilling`: hence so is `χ = ∂_t + Ω_H ∂_φ` with `Ω_H = kerrOmega M a`, the field whose squared norm
  `kerrChiNorm` vanishes on `r = r₊` (`kerr_chi_null`, `kerrChiNorm_eq`) and whose limit
  `(∇N·∇N)/(−4N) → κ²` is `kerr_surfaceGravity`.

**Limits.** The Boyer–Lindquist domain (`Σ ≠ 0` (`r > 0`, and `r ≤ 0` off the ring `r = 0, θ = π/2`), `Δ ≠ 0`, `0 < θ < π`), which does not contain the horizon; the
statements hold at every point of every chart domain, for any connection that is the Levi-Civita connection.
-/

open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lightlike

variable (M a : ℝ)

/-- The Boyer–Lindquist domain of Kerr as an open subset of `ℝ⁴`. -/
def kerrOpen : Opens (Fin 4 → ℝ) := ⟨kerrU M a, isOpen_kerrU M a⟩

/-- **The Kerr metric** as a nondegenerate metric on the manifold `kerrOpen M a`. -/
def kerrNondeg : NondegMetric 𝓘(ℝ, Fin 4 → ℝ) (kerrOpen M a) :=
  openNondeg (kerrOpen M a) (kerrMetric M a) (isCoordMetric_kerr M a)

/-- Chart targets of `kerrOpen` lie in the Kerr domain. -/
theorem target_subset_kerrU (x₀ : kerrOpen M a) :
    (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).target ⊆ kerrU M a := fun y hy => by
  have h2 : (((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm y : kerrOpen M a) : Fin 4 → ℝ) ∈ kerrU M a :=
    ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm y : kerrOpen M a).2
  rwa [opens_extChartAt_symm (kerrOpen M a) x₀ hy] at h2

variable {M a} (cov : Connection 𝓘(ℝ, Fin 4 → ℝ) (kerrOpen M a)) (h : cov.IsLeviCivita (kerrNondeg M a))

include h in
/-- **`∂_t` and `∂_φ` are Killing fields of Kerr** (coordinate indices `0` and `3`), at every point of every chart
domain. -/
theorem kerr_coordField_killing (x₀ : kerrOpen M a) {k : Fin 4} (hk : k = 0 ∨ k = 3) {p : kerrOpen M a}
    (hp : p ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).source) :
    IsKillingAt cov (kerrNondeg M a) (coordField x₀ k) p := by
  refine coordField_killing (kerrNondeg M a) x₀ cov h k ?_ hp
  intro y hy i j
  have hyU := target_subset_kerrU M a x₀ hy
  have hev : (fun z => (kerrNondeg M a).coordMetric x₀ z i j) =ᶠ[𝓝 y] fun z => kerrMetric M a z i j := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).mem_nhds hy] with z hz
    rw [kerrNondeg, openNondeg_coordMetric (kerrOpen M a) (kerrMetric M a) (isCoordMetric_kerr M a) x₀ hz]
  rw [pd_congr hev, pd_kerrMetric M a hyU]
  rcases hk with rfl | rfl <;> simp

include h in
/-- **The horizon generator `χ = ∂_t + Ω_H ∂_φ` is a Killing field of Kerr**, at every point of every chart domain,
with `Ω_H = kerrOmega M a`. -/
theorem kerr_chi_isKilling (x₀ : kerrOpen M a) {p : kerrOpen M a}
    (hp : p ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).source) :
    IsKillingAt cov (kerrNondeg M a) (coordField x₀ 0 + kerrOmega M a • coordField x₀ 3) p := by
  have hp0 : p ∈ (tTriv (E := Fin 4 → ℝ) x₀).baseSet := by
    simpa [tTriv, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
  have h0 := mdiffAt_coordField x₀ 0 hp0
  have h3 := mdiffAt_coordField x₀ 3 hp0
  have hK0 := kerr_coordField_killing cov h x₀ (Or.inl rfl) hp
  have hK3 := kerr_coordField_killing cov h x₀ (Or.inr rfl) hp
  have hcov : cov (coordField x₀ 0 + kerrOmega M a • coordField x₀ 3) p =
      cov (coordField x₀ 0) p + kerrOmega M a • cov (coordField x₀ 3) p := by
    rw [cov.isCovariantDerivativeOnUniv.add h0 h3.smul_const_section,
      cov.isCovariantDerivativeOnUniv.smul_const _ h3]
  intro v w
  rw [hcov]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  have e0 := hK0 v w
  have e3 := hK3 v w
  linear_combination e0 + kerrOmega M a * e3

end Lightlike
