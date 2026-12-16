import Lightlike.Spacetime.EHManifold.CompactVariation
import Lightlike.Spacetime.EinsteinTwoDim

/-!
# On a surface the variation of the Einstein–Hilbert action vanishes (GE15 trust check)

On a two-dimensional manifold the integrand `⟨G + Λ g, h⟩_g` of the first variation is `Λ ⟨g, h⟩_g`
for every metric `g` (of any signature) and every symmetric tensor field `h`, because `Ric = ½ R g` in
two dimensions (`ricciUp_two_dim_of_isCoordMetric`, read in the chart at the point): the Einstein
tensor vanishes (`ehIntegrand_surface`). With `Λ = 0` the first variation of `∫_K R d vol_g`
therefore vanishes for every perturbation with compact support (`eh_first_variation_surface`), and on
a compact surface for every perturbation, with `K` the whole surface
(`eh_first_variation_closed_surface`).

## Main results

* `ehIntegrand_surface`: `⟨G + Λ g, h⟩_g = 0` on a surface when `Λ = 0`.
* `eh_first_variation_surface`: `d/dt ∫_K R(g + t h) d vol_{g + t h} = 0` at `t = 0`, for `h`
  vanishing outside the compact set `K`.
* `eh_first_variation_closed_surface`: the same on a compact surface, with `K` the whole surface and
  `h` arbitrary.

**Limits.** This is the statement that the variation vanishes; the Gauss–Bonnet theorem itself,
`∫ √g R = 4π χ` on a closed surface, is not proved (there is no Euler characteristic of a manifold in
Mathlib or in the library). The variation is that of `eh_first_variation_manifold_compact`, so the
regularity and the class of perturbations are those of that theorem.

## References

* D. Grumiller, W. Kummer, D. V. Vassilevich, *Dilaton gravity in two dimensions*, Phys. Rept. 369
  (2002), arXiv hep-th/0204253, eqs. (1.49)-(1.50), p. 16: the two-dimensional Hilbert–Einstein
  action is a total divergence, and on a closed surface of genus `γ` it is `∫ √g R = 8π (1 - γ)`.
-/

open MeasureTheory Set Manifold
open scoped ContDiff

noncomputable section

namespace Lightlike

set_option synthInstance.maxHeartbeats 400000

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M] [T2Space M] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) 2 M]

/-- **On a surface the variation integrand vanishes for `Λ = 0`**: `⟨G, h⟩_g = 0`, since the Einstein
tensor of a two-dimensional metric is zero. -/
theorem ehIntegrand_surface (g : NondegMetric 𝓘(ℝ, Fin 2 → ℝ) M)
    (h : SymBilinField 𝓘(ℝ, Fin 2 → ℝ) M) (p : M) : ehIntegrand g h 0 p = 0 := by
  have hy : extChartAt 𝓘(ℝ, Fin 2 → ℝ) p p ∈ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) p).target :=
    mem_extChartAt_target p
  have hp : (extChartAt 𝓘(ℝ, Fin 2 → ℝ) p).symm (extChartAt 𝓘(ℝ, Fin 2 → ℝ) p p) = p :=
    extChartAt_to_inv p
  rw [← hp, ehIntegrand_chart g h 0 p hy]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  rw [ricciUp_two_dim_of_isCoordMetric (g.isCoordMetric_coordMetric p) hy α β]
  ring

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **On a surface the first variation of `∫_K R d vol_g` vanishes** for every perturbation `h` that
vanishes outside the compact set `K`. -/
theorem eh_first_variation_surface (g : NondegMetric 𝓘(ℝ, Fin 2 → ℝ) M)
    (h : SymBilinField 𝓘(ℝ, Fin 2 → ℝ) M) {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ p, p ∉ K → h.h p = 0) :
    HasDerivAt (fun t : ℝ => ehAction (g.perturb h t) 0 K) 0 0 := by
  have hv := eh_first_variation_manifold_compact g h hK hsupp 0
  simpa only [ehIntegrand_surface, integral_zero, neg_zero] using hv

/-- **On a compact surface the first variation of `∫ R d vol_g` vanishes** for every perturbation of
the metric. -/
theorem eh_first_variation_closed_surface [CompactSpace M] (g : NondegMetric 𝓘(ℝ, Fin 2 → ℝ) M)
    (h : SymBilinField 𝓘(ℝ, Fin 2 → ℝ) M) :
    HasDerivAt (fun t : ℝ => ehAction (g.perturb h t) 0 univ) 0 0 :=
  eh_first_variation_surface g h isCompact_univ fun p hp => absurd (mem_univ p) hp

end Lightlike
