import Mathlib
import Lightlike.TemperleyLieb.ChannelFusion

/-!
# A pair projector that fuses only into vanishing channels

Let `φ` be any function of the operator placed on a band of two bundles `a, b`, for instance the closed value
`Y ↦ ⟨T · sh_s Y · B⟩` of a network with the band in its middle, or a cut of it. Suppose the pair projector
`Q(a, b)` fuses in `φ` into the channels within a level `L`:
`φ(Q(a, b)) = Σ_i κ_i⁻¹ φ(V_i W_i)` over the arcs `i ≤ min(a, b)` with `a + b - i ≤ L`
(at `q = e^{±iπ/r}`, `L = r - 2`, this is `Lightlike.TV.closedVal_mid_band_Qab_root_gen`). Then `φ(Q(a, b)) = 0`
as soon as every channel within the level gives `0`:

* by the channel index `i` (`eq_zero_of_fusion_channels`);
* by the channel colour `e = a + b - 2i`, which runs over the colours admissible with `(a, b)` at the level `L`, a
  triangle with `a + b + e ≤ 2L`, at the index `i = (a + b - e)/2` (`eq_zero_of_fusion_colours`).

The out-of-level channels never enter: the fusion has dropped them. This is how a closed network vanishes when one of
its boxes can only fuse into colours that admit no colouring of the rest of the network.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A pair projector that fuses only into vanishing channels gives `0`, by the channel index.** For any function
`φ` of the band operator in which `Q(a, b)` fuses into the channels `i` with `a + b - i ≤ L`, if `φ(V_i W_i) = 0` for
every such channel then `φ(Q(a, b)) = 0`.

Beyond QU2: any closed (or cut) network value at a root of unity in which a projector pair fuses
(`closedVal_mid_band_Qab_root_gen`, `mtr_Qab_root`) and every channel is killed by an inadmissible vertex elsewhere,
e.g. the vanishing of a Turaev-Viro or Crane-Yetter amplitude whose colouring cannot be completed. -/
theorem eq_zero_of_fusion_channels (q : kˣ) {a b L : ℕ} (φ : Module.End k (ModelSpace k) → k)
    (hF : φ (Qab q a b) = ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ L),
      (kapRec q a b i)⁻¹ * φ (Vop q a b i * Wop q a b i))
    (hch : ∀ i, i ≤ a → i ≤ b → a + b - i ≤ L → φ (Vop q a b i * Wop q a b i) = 0) :
    φ (Qab q a b) = 0 := by
  rw [hF]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have := min_le_left a b
  have := min_le_right a b
  exact mul_eq_zero_of_right _ (hch i (by omega) (by omega) hi.2)

/-- **A pair projector that fuses only into vanishing channels gives `0`, by the channel colour.** For any function
`φ` of the band operator in which `Q(a, b)` fuses into the channels within the level `L`, if the channel of every
colour `e` admissible with `(a, b)` at that level (`a + b + e` even, a triangle, `a + b + e ≤ 2L`) gives `0`, at the
index `(a + b - e)/2`, then `φ(Q(a, b)) = 0`. The hypotheses on `e` are, in order, those of
`Lightlike.TV.qAdm (L + 2) a b e`.

Beyond QU2: the form in which vanishing is usually known, by fusion rules on colours rather than arc counts; e.g. a
network whose box `(a, b)` can only fuse into colours with no admissible completion of the colouring. -/
theorem eq_zero_of_fusion_colours (q : kˣ) {a b L : ℕ} (φ : Module.End k (ModelSpace k) → k)
    (hF : φ (Qab q a b) = ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ L),
      (kapRec q a b i)⁻¹ * φ (Vop q a b i * Wop q a b i))
    (hch : ∀ e, (a + b + e) % 2 = 0 → e ≤ a + b → a ≤ b + e → b ≤ a + e → a + b + e ≤ 2 * L →
      φ (Vop q a b ((a + b - e) / 2) * Wop q a b ((a + b - e) / 2)) = 0) :
    φ (Qab q a b) = 0 := by
  refine eq_zero_of_fusion_channels q φ hF fun i hia hib hiL => ?_
  have h := hch (a + b - 2 * i) (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [show (a + b - (a + b - 2 * i)) / 2 = i by omega] at h

end Lightlike.TemperleyLieb
