import Lightlike.TuraevViro.Star33Twist0124
import Lightlike.TuraevViro.CraneYetterNet15jChannelRoot

/-!
# The braiding of the two legs of a vertex in any closed word at a root of unity

The crossing of the two legs of a vertex `V(m, b; i)` turns it into `V(b, m; i)` up to the twist eigenvalue
`λ(m, b; i) = twistEig a m b i` (`twist_Vop'`), and dually for `W` (`twist_Wop'`). Those hold where the quantum integers up
to `m + b + 1` are nonzero, so at a root of unity of level `r` only for `m + b ≤ r - 3`. In a closed word the identity
passes to the root for every pair of legs within the level whose channel is within the level: with a costate `T` above
and a state `B` below the slot at `s`, both with continuous entries, the closed word with the crossed vertex
`X(0; m, b) V(m, b; i)` in the slot is `λ(m, b; i)` times the closed word with `V(b, m; i)` there
(`closedVal_slot_braid`), and the closed word with the crossed dual vertex `W(m, b; i) X(0; b, m)` is `λ(m, b; i)` times
the closed word with `W(b, m; i)` (`closedVal_slot_braid_W`). The crossing coefficient is `a = e^{iθ/2}` (`aHalf`) and
`λ` is in the convention of `twistEig`. The words of the host other than the slot sit inside `T` or `B`.
-/

open Lightlike.TemperleyLieb Filter Topology

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- **The braiding of a vertex in a closed word at a root of unity.** With a costate `T` above the slot at `s` (window
`s + (m + b) + t`) and a state `B` below it (window `s + (m + b - 2i) + t`), both with continuous entries at a root angle
`θ₀` of level `r`, legs `m, b ≤ r - 2` and the channel `m + b - 2i ≤ r - 2`:
`⟨T · sh_s (X(0; m, b) V(m, b; i)) · B⟩ = λ(m, b; i) ⟨T · sh_s V(b, m; i) · B⟩`. -/
theorem closedVal_slot_braid (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t m b i : ℕ} (him : i ≤ m) (hib : i ≤ b)
    (hm : m ≤ r - 2) (hb : b ≤ r - 2) (he : m + b - 2 * i ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hTc : EntryCont (s + (m + b) + t) 0 T θ₀) (hBc : EntryCont 0 (s + (m + b - 2 * i) + t) B θ₀) :
    closedVal (T θ₀ * sh s (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 m b * Vop (qE θ₀) m b i) * B θ₀) =
      twistEig (aHalf θ₀) m b i * closedVal (T θ₀ * sh s (Vop (qE θ₀) b m i) * B θ₀) := by
  have hd0 : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have cV : EntryCont (s + (m + b - 2 * i) + t) (s + (m + b - 2 * i) + t + 2 * i)
      (fun θ => sh s (Vop (qE θ) m b i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Vop (N := r - 1) θ₀ him hib (by omega) (by omega) (by omega) (by omega) hd0
  have cV' : EntryCont (s + (m + b - 2 * i) + t) (s + (m + b - 2 * i) + t + 2 * i)
      (fun θ => sh s (Vop (qE θ) b m i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Vop (N := r - 1) θ₀ hib him (by omega) (by omega) (by omega) (by omega) hd0
  have cX : EntryCont (s + (m + b) + t) (s + (m + b) + t)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s m b) θ₀ :=
    entryCont_bundleX θ₀ s m b (by omega)
  have cT : EntryCont (s + (m + b - 2 * i) + t + 2 * i) 0 T θ₀ := hTc.cast_counts (by omega) rfl
  have cX' : EntryCont (s + (m + b - 2 * i) + t + 2 * i) (s + (m + b - 2 * i) + t + 2 * i)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s m b) θ₀ := cX.cast_counts (by omega) (by omega)
  have hL : ContinuousAt (fun θ => closedVal (T θ *
      sh s (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b * Vop (qE θ) m b i) * B θ)) θ₀ :=
    ((((cT.mul cX').mul cV).mul hBc).congr fun θ => by
      simp only [sh_mul, sh_bundleX, mul_assoc]).continuousAt_closedVal
  have hR : ContinuousAt (fun θ => twistEig (aHalf θ) m b i *
      closedVal (T θ * sh s (Vop (qE θ) b m i) * B θ)) θ₀ :=
    (continuous_twistEig_aHalf m b i).continuousAt.mul ((cT.mul cV').mul hBc).continuousAt_closedVal
  refine eq_of_eventually_punctured hL hR ?_
  filter_upwards [eventually_generic θ₀ (m + b + 2)] with θ hG
  have hdg : ∀ j, j < m + b + 2 → chebD (loopVal (aHalf θ ^ 2)) j ≠ 0 :=
    fun j hj => by rw [aHalf_sq]; exact hG.1 j hj.le
  have hV := twist_Vop' (aHalf θ) him hib hdg le_rfl
  rw [aHalf_sq] at hV
  rw [hV, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]

/-- **The braiding of a dual vertex in a closed word at a root of unity.** With a costate `T` above the slot at `s`
(window `s + (m + b - 2i) + t`) and a state `B` below it (window `s + (b + m) + t`):
`⟨T · sh_s (W(m, b; i) X(0; b, m)) · B⟩ = λ(m, b; i) ⟨T · sh_s W(b, m; i) · B⟩`. -/
theorem closedVal_slot_braid_W (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t m b i : ℕ} (him : i ≤ m) (hib : i ≤ b)
    (hm : m ≤ r - 2) (hb : b ≤ r - 2) (he : m + b - 2 * i ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hTc : EntryCont (s + (m + b - 2 * i) + t) 0 T θ₀) (hBc : EntryCont 0 (s + (b + m) + t) B θ₀) :
    closedVal (T θ₀ * sh s (Wop (qE θ₀) m b i * bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 b m) * B θ₀) =
      twistEig (aHalf θ₀) m b i * closedVal (T θ₀ * sh s (Wop (qE θ₀) b m i) * B θ₀) := by
  have hd0 : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have cW : EntryCont (s + (m + b - 2 * i) + t + 2 * i) (s + (m + b - 2 * i) + t)
      (fun θ => sh s (Wop (qE θ) m b i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Wop (N := r - 1) θ₀ him hib (by omega) (by omega) (by omega) (by omega) hd0
  have cW' : EntryCont (s + (m + b - 2 * i) + t + 2 * i) (s + (m + b - 2 * i) + t)
      (fun θ => sh s (Wop (qE θ) b m i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Wop (N := r - 1) θ₀ hib him (by omega) (by omega) (by omega) (by omega) hd0
  have cX : EntryCont (s + (b + m) + t) (s + (b + m) + t)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s b m) θ₀ :=
    entryCont_bundleX θ₀ s b m (by omega)
  have cB : EntryCont 0 (s + (m + b - 2 * i) + t + 2 * i) B θ₀ := hBc.cast_counts rfl (by omega)
  have cX' : EntryCont (s + (m + b - 2 * i) + t + 2 * i) (s + (m + b - 2 * i) + t + 2 * i)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s b m) θ₀ := cX.cast_counts (by omega) (by omega)
  have hL : ContinuousAt (fun θ => closedVal (T θ *
      sh s (Wop (qE θ) m b i * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 b m) * B θ)) θ₀ :=
    (((hTc.mul (cW.mul cX')).mul cB).congr fun θ => by
      simp only [sh_mul, sh_bundleX, mul_assoc]).continuousAt_closedVal
  have hR : ContinuousAt (fun θ => twistEig (aHalf θ) m b i *
      closedVal (T θ * sh s (Wop (qE θ) b m i) * B θ)) θ₀ :=
    (continuous_twistEig_aHalf m b i).continuousAt.mul ((hTc.mul cW').mul cB).continuousAt_closedVal
  refine eq_of_eventually_punctured hL hR ?_
  filter_upwards [eventually_generic θ₀ (m + b + 2)] with θ hG
  have hdg : ∀ j, j < m + b + 2 → chebD (loopVal (aHalf θ ^ 2)) j ≠ 0 :=
    fun j hj => by rw [aHalf_sq]; exact hG.1 j hj.le
  have hW := twist_Wop' (aHalf θ) him hib hdg le_rfl
  rw [aHalf_sq] at hW
  rw [hW, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]

end Lightlike.TV
