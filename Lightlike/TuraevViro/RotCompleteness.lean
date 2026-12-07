import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.CraneYetterArcWord
import Lightlike.TemperleyLieb.Rotation

/-!
# Completeness inside a partial trace, in a closed word, at a root of unity

`rot q n X = N*(0, n) · sh_n X · N(0, n)` (`Lightlike/TemperleyLieb/Rotation.lean`) is a partial trace of `X`: its first `n` input strands come
from a rainbow of cups and its first `n` output strands go into a rainbow of caps, so that `n` strands of `X` are closed
into loops (for example `rot q n 1` is a scalar). The fusion identity `Q(a, b) = Σ_i κ_i⁻¹ V_i W_i` at a band in the
middle of a closed network at the root of unity (`closedVal_mid_band_Qab_root`) holds inside such a partial trace: the
caps and cups are absorbed into the costate and the state (`sh_rot_eq`), which stay words with continuous entries
(`closedVal_rot_Qab_root`). The case `n = 0` is `closedVal_mid_band_Qab_root` itself.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- The partial trace at `s`: its caps and cups, at `s`, around the band at `s + n`. -/
theorem sh_rot_eq {k : Type*} [Field k] (q : kˣ) (s n : ℕ) (X : Module.End k (ModelSpace k)) :
    sh s (rot q n X) = nestCap q s n * sh (s + n) X * nestCup q s n := by
  rw [rot, sh_mul, sh_mul, sh_nestCap, sh_nestCup, sh_sh, Nat.zero_add]

/-- **Completeness inside a partial trace in a closed word, at the root of unity**: for `q = e^{±iπ/r}`, a state `B`
and a costate `T` on `s + (a + b) + t` strands (continuous families of words), `1 ≤ a, b ≤ r - 2` and any `n`,
`⟨T · sh_s (rot_n Q(a, b)) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_s (rot_n (V_i W_i)) · B⟩` over the channels `i` with
`a + b - i ≤ r - 2`, where `rot_n` closes `n` strands of the band into loops (a partial trace, not a turn of the band). -/
theorem closedVal_rot_Qab_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b t n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (rot (qE θ₀) n (Qab (qE θ₀) a b)) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ *
          closedVal (T θ₀ * sh s (rot (qE θ₀) n (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i)) * B θ₀) := by
  -- the bending caps join the costate, the bending cups the state
  set T' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => T θ * nestCap (qE θ) s n with hT'
  set B' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => nestCup (qE θ) s n * B θ with hB'
  have hTw : ∀ θ, IsTLWord (qE θ) (s + n + (a + b) + (t + n)) 0 (T' θ) := fun θ =>
    ((hT θ).mul (isTLWord_nestCap (qE θ) (l := s) (m := s + (a + b) + t) (by omega) n)).cast_counts
      (by omega) rfl
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (s + n + (a + b) + (t + n)) (B' θ) := fun θ =>
    ((isTLWord_nestCup (qE θ) (l := s) (m := s + (a + b) + t) (by omega) n).mul (hB θ)).cast_counts
      rfl (by omega)
  have hTwc : ∀ w, EntryCont (s + n + (a + b) + (t + n) + w) w T' θ₀ := fun w =>
    ((hTc w).mul ((entryCont_nestCap (l := s) θ₀ n (s + (a + b) + t + w + 2 * n) (by omega)).cast_counts rfl
      (by omega))).cast_counts (by omega) rfl
  have hBwc : ∀ w, EntryCont w (s + n + (a + b) + (t + n) + w) B' θ₀ := fun w =>
    ((entryCont_nestCup (l := s) (c := s + (a + b) + t + w) (by omega) θ₀ n).mul (hBc w)).cast_counts rfl
      (by omega)
  have key := closedVal_mid_band_Qab_root hθ₀ hr ha hb ha' hb' hTw hBw hTwc hBwc
  have e : ∀ X : Module.End ℂ (ModelSpace ℂ), T θ₀ * sh s (rot (qE θ₀) n X) * B θ₀ =
      T' θ₀ * sh (s + n) X * B' θ₀ := fun X => by
    rw [sh_rot_eq]; simp only [hT', hB', mul_assoc]
  rw [e, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e]

end Lightlike.TV
