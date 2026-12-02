import Lightlike.TuraevViro.Star33Cut4Root
import Lightlike.TuraevViro.Star33GlueRoot

/-!
# The host at `4̂` with the cut word of `3̂` inserted, at the root of unity

The host `net15jCut4` of one colouring, with the cut word of `3̂` of a second colouring (`net15jCut3R`, from its lower
legs `(124, 014)` to its upper legs `(024, 012)`, in the second colouring's labels) inserted between the two level pairs
of the slot, is the double sum over the channels with the Schur coefficients (`closedVal_net15jCut4_glue_root_schur`
with `X = net15jCut3R`). The hypotheses `hn`, `hm` only match the total widths of the slot and the word.

This is a general statement about the insertion, not the face-to-face gluing of the tetrahedron `0124` in the 3-3 move:
there the slot of `4̂` of `01245` has the legs `(014, 124)` below and `(012, 024)` above (global labels), the reverse of
the word's legs, so the faces are matched only after the legs of the slot are crossed.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **The host at `4̂` with the cut word of `3̂` of a second colouring inserted**, at the root of unity, as the double
sum over the channels of the Schur coefficients. The word is inserted in its own leg order; see the module docstring
for the 3-3 move. -/
theorem closedVal_net15jCut4_glue_root_cut3R {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (hn : J' {0, 1, 4} + J' {1, 2, 4} = J {0, 1, 3} + J {1, 2, 3})
    (hm : J' {0, 1, 2} + J' {0, 2, 4} = J {0, 1, 2} + J {0, 2, 3}) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) *
      net15jCut3R (aHalf θ₀) J' I' * Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
            schurCoef (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) (J {0, 1, 2}) (J {0, 2, 3})
              (net15jCut3R (aHalf θ₀) J' I') i *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ'' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hI'' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  exact closedVal_net15jCut4_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd'
    (X := fun θ => net15jCut3R (aHalf θ) J' I')
    (fun θ => by
      have h := isTLWord_net15jCut3R (k := ℂ) (aHalf θ) J' I' hT'
      rw [aHalf_sq] at h
      exact h.cast_counts hn hm)
    (fun w => (entryCont_net15jCut3R J' I' θ₀ w hd hJ'' hI'' hT').cast_counts (by rw [hn]) (by rw [hm]))

end Lightlike.TV
