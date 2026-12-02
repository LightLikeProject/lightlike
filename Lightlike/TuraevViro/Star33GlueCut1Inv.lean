import Lightlike.TuraevViro.Star33MidX1QCont
import Lightlike.TuraevViro.Star33GlueSchur

/-!
# Gluing a network with inverted crossings into the slot `1̂` at a root of unity

The guest is the 15j network of colours `J', I'` with all crossings inverted, `net15j a⁻¹ J' I'`, opened at its own
cut of `1̂`: its band operator at the host's `q = a²` is `midX1Q a a⁻¹ J' I'` (cups, caps and vertices at `q`, the
crossings `a⁻¹ + a e`). It is a word with continuous entries (`entryCont_midX1Q_inv`), so the gluing of the host at
`1̂` at the root of unity (`closedVal_net15jCut1_glue_root_schur`) applies to it, with the legs of the guest equal to
those of the host in the same order. Its Schur coefficient is the inverted 15j network with `I' 1` the channel over the
quantum dimension (`schurCoef_midX1Q_inv`), so the glued value is a sum over the channels of the host and the inverted
guest, each closed with that channel (`closedVal_net15jCut1_glue_root_midX1Q_inv`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

theorem isTLWord_midX1Q {k : Type*} [Field k] (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q a c J I : Module.End k (ModelSpace k)) :=
  midBandOpRect_word a (isTLWord_host1BotReflQ a c J I hT) (isTLWord_host1TopReflQ a J I c hT)

/-- **The gluing at `1̂` at the root of unity of a guest with all crossings inverted**: the host at `1̂` with the
inverted band operator of the guest between the channel projectors is the sum over the channels `i, j` of the host and
of the inverted guest `net15j a⁻¹ J'` closed with the channel, over the quantum dimension. -/
theorem closedVal_net15jCut1_glue_root_midX1Q_inv {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {2, 3, 4}) (hb : 1 ≤ J {0, 2, 4}) (hc : 1 ≤ J {0, 3, 4})
    (hd' : 1 ≤ J {0, 2, 3}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I') (e₁ : J' {2, 3, 4} = J {2, 3, 4})
    (e₂ : J' {0, 2, 4} = J {0, 2, 4}) (e₃ : J' {0, 3, 4} = J {0, 3, 4}) (e₄ : J' {0, 2, 3} = J {0, 2, 3}) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) *
      midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂ))⁻¹ J' I' * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
            (closedVal (net15j (aHalf θ₀)⁻¹ J' (Function.update I' 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
                Module.End ℂ (ModelSpace ℂ)) /
              chebD (loopVal (qE θ₀)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) *
            closedVal (net15jCut1 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)) else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hX : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J' I') := by
    intro θ
    have hM := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂ))⁻¹ J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at hM
  have hXc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_inv J' I' hT' hJr hIr hd w).cast_counts (by rw [e₁, e₂]) (by rw [e₃, e₄])
  rw [closedVal_net15jCut1_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd'
    (X := fun θ => midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J' I') hX hXc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · congr 2
    have hs := schurCoef_midX1Q_inv (k := ℂ) (aHalf θ₀) J' I' hT' (i := i)
      (by rw [e₁, e₂, e₃, e₄]; unfold IsTriad; omega) (by rw [e₁, e₂]; unfold IsTriad; omega)
      (by rw [e₃, e₄]; omega) (by rw [e₁, e₂]; omega) (by rw [e₁, e₂]; omega)
    rw [e₁, e₂, e₃, e₄, aHalf_sq] at hs
    exact hs
  · rfl

end Lightlike.TV
