import Lightlike.TuraevViro.Star33MidX3
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.FusionRootGlue
import Lightlike.TuraevViro.HopfLinkRoot

/-!
# Continuity of the band operator of the cut of `3̂`

The reflected parts of the host at `3̂` (`host3BotRefl`, `host3TopRefl`) and the band operator `midX3` built from them
depend continuously on the angle `θ` (`q = e^{iθ}`) entrywise (`EntryCont`), when the colours are at most `N` and the
quantum dimensions below `N` do not vanish: each part is a product of cups, caps, crossings and vertices, each
continuous (`entryCont_nestCup`, `entryCont_nestCap`, `entryCont_bundleX`, `entryCont_sh_Vop`, `entryCont_sh_Wop`), and
`midX3` is continuous by `entryCont_midBandOpRect`. This is the continuity hypothesis of the gluings at the root of
unity.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

theorem entryCont_host3BotRefl (J : Finset (Fin 5) → ℕ) (θ₀ : ℝ) (w : ℕ) :
    EntryCont (J {0, 2, 4} + (J {1, 2, 4} + J {0, 1, 4}) + host3Tail J + w) w
      (fun θ => (host3BotRefl (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set h := J {0, 2, 4}; set c := J {0, 1, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have e : ∀ θ, (host3BotRefl (aHalf θ) J : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE θ) 0 h * (nestCap (qE θ) h i * (nestCap (qE θ) (h + 2 * i) j * nestCap (qE θ) (h + i) c)) := by
    intro θ
    simp [host3BotRefl, host3BotWord, wordRefl, evalWord, Gen.refl, Gen.eval, aHalf_sq, h, c, i, j]
  have b1 : EntryCont (2 * h + 2 * i + 2 * j + 2 * c + w) (2 * h + 2 * i + 2 * j + w)
      (fun θ => (nestCap (qE θ) (h + i) c : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap θ₀ c (2 * h + 2 * i + 2 * j + 2 * c + w) (by omega)).cast_counts rfl (by omega)
  have b2 : EntryCont (2 * h + 2 * i + 2 * j + w) (2 * h + 2 * i + w)
      (fun θ => (nestCap (qE θ) (h + 2 * i) j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap θ₀ j (2 * h + 2 * i + 2 * j + w) (by omega)).cast_counts rfl (by omega)
  have b3 : EntryCont (2 * h + 2 * i + w) (2 * h + w)
      (fun θ => (nestCap (qE θ) h i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap θ₀ i (2 * h + 2 * i + w) (by omega)).cast_counts rfl (by omega)
  have b4 : EntryCont (2 * h + w) w (fun θ => (nestCap (qE θ) 0 h : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap θ₀ h (2 * h + w) (by omega)).cast_counts rfl (by omega)
  exact ((b4.mul (b3.mul (b2.mul b1))).cast_counts (by simp only [host3Tail]; omega) rfl).congr
    (fun θ => (e θ).symm)

theorem entryCont_host3TopRefl (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {N : ℕ}
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) {θ₀ : ℝ} (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + host3Tail J + w)
      (fun θ => (host3TopRefl (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have := hJ {0, 2, 4}; have := hJ {0, 1, 2}; have := hJ {0, 1, 3}; have := hJ {0, 1, 4}; have := hJ {0, 3, 4}
  have := hJ {1, 2, 3}; have := hJ {1, 3, 4}; have := hJ {0, 2, 3}; have := hJ {1, 2, 4}; have := hJ {2, 3, 4}
  have := hI 0; have := hI 1; have := hI 2; have := hI 3; have := hI 4
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have e : ∀ θ, (host3TopRefl (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) =
      sh (h + (h + A) + c) (Vop (qE θ) i j ((i + j - I0) / 2)) *
      (sh (h + (h + A) + c + I0) (Vop (qE θ) j h ((j + h - I1) / 2)) *
      (sh (2 * h + A + c) (Wop (qE θ) E F ((E + F - I0) / 2)) *
      (sh (2 * h + A + c + E + F) (Wop (qE θ) D G ((D + G - I1) / 2)) *
      (nestCup (qE θ) 0 h * (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (A + c) F E *
      (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (A + c + F) D E *
      (nestCap (qE θ) (A + c + F + D) B * (sh A (Vop (qE θ) c F ((c + F - I2) / 2)) *
      (sh (A + I2 + D + B) (Vop (qE θ) B E ((B + E - I4) / 2)) * (sh A (Wop (qE θ) B D ((B + D - I2) / 2)) *
      (sh (A + 2 * B + 2 * D) (Wop (qE θ) A G ((A + G - I4) / 2)) * (nestCup (qE θ) (A + B) D *
      (nestCup (qE θ) A B * (nestCup (qE θ) (2 * A) G * nestCup (qE θ) 0 A)))))))))))))) := by
    intro θ
    simp [host3TopRefl, host3TopWord, wordRefl, evalWord, Gen.refl, Gen.eval, aHalf_sq]
    rfl
  have r1 : EntryCont (w) (2 * A + w) (fun θ => (nestCup (qE θ) 0 A : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCup (c := w) (by omega) θ₀ A).cast_counts rfl (by omega)
  have r2 : EntryCont (2 * A + w) (2 * A + 2 * G + w)
      (fun θ => (nestCup (qE θ) (2 * A) G : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCup (c := 2 * A + w) (by omega) θ₀ G).cast_counts rfl (by omega)
  have r3 : EntryCont (2 * A + 2 * G + w) (2 * A + 2 * B + 2 * G + w)
      (fun θ => (nestCup (qE θ) A B : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCup (c := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts rfl (by omega)
  have r4 : EntryCont (2 * A + 2 * B + 2 * G + w) (2 * A + 2 * B + 2 * D + 2 * G + w)
      (fun θ => (nestCup (qE θ) (A + B) D : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCup (c := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts rfl (by omega)
  have r5 : EntryCont (2 * A + 2 * B + 2 * D + 2 * G + w) (A + 2 * B + 2 * D + G + I4 + w)
      (fun θ => (sh (A + 2 * B + 2 * D) (Wop (qE θ) A G ((A + G - I4) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := N) (m := A + 2 * B + 2 * D + G + I4 + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts (by omega) rfl
  have r6 : EntryCont (A + 2 * B + 2 * D + G + I4 + w) (A + B + D + G + I2 + I4 + w)
      (fun θ => (sh A (Wop (qE θ) B D ((B + D - I2) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := N) (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts (by omega) rfl
  have r7 : EntryCont (A + B + D + G + I2 + I4 + w) (A + 2 * B + D + E + G + I2 + w)
      (fun θ => (sh (A + I2 + D + B) (Vop (qE θ) B E ((B + E - I4) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := N) (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts rfl (by omega)
  have r8 : EntryCont (A + 2 * B + D + E + G + I2 + w) (A + 2 * B + D + E + F + G + c + w)
      (fun θ => (sh A (Vop (qE θ) c F ((c + F - I2) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := N) (m := A + 2 * B + D + E + G + I2 + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts rfl (by omega)
  have r9 : EntryCont (A + 2 * B + D + E + F + G + c + w) (A + D + E + F + G + c + w)
      (fun θ => (nestCap (qE θ) (A + c + F + D) B : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap θ₀ B (A + 2 * B + D + E + F + G + c + w) (by omega)).cast_counts rfl (by omega)
  have r10 : EntryCont (A + D + E + F + G + c + w) (A + D + E + F + G + c + w)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (A + c + F) D E) θ₀ :=
    entryCont_bundleX θ₀ _ _ _ (by omega)
  have r11 : EntryCont (A + D + E + F + G + c + w) (A + D + E + F + G + c + w)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (A + c) F E) θ₀ :=
    entryCont_bundleX θ₀ _ _ _ (by omega)
  have r12 : EntryCont (A + D + E + F + G + c + w) (A + D + E + F + G + c + 2 * h + w)
      (fun θ => (nestCup (qE θ) 0 h : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCup (c := A + D + E + F + G + c + w) (by omega) θ₀ h).cast_counts rfl (by omega)
  have r13 : EntryCont (A + D + E + F + G + c + 2 * h + w) (A + E + F + I1 + c + 2 * h + w)
      (fun θ => (sh (2 * h + A + c + E + F) (Wop (qE θ) D G ((D + G - I1) / 2)) :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := N) (m := A + E + F + I1 + c + 2 * h + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts (by omega) rfl
  have r14 : EntryCont (A + E + F + I1 + c + 2 * h + w) (A + I0 + I1 + c + 2 * h + w)
      (fun θ => (sh (2 * h + A + c) (Wop (qE θ) E F ((E + F - I0) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := N) (m := A + I0 + I1 + c + 2 * h + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts (by omega) rfl
  have r15 : EntryCont (A + I0 + I1 + c + 2 * h + w) (A + I0 + c + 3 * h + j + w)
      (fun θ => (sh (h + (h + A) + c + I0) (Vop (qE θ) j h ((j + h - I1) / 2)) :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := N) (m := A + I0 + I1 + c + 2 * h + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts rfl (by omega)
  have r16 : EntryCont (A + I0 + c + 3 * h + j + w) (A + c + 3 * h + i + 2 * j + w)
      (fun θ => (sh (h + (h + A) + c) (Vop (qE θ) i j ((i + j - I0) / 2)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := N) (m := A + I0 + c + 3 * h + j + w) θ₀ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hd).cast_counts rfl (by omega)
  exact ((r16.mul (r15.mul (r14.mul (r13.mul (r12.mul (r11.mul (r10.mul (r9.mul (r8.mul (r7.mul (r6.mul (r5.mul
    (r4.mul (r3.mul (r2.mul r1))))))))))))))).cast_counts rfl
    (by simp only [host3Tail]; omega)).congr (fun θ => (e θ).symm)

/-- **The band operator of the cut of `3̂` is continuous in the angle.** -/
theorem entryCont_midX3 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {N : ℕ}
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) {θ₀ : ℝ} (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (w : ℕ) :
    EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w)
      (fun θ => (midX3 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
  entryCont_midBandOpRect (fun w => (entryCont_host3BotRefl J θ₀ w).cast_counts (by ring) rfl)
    (fun w => (entryCont_host3TopRefl J I hT hJ hI hd w).cast_counts rfl (by ring)) w

end Lightlike.TV
