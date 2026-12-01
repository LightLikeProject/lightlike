import Lightlike.TuraevViro.Star33Cut4Words
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.FusionRootGlue

/-!
# The pieces of the host at `4̂` have continuous entries in the angle

The caps above the slot of `4̂` (`entryCont_net15jCutTop4`), the middle part (`entryCont_net15jCutMid4`), the lower
part of the 15j network (`entryCont_net15jLower`) and the network below the slot (`entryCont_net15jCutBot4`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCutTop4 (w : ℕ) :
    EntryCont (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop4 (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  have c1 := (entryCont_nestCap' (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts
    (n' := A + 2 * B + 2 * D + (A + G) + G + w) (by omega) rfl
  have c2 := (entryCont_nestCap' (l := A) (m := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts
    (n' := 2 * A + 2 * B + 2 * G + w) (by omega) rfl
  have c3 := (entryCont_nestCap' (l := 2 * A) (m := 2 * A + w) (by omega) θ₀ G).cast_counts
    (n' := 2 * A + 2 * G + w) (by omega) rfl
  have c4 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ A).cast_counts (n' := 2 * A + w) (by omega) rfl
  refine (((c4.mul c3).mul c2).mul c1).congr fun θ => ?_
  simp only [net15jCutTop4, aHalf_sq]

theorem entryCont_net15jCutMid4 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) (w : ℕ) :
    EntryCont (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w)
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutMid4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h2t
  have := hJ {0, 1, 3}; have := hJ {0, 3, 4}; have := hJ {0, 1, 4}; have := hJ {1, 3, 4}; have := hI 2
  set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}; set D := J {0, 3, 4}
  set G := J {0, 2, 3}; set B := J {0, 1, 3}
  set I2 := I 2
  have x1 := entryCont_bundleX (N := A + c + E + F + D + G + w) θ₀ (A + c) E F (by omega)
  have x2 := entryCont_bundleX (N := A + c + E + F + D + G + w) θ₀ (A + c + F) E D (by omega)
  have u := entryCont_nestCup (l := A + c + F + D) (c := A + c + E + F + D + G + w) (by omega) θ₀ B
  have w2 := (entryCont_sh_Wop (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + I2 + D + 2 * B + E + G + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (n' := A + c + E + F + D + G + w + 2 * B) (by omega) rfl
  have v2 := (entryCont_sh_Vop (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + I2 + D + 2 * B + E + G + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (m' := A + 2 * B + 2 * D + (B + E) + G + w) rfl (by omega)
  refine ((((v2.mul w2).mul u).mul x2).mul x1).congr fun θ => ?_
  simp only [net15jCutMid4, bandCross, aHalf_sq]

theorem entryCont_net15jLower (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (w : ℕ) :
    EntryCont (J {0, 2, 4} + w)
      (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jLower (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h3b; obtain ⟨_, _, _, _⟩ := h0b; obtain ⟨_, _, _, _⟩ := h1b
  obtain ⟨_, _, _, _⟩ := h3t; obtain ⟨_, _, _, _⟩ := h0t; obtain ⟨_, _, _, _⟩ := h1t
  have := hJ {0, 2, 4}; have := hJ {0, 1, 2}; have := hJ {0, 1, 4}; have := hJ {1, 2, 3}; have := hJ {1, 3, 4}
  have := hJ {0, 3, 4}; have := hJ {0, 2, 3}; have := hJ {1, 2, 4}; have := hJ {2, 3, 4}
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set D := J {0, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I3 := I 3
  have k1 := entryCont_nestCup (l := 0) (c := h + w) (by omega) θ₀ i
  have k2 := (entryCont_nestCup (l := 2 * i) (c := h + w + 2 * i) (by omega) θ₀ j)
  have k3 := (entryCont_nestCup (l := i) (c := h + w + 2 * i + 2 * j) (by omega) θ₀ c)
  have w3 := (entryCont_sh_Wop (p := 0) (x := i) (y := c) (f := (i + c - I3) / 2) (m := I3 + c + i + 2 * j + h + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := h + w + 2 * i + 2 * j + 2 * c) (by omega) rfl
  have w0 := (entryCont_sh_Wop (p := I3 + c) (x := i) (y := j) (f := (i + j - I0) / 2) (m := I3 + c + I0 + j + h + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := I3 + c + i + 2 * j + h + w) (by omega) rfl
  have w1 := (entryCont_sh_Wop (p := I3 + c + I0) (x := j) (y := h) (f := (j + h - I1) / 2) (m := I3 + c + I0 + I1 + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := I3 + c + I0 + j + h + w) (by omega) rfl
  have v3 := (entryCont_sh_Vop (p := 0) (x := h) (y := A) (f := (h + A - I3) / 2) (m := I3 + c + I0 + I1 + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (m' := h + A + c + I0 + I1 + w) rfl (by omega)
  have v0 := (entryCont_sh_Vop (p := h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := h + A + c + I0 + I1 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (m' := h + A + c + E + F + I1 + w) rfl (by omega)
  have v1 := (entryCont_sh_Vop (p := h + A + c + E + F) (x := D) (y := G) (f := (D + G - I1) / 2)
    (m := h + A + c + E + F + I1 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (m' := h + A + c + E + F + D + G + w) rfl (by omega)
  refine ((((((((v1.mul v0).mul v3).mul w1).mul w0).mul w3).mul k3).mul k2).mul k1).congr fun θ => ?_
  simp only [net15jLower, aHalf_sq]

theorem entryCont_net15jCutBot4 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) (w : ℕ) :
    EntryCont w
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutBot4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, h0t, h3t, h1b, h0b, h3b⟩ := hT
  set K := J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} with hK
  have hM := entryCont_net15jCutMid4 J I θ₀ hd hJ hI h2b h2t w
  have hL := (entryCont_net15jLower J I θ₀ hd hJ hI h3b h0b h1b h3t h0t h1t w).sh (J {0, 2, 4})
  have cu := entryCont_nestCup (l := 0) (c := w) (Nat.zero_le _) θ₀ (J {0, 2, 4})
  have ca := entryCont_nestCap' (l := 0) (m := K + w) (Nat.zero_le _) θ₀ (J {0, 2, 4})
  refine (hM.mul ((ca.mul (hL.cast_counts (by omega) (by omega))).mul (cu.cast_counts rfl (by omega)))).congr
    fun θ => ?_
  rw [net15jCutBot4_eq]

end cont

end Lightlike.TV
