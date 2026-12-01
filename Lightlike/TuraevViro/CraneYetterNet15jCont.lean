import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.CraneYetterNet15jMarkov

/-!
# Continuity in the angle of the 15j network opened at a level pair

At `a = e^{iθ/2}` (`aHalf`), the family `θ ↦ net15j₅Open (aHalf θ) J I` has continuous entries on the windows `n + w`,
`n = f₀₁₂ + I 1`, for every `w` (`entryCont_net15j₅Open`), when all colours are at most `N` and the quantum integers
`Δ_j(θ₀)` with `j < N` do not vanish. The windows `n` and `2n` are the hypotheses of the gluing at the root of unity
(`closedVal_Qab_root`). The proof runs through the same strand counts as the word derivations
(`isTLWord_net15j₅Top`, `isTLWord_net15j₅Bot`), with `w` extra strands on the right.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- The costate above the slice. -/
theorem entryCont_net15j₅Top (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    EntryCont (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + I 1 + w) (0 + w)
      (fun θ => (net15j₅Top (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h1t; obtain ⟨_, _, _, _⟩ := h2t; obtain ⟨_, _, _, _⟩ := h4t
  have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hD := hJ {0, 3, 4}; have hG := hJ {0, 2, 3}
  have hI1 := hI 1; have hI2 := hI 2; have hI4 := hI 4
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  set I1 := I 1; set I2 := I 2; set I4 := I 4
  have v4 := (entryCont_sh_Vop (p := A + I2 + B) (x := G) (y := A) (f := (A + G - I4) / 2)
    (m := A + I2 + B + I4 + I1 + w) θ₀ (by omega) (by omega) (by omega) hG hA (by omega) hd).cast_counts rfl
    (show _ = A + I2 + B + G + A + I1 + w by omega)
  have x1 := entryCont_bundleX (N := A + I2 + B + G + A + I1 + w) θ₀ (A + I2 + B + G) A I1 (by omega)
  have v1 := (entryCont_sh_Vop (p := A + I2 + B + G) (x := G) (y := D) (f := (D + G - I1) / 2)
    (m := A + I2 + B + G + A + I1 + w) θ₀ (by omega) (by omega) (by omega) hG hD (by omega) hd).cast_counts rfl
    (show _ = A + I2 + B + G + G + D + A + w by omega)
  have c23 := (entryCont_nestCap' (l := A + I2 + B) (m := A + I2 + B + D + A + w) (by omega) θ₀ G).cast_counts
    (show _ = A + I2 + B + G + G + D + A + w by omega) rfl
  have v2 := (entryCont_sh_Vop (p := A) (x := D) (y := B) (f := (B + D - I2) / 2) (m := A + I2 + B + D + A + w) θ₀
    (by omega) (by omega) (by omega) hD hB (by omega) hd).cast_counts rfl (show _ = A + D + B + B + D + A + w by omega)
  have c2 := (entryCont_nestCap' (l := A + D) (m := A + D + D + A + w) (by omega) θ₀ B).cast_counts
    (show _ = A + D + B + B + D + A + w by omega) rfl
  have c1 := (entryCont_nestCap' (l := A) (m := A + A + w) (by omega) θ₀ D).cast_counts
    (show _ = A + D + D + A + w by omega) rfl
  have c0 := (entryCont_nestCap' (l := 0) (m := 0 + w) (by omega) θ₀ A).cast_counts (show _ = A + A + w by omega) rfl
  refine (((((((c0.mul c1).mul c2).mul v2).mul c23).mul v1).mul x1).mul v4).congr fun θ => ?_
  simp only [net15j₅Top, bandCross, aHalf_sq]
  rfl

/-- The upper part of the state. -/
theorem entryCont_net15j₅BotU (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + w) (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + w)
      (fun θ => (net15j₅BotU (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h3t; obtain ⟨_, _, _, _⟩ := h0t; obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h4b
  have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hC := hJ {0, 1, 4}; have hE := hJ {1, 2, 3}
  have hF := hJ {1, 3, 4}; have hh := hJ {0, 2, 4}
  have hI0 := hI 0; have hI2 := hI 2; have hI3 := hI 3; have hI4 := hI 4
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set C := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set h := J {0, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have v3 := (entryCont_sh_Vop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + C + I0 + w) θ₀
    (by omega) (by omega) (by omega) hh hA (by omega) hd).cast_counts rfl (show _ = 2 * h + A + C + I0 + w by omega)
  have v0 := (entryCont_sh_Vop (p := 2 * h + A + C) (x := F) (y := E) (f := (E + F - I0) / 2)
    (m := 2 * h + A + C + I0 + w) θ₀ (by omega) (by omega) (by omega) hF hE (by omega) hd).cast_counts rfl
    (show _ = 2 * h + A + C + F + E + w by omega)
  have c24 := (entryCont_nestCap' (l := 0) (m := A + C + F + E + w) (by omega) θ₀ h).cast_counts
    (show _ = 2 * h + A + C + F + E + w by omega) rfl
  have u13 := (entryCont_nestCup (l := A + C + F) (c := A + C + F + E + w) (by omega) θ₀ B)
  have w2 := (entryCont_sh_Wop (p := A) (x := C) (y := F) (f := (C + F - I2) / 2) (m := A + I2 + 2 * B + E + w) θ₀
    (by omega) (by omega) (by omega) hC hF (by omega) hd).cast_counts
    (show _ = A + C + F + E + w + 2 * B by omega) rfl
  have w4 := (entryCont_sh_Wop (p := A + I2 + B) (x := B) (y := E) (f := (B + E - I4) / 2) (m := A + I2 + B + I4 + w)
    θ₀ (by omega) (by omega) (by omega) hB hE (by omega) hd).cast_counts (show _ = A + I2 + 2 * B + E + w by omega) rfl
  refine (((((w4.mul w2).mul u13).mul c24).mul v0).mul v3).congr fun θ => ?_
  simp only [net15j₅BotU, aHalf_sq]
  rfl

/-- The lower part of the state. -/
theorem entryCont_net15j₅BotL (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0)) :
    EntryCont (0 + w) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + J {2, 3, 4} + J {0, 2, 4} + w)
      (fun θ => (net15j₅BotL (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h3b; obtain ⟨_, _, _, _⟩ := h0b
  have hC := hJ {0, 1, 4}; have hh := hJ {0, 2, 4}; have hi := hJ {1, 2, 4}; have hj := hJ {2, 3, 4}
  have hI0 := hI 0; have hI3 := hI 3
  set C := J {0, 1, 4}; set h := J {0, 2, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I3 := I 3
  have k0 := (entryCont_nestCup (l := 0) (c := 0 + w) (by omega) θ₀ h).cast_counts rfl (show _ = 2 * h + w by omega)
  have k1 := (entryCont_nestCup (l := h) (c := 2 * h + w) (by omega) θ₀ i).cast_counts rfl
    (show _ = 2 * h + 2 * i + w by omega)
  have k2 := (entryCont_nestCup (l := h + 2 * i) (c := 2 * h + 2 * i + w) (by omega) θ₀ j).cast_counts rfl
    (show _ = 2 * h + 2 * i + 2 * j + w by omega)
  have k3 := (entryCont_nestCup (l := h + i) (c := 2 * h + 2 * i + 2 * j + w) (by omega) θ₀ C).cast_counts rfl
    (show _ = 2 * h + 2 * i + 2 * j + 2 * C + w by omega)
  have w3 := (entryCont_sh_Wop (p := h) (x := i) (y := C) (f := (i + C - I3) / 2) (m := h + I3 + C + i + 2 * j + h + w)
    θ₀ (by omega) (by omega) (by omega) hi hC (by omega) hd).cast_counts (show _ = 2 * h + 2 * i + 2 * j + 2 * C + w by omega) rfl
  have w0 := (entryCont_sh_Wop (p := h + I3 + C) (x := i) (y := j) (f := (i + j - I0) / 2)
    (m := h + I3 + C + I0 + j + h + w) θ₀ (by omega) (by omega) (by omega) hi hj (by omega) hd).cast_counts
    (show _ = h + I3 + C + i + 2 * j + h + w by omega) rfl
  refine (((((w0.mul w3).mul k3).mul k2).mul k1).mul k0).congr fun θ => ?_
  simp only [net15j₅BotL, aHalf_sq]
  rfl

/-- The state below the slice. -/
theorem entryCont_net15j₅Bot (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    EntryCont (0 + w) (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + I 1 + w)
      (fun θ => (net15j₅Bot (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hU := entryCont_net15j₅BotU J I θ₀ (I 1 + w) hd hJ hI h3t h0t h2b h4b
  have hL := entryCont_net15j₅BotL J I θ₀ w hd hJ hI h3b h0b
  obtain ⟨_, _, _, _⟩ := h1b
  have hW := entryCont_sh_Wop (p := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (x := J {2, 3, 4}) (y := J {0, 2, 4})
    (f := (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2) (m := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (I 1 + w)) θ₀
    (by omega) (by omega) (by omega) (hJ _) (hJ _) (by have := hI 1; omega) hd
  refine ((hU.cast_counts rfl (by omega)).mul ((hW.cast_counts (by omega) rfl).mul hL)).congr fun θ => ?_
  rw [net15j₅Bot_eq, mul_assoc]; simp only [aHalf_sq]

/-- The rotated state. -/
theorem entryCont_rot_net15j₅Bot (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    EntryCont (0 + w) (I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1) + w)
      (fun θ => (rot (qE θ) (J {0, 1, 2}) (net15j₅Bot (aHalf θ) J I) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hB := (entryCont_net15j₅Bot J I θ₀ (J {0, 1, 2} + w) hd hJ hI h3b h0b h1b h3t h0t h2b h4b).sh (J {0, 1, 2})
  have k1 := entryCont_nestCup (l := 0) (c := 0 + w) (by omega) θ₀ (J {0, 1, 2})
  have k3 := entryCont_nestCap' (l := 0) (m := I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1) + w) (by omega) θ₀
    (J {0, 1, 2})
  exact (k3.mul (hB.cast_counts (by omega) (by omega))).mul k1

/-- The rotated costate. -/
theorem entryCont_net15j₅TopR (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    EntryCont (I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1) + w) (0 + w)
      (fun θ => (net15j₅TopR (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hT := (entryCont_net15j₅Top J I θ₀ (J {0, 1, 2} + w) hd hJ hI h1t h2t h4t).sh (J {0, 1, 2})
  have k1 := entryCont_nestCup (l := 0) (c := I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1) + w) (by omega) θ₀
    (J {0, 1, 2})
  have k3 := entryCont_nestCap' (l := 0) (m := 0 + w) (by omega) θ₀ (J {0, 1, 2})
  refine ((k3.mul (hT.cast_counts (by omega) (by omega))).mul k1).congr fun θ => ?_
  simp only [net15j₅TopR, aHalf_sq]

/-- **The opened 15j network has continuous entries** on the windows `n + w`, `n = f₀₁₂ + I 1`. -/
theorem entryCont_net15j₅Open (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    EntryCont (J {0, 1, 2} + I 1 + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (net15j₅Open (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set s' := I 2 + J {0, 1, 3} + I 4
  set n := J {0, 1, 2} + I 1
  have r := entryCont_rot_net15j₅Bot J I θ₀ (n + w) hd hJ hI h3b h0b h1b h3t h0t h2b h4b
  have t := entryCont_net15j₅TopR J I θ₀ (n + w) hd hJ hI h1t h2t h4t
  have c := entryCont_nestCap' (l := s') (m := s' + w) (by omega) θ₀ n
  have u := entryCont_nestCup (l := s') (c := s' + w) (by omega) θ₀ n
  have t' : EntryCont (s' + w + 2 * n) (n + w)
      (fun θ => (net15j₅TopR (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := t.cast_counts (by omega) (by omega)
  have r' : EntryCont (n + w) (s' + w + 2 * n)
      (fun θ => (rot (qE θ) (J {0, 1, 2}) (net15j₅Bot (aHalf θ) J I) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    r.cast_counts (by omega) (by omega)
  refine (((t'.mul u).mul c).mul r').congr fun θ => ?_
  simp only [net15j₅Open, aHalf_sq]
  rfl

end cont

end Lightlike.TV
