import Mathlib
import Lightlike.TuraevViro.BandSlotRoot
import Lightlike.TuraevViro.Star33Cut
import Lightlike.TuraevViro.Star33CutWords
import Lightlike.TuraevViro.WordContinuity

/-!
# The fusion identity at the lower legs of the dumbbell of `1̂`, at the root of unity

The network cut at its dumbbell of `1̂` (`net15jCut1`) carries the operator in the cut on the last band
`(234, 024)` of the state below it (`net15jCutBot1`). So, at `q = e^{±iπ/r}` and for a continuous family of words
`Z` from the lower legs to the upper legs, the projector pair of the lower legs fuses in place
(`closedVal_net15jCut1_Qab_root`): `⟨Cut1(Z · Q(a, b))⟩ = Σ_i κ_i⁻¹ ⟨Cut1(Z · V_i W_i)⟩` with
`(a, b) = (234, 024)`, the sum over the channels `i` with `a + b - i ≤ r - 2`. This is the hypothesis `hab` of the
gluing at `1̂`, in its form at the root of unity (`closedVal_band_Qab_root`). The upper legs `(034, 023)` are the last
band of the state `sh_s Z · net15jCutBot1`, so their projector pair fuses in place the same way
(`closedVal_net15jCut1_Qcd_root`, the hypothesis `hcd`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section words

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state below the dumbbell of `1̂` is a word. -/
theorem isTLWord_net15jCutBot1 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (0) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4})) (net15jCutBot1 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15jCutBot1
  have g5 : IsTLWord q (0) (2 * h) (nestCup q (0) (h)) :=
    (isTLWord_nestCup q (m := 0) (by omega) (h)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (2 * h) (2 * h + 2 * i) (nestCup q (h) (i)) :=
    (isTLWord_nestCup q (m := 2 * h) (by omega) (i)).cast_counts rfl (by omega)
  have g3 : IsTLWord q (2 * h + 2 * i) (2 * h + 2 * i + 2 * j) (nestCup q (h + 2 * i) (j)) :=
    (isTLWord_nestCup q (m := 2 * h + 2 * i) (by omega) (j)).cast_counts rfl (by omega)
  have g2 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * c + 2 * h + 2 * i + 2 * j) (nestCup q (h + i) (c)) :=
    (isTLWord_nestCup q (m := 2 * h + 2 * i + 2 * j) (by omega) (c)).cast_counts rfl (by omega)
  have g1 : IsTLWord q (2 * c + 2 * h + 2 * i + 2 * j) (I3 + c + 2 * h + i + 2 * j) (sh (h) (Wop q (i) (c) ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := h) (x := i) (y := c) (f := ((i + c - I3) / 2)) (m := I3 + c + 2 * h + i + 2 * j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (I3 + c + 2 * h + i + 2 * j) (I0 + I3 + c + 2 * h + j) (sh (h + I3 + c) (Wop q (i) (j) ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := h + I3 + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := I0 + I3 + c + 2 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).cast_counts (by omega) (by omega)

/-- The costate above the dumbbell of `1̂` is a word. -/
theorem isTLWord_net15jCutTop1 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3})) (0) (net15jCutTop1 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15jCutTop1
  simp only [bandCross]
  have g13 : IsTLWord q (D + G + I0 + I3 + c + h) (A + D + G + I0 + c + 2 * h) (sh (h) (Vop q (h) (A) ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := D + G + I0 + I3 + c + h) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g12 : IsTLWord q (A + D + G + I0 + c + 2 * h) (A + D + E + F + G + c + 2 * h) (sh (2 * h + A + c) (Vop q (E) (F) ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + D + G + I0 + c + 2 * h) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g11 : IsTLWord q (A + D + E + F + G + c + 2 * h) (A + D + E + F + G + c) (nestCap q (0) (h)) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + c) (by omega) (h)).cast_counts (by omega) rfl
  have g10 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c) (E) (F)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have g9 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c + F) (E) (D)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have g8 : IsTLWord q (A + D + E + F + G + c) (A + 2 * B + D + E + F + G + c) (nestCup q (A + c + F + D) (B)) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c) (by omega) (B)).cast_counts rfl (by omega)
  have g7 : IsTLWord q (A + 2 * B + D + E + F + G + c) (A + 2 * B + D + E + G + I2) (sh (A) (Wop q (c) (F) ((c + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g6 : IsTLWord q (A + 2 * B + D + E + G + I2) (A + B + D + G + I2 + I4) (sh (A + I2 + D + B) (Wop q (B) (E) ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g5 : IsTLWord q (A + B + D + G + I2 + I4) (A + 2 * B + 2 * D + G + I4) (sh (A) (Vop q (B) (D) ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (A + 2 * B + 2 * D + G + I4) (2 * A + 2 * B + 2 * D + 2 * G) (sh (A + 2 * B + 2 * D) (Vop q (A) (G) ((A + G - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g3 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (2 * A + 2 * B + 2 * G) (nestCap q (A + B) (D)) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * B + 2 * G) (by omega) (D)).cast_counts (by omega) rfl
  have g2 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * G) (nestCap q (A) (B)) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * G) (by omega) (B)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (2 * A + 2 * G) (2 * A) (nestCap q (2 * A) (G)) :=
    (isTLWord_nestCap q (m := 2 * A) (by omega) (G)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (2 * A) (0) (nestCap q (0) (A)) :=
    (isTLWord_nestCap q (m := 0) (by omega) (A)).cast_counts (by omega) rfl
  exact (((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).cast_counts (by omega) (by omega)

end words

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- Continuity in the angle of the state below the dumbbell of `1̂`. -/
theorem entryCont_net15jCutBot1 (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (0 + w) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => (net15jCutBot1 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have hh := hJ {0, 2, 4}; have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hc := hJ {0, 1, 4}
  have hD := hJ {0, 3, 4}; have hE := hJ {1, 2, 3}; have hF := hJ {1, 3, 4}; have hG := hJ {0, 2, 3}
  have hi := hJ {1, 2, 4}; have hj := hJ {2, 3, 4}
  have hI0 := hI 0; have hI1 := hI 1; have hI2 := hI 2; have hI3 := hI 3; have hI4 := hI 4
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have g5 := (entryCont_nestCup (l := 0) (c := w) (by omega) θ₀ (h)).cast_counts rfl
      (show _ = 2 * h + w by omega)
  have g4 := (entryCont_nestCup (l := h) (c := 2 * h + w) (by omega) θ₀ (i)).cast_counts rfl
      (show _ = 2 * h + 2 * i + w by omega)
  have g3 := (entryCont_nestCup (l := h + 2 * i) (c := 2 * h + 2 * i + w) (by omega) θ₀ (j)).cast_counts rfl
      (show _ = 2 * h + 2 * i + 2 * j + w by omega)
  have g2 := (entryCont_nestCup (l := h + i) (c := 2 * h + 2 * i + 2 * j + w) (by omega) θ₀ (c)).cast_counts rfl
      (show _ = 2 * c + 2 * h + 2 * i + 2 * j + w by omega)
  have g1 := (entryCont_sh_Wop (p := h) (x := i) (y := c) (f := ((i + c - I3) / 2)) (m := I3 + c + 2 * h + i + 2 * j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * c + 2 * h + 2 * i + 2 * j + w by omega) rfl
  have g0 := (entryCont_sh_Wop (p := h + I3 + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := I0 + I3 + c + 2 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = I3 + c + 2 * h + i + 2 * j + w by omega) rfl
  refine ((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCutBot1, aHalf_sq]
  rfl

/-- Continuity in the angle of the costate above the dumbbell of `1̂`. -/
theorem entryCont_net15jCutTop1 (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w) (0 + w)
      (fun θ => (net15jCutTop1 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have hh := hJ {0, 2, 4}; have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hc := hJ {0, 1, 4}
  have hD := hJ {0, 3, 4}; have hE := hJ {1, 2, 3}; have hF := hJ {1, 3, 4}; have hG := hJ {0, 2, 3}
  have hi := hJ {1, 2, 4}; have hj := hJ {2, 3, 4}
  have hI0 := hI 0; have hI1 := hI 1; have hI2 := hI 2; have hI3 := hI 3; have hI4 := hI 4
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have g13 := (entryCont_sh_Vop (p := h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := D + G + I0 + I3 + c + h + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + D + G + I0 + c + 2 * h + w by omega)
  have g12 := (entryCont_sh_Vop (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + D + G + I0 + c + 2 * h + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + D + E + F + G + c + 2 * h + w by omega)
  have g11 := (entryCont_nestCap' (l := 0) (m := A + D + E + F + G + c + w) (by omega) θ₀ (h)).cast_counts
      (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g10 := entryCont_bundleX (N := A + D + E + F + G + c + w) θ₀ (A + c) (E) (F) (by omega)
  have g9 := entryCont_bundleX (N := A + D + E + F + G + c + w) θ₀ (A + c + F) (E) (D) (by omega)
  have g8 := (entryCont_nestCup (l := A + c + F + D) (c := A + D + E + F + G + c + w) (by omega) θ₀ (B)).cast_counts rfl
      (show _ = A + 2 * B + D + E + F + G + c + w by omega)
  have g7 := (entryCont_sh_Wop (p := A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + 2 * B + D + E + F + G + c + w by omega) rfl
  have g6 := (entryCont_sh_Wop (p := A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + 2 * B + D + E + G + I2 + w by omega) rfl
  have g5 := (entryCont_sh_Vop (p := A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + 2 * D + G + I4 + w by omega)
  have g4 := (entryCont_sh_Vop (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega)
  have g3 := (entryCont_nestCap' (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ (D)).cast_counts
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g2 := (entryCont_nestCap' (l := A) (m := 2 * A + 2 * G + w) (by omega) θ₀ (B)).cast_counts
      (show _ = 2 * A + 2 * B + 2 * G + w by omega) rfl
  have g1 := (entryCont_nestCap' (l := 2 * A) (m := 2 * A + w) (by omega) θ₀ (G)).cast_counts
      (show _ = 2 * A + 2 * G + w by omega) rfl
  have g0 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ (A)).cast_counts
      (show _ = 2 * A + w by omega) rfl
  refine ((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCutTop1, bandCross, aHalf_sq]
  rfl

end cont

/-- **The projector pair of the lower legs of `1̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut1_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {2, 3, 4}) (hb : 1 ≤ J {0, 2, 4})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Z θ₀ * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ * closedVal (net15jCut1 (aHalf θ₀) J I
          (Z θ₀ * (Vop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i))) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hTw : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCutTop1 (aHalf θ) J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (Z θ)) := fun θ => by
    have h1 := isTLWord_net15jCutTop1 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact h1.mul (((hZ θ).sh _).cast_counts (by omega) (by omega))
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}))
      (net15jCutBot1 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot1 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => net15jCutTop1 (aHalf θ) J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (Z θ)) θ₀ := fun w =>
    ((entryCont_net15jCutTop1 J I θ₀ w hd hJ' hI' hT).cast_counts rfl (zero_add w)).mul
      (((hZc w).sh _).cast_counts (by omega) (by omega))
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => (net15jCutBot1 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_net15jCutBot1 J I θ₀ w hd hJ' hI' hT).cast_counts (zero_add w) rfl
  have key := closedVal_band_Qab_root hθ₀ hr ha hb (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut1, sh_mul, mul_assoc]
  exact key

/-- **The projector pair of the upper legs of `1̂` fuses in place at the root of unity**: the hypothesis `hcd` of the
gluing at `1̂`, for a continuous family of words `Z` from the lower legs to the upper legs. -/
theorem closedVal_net15jCut1_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (hc : 1 ≤ J {0, 3, 4}) (hd' : 1 ≤ J {0, 2, 3})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * Z θ₀)) =
      ∑ i ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun i => J {0, 3, 4} + J {0, 2, 3} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) i)⁻¹ * closedVal (net15jCut1 (aHalf θ₀) J I
          ((Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) i * Wop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) i) * Z θ₀)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hTw : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3})) 0
      (net15jCutTop1 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutTop1 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}))
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (Z θ) * net15jCutBot1 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot1 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact (((hZ θ).sh _).cast_counts (by omega) (by omega)).mul h1
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => (net15jCutTop1 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_net15jCutTop1 J I θ₀ w hd hJ' hI' hT).cast_counts rfl (zero_add w)
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (Z θ) * net15jCutBot1 (aHalf θ) J I) θ₀ := fun w =>
    (((hZc w).sh _).cast_counts (by omega) (by omega)).mul
      ((entryCont_net15jCutBot1 J I θ₀ w hd hJ' hI' hT).cast_counts (zero_add w) rfl)
  have key := closedVal_band_Qab_root hθ₀ hr hc hd' (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut1, sh_mul, mul_assoc]
  exact key

end Lightlike.TV
