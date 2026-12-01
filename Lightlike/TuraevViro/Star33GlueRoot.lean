import Mathlib
import Lightlike.TuraevViro.Star33Cut1Root
import Lightlike.TuraevViro.Star33Cut3Root

/-!
# Gluing along a tetrahedron by the 4-band cut, at the root of unity

`cut_of_fusion_fun` is the 4-band cut against any function that is homogeneous under scalars, with the fusion identity
asked only where the proof uses it: at `Z = Q(c, d) X` for the lower legs and at `Z = X V_i W_i` for the upper legs. The
projector of a common channel is absorbed by its vertex through its idempotence alone, so only the quantum integers below
the channel sizes enter. At `q = e^{±iπ/r}` the two fusion identities are the slot forms in place
(`closedVal_net15jCut1_Qab_root` / `_Qcd_root`, `closedVal_net15jCut3_Qab_root` / `_Qcd_root`), which gives the gluing at
`1̂` and at `3̂` for a continuous family of words `X` that meets the channels by Schur (`hS`, a hypothesis here):
`closedVal_net15jCut1_glue_root`, `closedVal_net15jCut3_glue_root`. The cut words of the second network are continuous
in the angle (`entryCont_net15jCut3R`, `entryCont_net15jCut1R`, `entryCont_net15jCut1RH`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section generic

variable {k : Type*} [Field k]

/-- **The 4-band cut against a homogeneous function**, from the two fusion identities where they are used. -/
theorem cut_of_fusion_fun (q : kˣ) (a b c d : ℕ) (Pab Pcd : Finset ℕ)
    (hdV : ∀ j ∈ Pcd, ∀ t, t < c + d - 2 * j → chebD (loopVal q) t ≠ 0)
    (f : Module.End k (ModelSpace k) → k) (hf : ∀ (z : k) (Y : Module.End k (ModelSpace k)), f (z • Y) = z * f Y)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hab : f (Qab q c d * X * Qab q a b) =
      ∑ i ∈ Pab, (kapRec q a b i)⁻¹ * f (Qab q c d * X * (Vop q a b i * Wop q a b i)))
    (hcd : ∀ i ∈ Pab, f (Qab q c d * (X * (Vop q a b i * Wop q a b i))) =
      ∑ j ∈ Pcd, (kapRec q c d j)⁻¹ * f (Vop q c d j * Wop q c d j * (X * (Vop q a b i * Wop q a b i))))
    (hS : ∀ i ∈ Pab, ∀ j ∈ Pcd,
      Wop q c d j * X * Vop q a b i = if a + b - 2 * i = c + d - 2 * j then x i • jwAt q 0 (a + b - 2 * i) else 0) :
    f (Qab q c d * X * Qab q a b) = ∑ i ∈ Pab, ∑ j ∈ Pcd,
      if a + b - 2 * i = c + d - 2 * j then
        (kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i * f (Vop q c d j * Wop q a b i) else 0 := by
  have hf0 : f 0 = 0 := by
    have := hf 0 0
    rwa [zero_smul, zero_mul] at this
  rw [hab]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show Qab q c d * X * (Vop q a b i * Wop q a b i) = Qab q c d * (X * (Vop q a b i * Wop q a b i)) by
    simp only [mul_assoc], hcd i hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show Vop q c d j * Wop q c d j * (X * (Vop q a b i * Wop q a b i)) =
    Vop q c d j * (Wop q c d j * X * Vop q a b i) * Wop q a b i by simp only [mul_assoc], hS i hi j hj]
  split_ifs with h
  · have hV : Vop q c d j * jwAt q 0 (c + d - 2 * j) = Vop q c d j := by
      unfold Vop; rw [mul_assoc, jwAt_idem q le_rfl (hdV j hj)]
    rw [h, mul_smul_comm, smul_mul_assoc, hV, hf]
    ring
  · simp [hf0]

/-- A channel is a word on its legs. -/
theorem isTLWord_Vop_mul_Wop (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b) :
    IsTLWord q (a + b) (a + b) (Vop q a b i * Wop q a b i : Module.End k (ModelSpace k)) := by
  have hV := isTLWord_sh_Vop (k := k) q (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  have hW := isTLWord_sh_Wop (k := k) q (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hV
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hW
  exact hV.mul hW

end generic

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- Continuity in the angle of the cut word of `3̂`. -/
theorem entryCont_net15jCut3R (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 1, 4} + J {1, 2, 4} + w) (J {0, 1, 2} + J {0, 2, 4} + w)
      (fun θ => (net15jCut3R (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g21 := (entryCont_nestCup (l := 0) (c := c + i + w) (by omega) θ₀ (h)).cast_counts rfl
      (show _ = c + 2 * h + i + w by omega)
  have g20 := (entryCont_nestCup (l := h) (c := c + 2 * h + i + w) (by omega) θ₀ (A)).cast_counts rfl
      (show _ = 2 * A + c + 2 * h + i + w by omega)
  have g19 := (entryCont_nestCup (l := h + 2 * A) (c := 2 * A + c + 2 * h + i + w) (by omega) θ₀ (G)).cast_counts rfl
      (show _ = 2 * A + 2 * G + c + 2 * h + i + w by omega)
  have g18 := (entryCont_nestCup (l := h + A) (c := 2 * A + 2 * G + c + 2 * h + i + w) (by omega) θ₀ (B)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * G + c + 2 * h + i + w by omega)
  have g17 := (entryCont_nestCup (l := h + A + B) (c := 2 * A + 2 * B + 2 * G + c + 2 * h + i + w) (by omega) θ₀ (D)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + c + 2 * h + i + w by omega)
  have g16 := (entryCont_sh_Wop (p := h + A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + c + 2 * h + i + w by omega) rfl
  have g15 := (entryCont_sh_Wop (p := h + A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4 + c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + 2 * B + 2 * D + G + I4 + c + 2 * h + i + w by omega) rfl
  have g14 := (entryCont_sh_Vop (p := h + A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4 + c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + G + I2 + c + 2 * h + i + w by omega)
  have g13 := (entryCont_sh_Vop (p := h + A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + F + G + 2 * c + 2 * h + i + w by omega)
  have g12 := (entryCont_nestCap' (l := h + A + c + F + D) (m := A + D + E + F + G + 2 * c + 2 * h + i + w) (by omega) θ₀ (B)).cast_counts
      (show _ = A + 2 * B + D + E + F + G + 2 * c + 2 * h + i + w by omega) rfl
  have g11 := entryCont_bundleX (N := A + D + E + F + G + 2 * c + 2 * h + i + w) θ₀ (h + A + c + F) (D) (E) (by omega)
  have g10 := entryCont_bundleX (N := A + D + E + F + G + 2 * c + 2 * h + i + w) θ₀ (h + A + c) (F) (E) (by omega)
  have g9 := (entryCont_sh_Wop (p := h + A + c + E + F) (x := D) (y := G) (f := ((D + G - I1) / 2)) (m := A + E + F + I1 + 2 * c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + D + E + F + G + 2 * c + 2 * h + i + w by omega) rfl
  have g8 := (entryCont_sh_Wop (p := h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + I0 + I1 + 2 * c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + E + F + I1 + 2 * c + 2 * h + i + w by omega) rfl
  have g7 := (entryCont_sh_Vop (p := (h + A) + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := A + I0 + I1 + 2 * c + 2 * h + i + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + I0 + 2 * c + 3 * h + i + j + w by omega)
  have g6 := (entryCont_sh_Vop (p := (h + A) + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := A + I0 + 2 * c + 3 * h + i + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * c + 3 * h + 2 * i + 2 * j + w by omega)
  have g5 := (entryCont_nestCup (l := h + A) (c := A + 2 * c + 3 * h + 2 * i + 2 * j + w) (by omega) θ₀ (i + c)).cast_counts rfl
      (show _ = A + 4 * c + 3 * h + 4 * i + 2 * j + w by omega)
  have g4 := (entryCont_nestCap' (l := (h + A) + (i + c) + 2 * i + 2 * j + 2 * c) (m := A + 4 * c + h + 4 * i + 2 * j + w) (by omega) θ₀ (h)).cast_counts
      (show _ = A + 4 * c + 3 * h + 4 * i + 2 * j + w by omega) rfl
  have g3 := (entryCont_nestCap' (l := (h + A) + (i + c) + i) (m := A + 2 * c + h + 4 * i + 2 * j + w) (by omega) θ₀ (c)).cast_counts
      (show _ = A + 4 * c + h + 4 * i + 2 * j + w by omega) rfl
  have g2 := (entryCont_nestCap' (l := (h + A) + (i + c) + 2 * i) (m := A + 2 * c + h + 4 * i + w) (by omega) θ₀ (j)).cast_counts
      (show _ = A + 2 * c + h + 4 * i + 2 * j + w by omega) rfl
  have g1 := (entryCont_nestCap' (l := (h + A) + (i + c)) (m := A + 2 * c + h + 2 * i + w) (by omega) θ₀ (i)).cast_counts
      (show _ = A + 2 * c + h + 4 * i + w by omega) rfl
  have g0 := (entryCont_nestCap' (l := h + A) (m := A + h + w) (by omega) θ₀ (i + c)).cast_counts
      (show _ = A + 2 * c + h + 2 * i + w by omega) rfl
  refine ((((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCut3R, bandCross, aHalf_sq]
  rfl

/-- Continuity in the angle of the cut word of `1̂`. -/
theorem entryCont_net15jCut1R (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + J {2, 3, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jCut1R (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g21 := (entryCont_nestCup (l := j + h) (c := h + j + w) (by omega) θ₀ (A)).cast_counts rfl
      (show _ = 2 * A + h + j + w by omega)
  have g20 := (entryCont_nestCup (l := (j + h) + 2 * A) (c := 2 * A + h + j + w) (by omega) θ₀ (G)).cast_counts rfl
      (show _ = 2 * A + 2 * G + h + j + w by omega)
  have g19 := (entryCont_nestCup (l := (j + h) + A) (c := 2 * A + 2 * G + h + j + w) (by omega) θ₀ (B)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * G + h + j + w by omega)
  have g18 := (entryCont_nestCup (l := (j + h) + A + B) (c := 2 * A + 2 * B + 2 * G + h + j + w) (by omega) θ₀ (D)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + h + j + w by omega)
  have g17 := (entryCont_sh_Wop (p := (j + h) + A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + h + j + w by omega) rfl
  have g16 := (entryCont_sh_Wop (p := (j + h) + A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + 2 * B + 2 * D + G + I4 + h + j + w by omega) rfl
  have g15 := (entryCont_sh_Vop (p := (j + h) + A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + G + I2 + h + j + w by omega)
  have g14 := (entryCont_sh_Vop (p := (j + h) + A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + F + G + c + h + j + w by omega)
  have g13 := (entryCont_nestCap' (l := (j + h) + A + c + F + D) (m := A + D + E + F + G + c + h + j + w) (by omega) θ₀ (B)).cast_counts
      (show _ = A + 2 * B + D + E + F + G + c + h + j + w by omega) rfl
  have g12 := entryCont_bundleX (N := A + D + E + F + G + c + h + j + w) θ₀ ((j + h) + A + c + F) (D) (E) (by omega)
  have g11 := entryCont_bundleX (N := A + D + E + F + G + c + h + j + w) θ₀ ((j + h) + A + c) (F) (E) (by omega)
  have g10 := (entryCont_nestCup (l := j + h) (c := A + D + E + F + G + c + h + j + w) (by omega) θ₀ (h)).cast_counts rfl
      (show _ = A + D + E + F + G + c + 3 * h + j + w by omega)
  have g9 := (entryCont_sh_Wop (p := (j + h) + 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + D + G + I0 + c + 3 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + D + E + F + G + c + 3 * h + j + w by omega) rfl
  have g8 := (entryCont_sh_Wop (p := (j + h) + h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := D + G + I0 + I3 + c + 2 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + D + G + I0 + c + 3 * h + j + w by omega) rfl
  have g7 := (entryCont_nestCup (l := (j + h) + (h + I3 + c + I0)) (c := D + G + I0 + I3 + c + 2 * h + j + w) (by omega) θ₀ (j + h)).cast_counts rfl
      (show _ = D + G + I0 + I3 + c + 4 * h + 3 * j + w by omega)
  have g6 := (entryCont_sh_Vop (p := (j + h) + h + I3 + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := D + G + I0 + I3 + c + 4 * h + 3 * j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = D + G + I3 + c + 4 * h + i + 4 * j + w by omega)
  have g5 := (entryCont_sh_Vop (p := (j + h) + h) (x := i) (y := c) (f := ((i + c - I3) / 2)) (m := D + G + I3 + c + 4 * h + i + 4 * j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = D + G + 2 * c + 4 * h + 2 * i + 4 * j + w by omega)
  have g4 := (entryCont_nestCap' (l := (j + h) + h + i) (m := D + G + 4 * h + 2 * i + 4 * j + w) (by omega) θ₀ (c)).cast_counts
      (show _ = D + G + 2 * c + 4 * h + 2 * i + 4 * j + w by omega) rfl
  have g3 := (entryCont_nestCap' (l := (j + h) + h + 2 * i) (m := D + G + 4 * h + 2 * i + 2 * j + w) (by omega) θ₀ (j)).cast_counts
      (show _ = D + G + 4 * h + 2 * i + 4 * j + w by omega) rfl
  have g2 := (entryCont_nestCap' (l := (j + h) + h) (m := D + G + 4 * h + 2 * j + w) (by omega) θ₀ (i)).cast_counts
      (show _ = D + G + 4 * h + 2 * i + 2 * j + w by omega) rfl
  have g1 := (entryCont_nestCap' (l := j + h) (m := D + G + 2 * h + 2 * j + w) (by omega) θ₀ (h)).cast_counts
      (show _ = D + G + 4 * h + 2 * j + w by omega) rfl
  have g0 := (entryCont_nestCap' (l := 0) (m := D + G + w) (by omega) θ₀ (j + h)).cast_counts
      (show _ = D + G + 2 * h + 2 * j + w by omega) rfl
  refine ((((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCut1R, bandCross, aHalf_sq]
  rfl

/-- Continuity in the angle of the mirrored cut word of `1̂`. -/
theorem entryCont_net15jCut1RH (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + J {2, 3, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jCut1RH (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g21 := (entryCont_nestCup (l := 0) (c := h + j + w) (by omega) θ₀ (A)).cast_counts rfl
      (show _ = 2 * A + h + j + w by omega)
  have g20 := (entryCont_nestCup (l := 0) (c := 2 * A + h + j + w) (by omega) θ₀ (G)).cast_counts rfl
      (show _ = 2 * A + 2 * G + h + j + w by omega)
  have g19 := (entryCont_nestCup (l := A + 2 * G) (c := 2 * A + 2 * G + h + j + w) (by omega) θ₀ (B)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * G + h + j + w by omega)
  have g18 := (entryCont_nestCup (l := A + B + 2 * G) (c := 2 * A + 2 * B + 2 * G + h + j + w) (by omega) θ₀ (D)).cast_counts rfl
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + h + j + w by omega)
  have g17 := (entryCont_sh_Wop (p := G) (x := G) (y := A) (f := ((G + A - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * A + 2 * B + 2 * D + 2 * G + h + j + w by omega) rfl
  have g16 := (entryCont_sh_Wop (p := I4 + B + G + D) (x := D) (y := B) (f := ((D + B - I2) / 2)) (m := A + B + D + G + I2 + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + 2 * B + 2 * D + G + I4 + h + j + w by omega) rfl
  have g15 := (entryCont_sh_Vop (p := G) (x := E) (y := B) (f := ((E + B - I4) / 2)) (m := A + B + D + G + I2 + I4 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + G + I2 + h + j + w by omega)
  have g14 := (entryCont_sh_Vop (p := 2 * B + G + D + E) (x := F) (y := c) (f := ((F + c - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + D + E + F + G + c + h + j + w by omega)
  have g13 := (entryCont_nestCap' (l := G + E) (m := A + D + E + F + G + c + h + j + w) (by omega) θ₀ (B)).cast_counts
      (show _ = A + 2 * B + D + E + F + G + c + h + j + w by omega) rfl
  have g12 := entryCont_bundleX (N := A + D + E + F + G + c + h + j + w) θ₀ (G) (E) (D) (by omega)
  have g11 := entryCont_bundleX (N := A + D + E + F + G + c + h + j + w) θ₀ (G + D) (E) (F) (by omega)
  have g10 := (entryCont_nestCup (l := A + c + G + D + E + F) (c := A + D + E + F + G + c + h + j + w) (by omega) θ₀ (h)).cast_counts rfl
      (show _ = A + D + E + F + G + c + 3 * h + j + w by omega)
  have g9 := (entryCont_sh_Wop (p := G + D) (x := F) (y := E) (f := ((F + E - I0) / 2)) (m := A + D + G + I0 + c + 3 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + D + E + F + G + c + 3 * h + j + w by omega) rfl
  have g8 := (entryCont_sh_Wop (p := I0 + c + G + D) (x := A) (y := h) (f := ((A + h - I3) / 2)) (m := D + G + I0 + I3 + c + 2 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + D + G + I0 + c + 3 * h + j + w by omega) rfl
  have g7 := (entryCont_nestCup (l := G + D) (c := D + G + I0 + I3 + c + 2 * h + j + w) (by omega) θ₀ (h + j)).cast_counts rfl
      (show _ = D + G + I0 + I3 + c + 4 * h + 3 * j + w by omega)
  have g6 := (entryCont_sh_Vop (p := G + 2 * h + D + 2 * j) (x := j) (y := i) (f := ((j + i - I0) / 2)) (m := D + G + I0 + I3 + c + 4 * h + 3 * j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = D + G + I3 + c + 4 * h + i + 4 * j + w by omega)
  have g5 := (entryCont_sh_Vop (p := c + G + 2 * h + D + i + 3 * j) (x := c) (y := i) (f := ((c + i - I3) / 2)) (m := D + G + I3 + c + 4 * h + i + 4 * j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = D + G + 2 * c + 4 * h + 2 * i + 4 * j + w by omega)
  have g4 := (entryCont_nestCap' (l := G + 2 * h + D + i + 3 * j) (m := D + G + 4 * h + 2 * i + 4 * j + w) (by omega) θ₀ (c)).cast_counts
      (show _ = D + G + 2 * c + 4 * h + 2 * i + 4 * j + w by omega) rfl
  have g3 := (entryCont_nestCap' (l := G + 2 * h + D + j) (m := D + G + 4 * h + 2 * i + 2 * j + w) (by omega) θ₀ (j)).cast_counts
      (show _ = D + G + 4 * h + 2 * i + 4 * j + w by omega) rfl
  have g2 := (entryCont_nestCap' (l := G + 2 * h + D + j) (m := D + G + 4 * h + 2 * j + w) (by omega) θ₀ (i)).cast_counts
      (show _ = D + G + 4 * h + 2 * i + 2 * j + w by omega) rfl
  have g1 := (entryCont_nestCap' (l := G + h + D + j) (m := D + G + 2 * h + 2 * j + w) (by omega) θ₀ (h)).cast_counts
      (show _ = D + G + 4 * h + 2 * j + w by omega) rfl
  have g0 := (entryCont_nestCap' (l := G + D) (m := D + G + w) (by omega) θ₀ (h + j)).cast_counts
      (show _ = D + G + 2 * h + 2 * j + w by omega) rfl
  refine ((((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCut1RH, bandCross, aHalf_sq]
  rfl

/-- Continuity in the angle of a channel. -/
theorem entryCont_Vop_mul_Wop {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b) (ha : a ≤ N) (hb : b ≤ N)
    (he : a + b - 2 * i ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (w : ℕ) :
    EntryCont (a + b + w) (a + b + w)
      (fun θ => (Vop (qE θ) a b i * Wop (qE θ) a b i : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hV := entryCont_sh_Vop (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i + w) θ₀ hia hib (by omega)
    ha hb he hd
  have hW := entryCont_sh_Wop (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i + w) θ₀ hia hib (by omega)
    ha hb he hd
  refine ((hV.mul hW).cast_counts (by omega) (by omega)).congr fun θ => ?_
  rw [sh_zero_left, sh_zero_left]

end cont

/-- **Gluing along the tetrahedron `1̂` at the root of unity**: for `q = e^{±iπ/r}` and a continuous family of
words `X` from the lower legs `(a, b)` to the upper legs `(c, d)` of `1̂` that meets the channels by Schur (`hS`), the
network with `Q(c, d) X Q(a, b)` in its dumbbell of `1̂` is the sum over the common channels `i, j` with
`a + b - i ≤ r - 2` and `c + d - j ≤ r - 2` of `κ_j⁻¹ κ_i⁻¹ x_i` times the network with `V_j(c, d) W_i(a, b)` there. -/
theorem closedVal_net15jCut1_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {2, 3, 4}) (hb : 1 ≤ J {0, 2, 4}) (hc : 1 ≤ J {0, 3, 4}) (hd' : 1 ≤ J {0, 2, 3})
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2), ∀ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
      Wop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * X θ₀ * Vop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i =
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then x i • jwAt (qE θ₀) 0 (J {2, 3, 4} + J {0, 2, 4} - 2 * i) else 0) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * X θ₀ * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2), ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ * x i *
            closedVal (net15jCut1 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJa := hJ {2, 3, 4}; have hJb := hJ {0, 2, 4}; have hJc := hJ {0, 3, 4}; have hJd := hJ {0, 2, 3}
  have hQc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => Qab (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := J {0, 3, 4} + J {0, 2, 3} + w) (by omega) θ₀
      (fun j hj => hd j (by have := max_le hJc hJd; omega))).mul (hXc w)
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_ (fun Y => closedVal (net15jCut1 (aHalf θ₀) J I Y)) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t (by omega)
  · intro z Y
    simp only [net15jCut1, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jCut1_Qab_root hθ₀ hr J I hJ hI hT ha hb (Z := fun θ => Qab (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)) hQc
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    exact closedVal_net15jCut1_Qcd_root hθ₀ hr J I hJ hI hT hc hd'
      (Z := fun θ => X θ * (Vop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w))

/-- **Gluing along the tetrahedron `3̂` at the root of unity**: for `q = e^{±iπ/r}` and a continuous family of
words `X` from the lower legs `(a, b)` to the upper legs `(c, d)` of `3̂` that meets the channels by Schur (`hS`), the
network with `Q(c, d) X Q(a, b)` in its dumbbell of `3̂` is the sum over the common channels `i, j` with
`a + b - i ≤ r - 2` and `c + d - j ≤ r - 2` of `κ_j⁻¹ κ_i⁻¹ x_i` times the network with `V_j(c, d) W_i(a, b)` there. -/
theorem closedVal_net15jCut3_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {0, 1, 4}) (hc : 1 ≤ J {0, 2, 4}) (hd' : 1 ≤ J {0, 1, 2})
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2), ∀ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
      Wop (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j * X θ₀ * Vop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i =
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then x i • jwAt (qE θ₀) 0 (J {1, 2, 4} + J {0, 1, 4} - 2 * i) else 0) :
    closedVal (net15jCut3 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) * X θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2), ∑ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
          (kapRec (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ * x i *
            closedVal (net15jCut3 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJa := hJ {1, 2, 4}; have hJb := hJ {0, 1, 4}; have hJc := hJ {0, 2, 4}; have hJd := hJ {0, 1, 2}
  have hQc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w)
      (fun θ => Qab (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := J {0, 2, 4} + J {0, 1, 2} + w) (by omega) θ₀
      (fun j hj => hd j (by have := max_le hJc hJd; omega))).mul (hXc w)
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_ (fun Y => closedVal (net15jCut3 (aHalf θ₀) J I Y)) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t (by omega)
  · intro z Y
    simp only [net15jCut3, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jCut3_Qab_root hθ₀ hr J I hJ hI hT ha hb (Z := fun θ => Qab (qE θ) (J {0, 2, 4}) (J {0, 1, 2}) * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)) (by
        have hdh : ∀ j, j < J {0, 2, 4} → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hd j (by omega)
        rw [← mul_assoc]
        congr 1
        unfold Qab
        rw [← mul_assoc, jwAt_idem (qE θ₀) le_rfl hdh]) hQc
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {0, 1, 4}); omega
    have hib : i ≤ J {0, 1, 4} := by have := min_le_right (J {1, 2, 4}) (J {0, 1, 4}); omega
    exact closedVal_net15jCut3_Qcd_root hθ₀ hr J I hJ hI hT hc hd'
      (Z := fun θ => X θ * (Vop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i * Wop (qE θ) (J {1, 2, 4}) (J {0, 1, 4}) i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w))

end Lightlike.TV
