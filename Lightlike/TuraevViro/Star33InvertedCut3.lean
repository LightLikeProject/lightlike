import Lightlike.TuraevViro.Star33InvertedCut

/-!
# The inverted cut word of `3̂`

The cut word of the tetrahedron `3̂` with its crossings inverted, `net15jCut3RQ (a²) a⁻¹`, for the gluing along a
tetrahedron between two 4-simplices of opposite orientation. It is a word from its lower legs to its upper legs
(`isTLWord_net15jCut3RQ`) with continuous entries in the angle (`entryCont_net15jCut3RQ_inv`), and the gluing at `3̂`
at the root of unity holds for it (`closedVal_net15jCut3_glue_root_inv`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section word

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The inverted cut word of `3̂` is a word** from its lower legs to its upper legs, for any crossing
coefficient. -/
theorem isTLWord_net15jCut3RQ (q : kˣ) (x : k) (hT : Net15jAdmissible J I) :
    IsTLWord q (J {0, 1, 4} + J {1, 2, 4}) (J {0, 1, 2} + J {0, 2, 4}) (net15jCut3RQ q x J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15jCut3RQ
  dsimp only
  have g21 : IsTLWord q (c + i) (c + 2 * h + i) (nestCup q (0) (h)) :=
    (isTLWord_nestCup q (m := c + i) (by omega) (h)).cast_counts rfl (by omega)
  have g20 : IsTLWord q (c + 2 * h + i) (2 * A + c + 2 * h + i) (nestCup q (h) (A)) :=
    (isTLWord_nestCup q (m := c + 2 * h + i) (by omega) (A)).cast_counts rfl (by omega)
  have g19 : IsTLWord q (2 * A + c + 2 * h + i) (2 * A + 2 * G + c + 2 * h + i) (nestCup q (h + 2 * A) (G)) :=
    (isTLWord_nestCup q (m := 2 * A + c + 2 * h + i) (by omega) (G)).cast_counts rfl (by omega)
  have g18 : IsTLWord q (2 * A + 2 * G + c + 2 * h + i) (2 * A + 2 * B + 2 * G + c + 2 * h + i) (nestCup q (h + A) (B)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * G + c + 2 * h + i) (by omega) (B)).cast_counts rfl (by omega)
  have g17 : IsTLWord q (2 * A + 2 * B + 2 * G + c + 2 * h + i) (2 * A + 2 * B + 2 * D + 2 * G + c + 2 * h + i) (nestCup q (h + A + B) (D)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * B + 2 * G + c + 2 * h + i) (by omega) (D)).cast_counts rfl (by omega)
  have g16 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G + c + 2 * h + i) (A + 2 * B + 2 * D + G + I4 + c + 2 * h + i) (sh (h + A + 2 * B + 2 * D) (Wop q (A) (G) ((A + G - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := h + A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g15 : IsTLWord q (A + 2 * B + 2 * D + G + I4 + c + 2 * h + i) (A + B + D + G + I2 + I4 + c + 2 * h + i) (sh (h + A) (Wop q (B) (D) ((B + D - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := h + A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4 + c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g14 : IsTLWord q (A + B + D + G + I2 + I4 + c + 2 * h + i) (A + 2 * B + D + E + G + I2 + c + 2 * h + i) (sh (h + A + I2 + D + B) (Vop q (B) (E) ((B + E - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4 + c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g13 : IsTLWord q (A + 2 * B + D + E + G + I2 + c + 2 * h + i) (A + 2 * B + D + E + F + G + 2 * c + 2 * h + i) (sh (h + A) (Vop q (c) (F) ((c + F - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g12 : IsTLWord q (A + 2 * B + D + E + F + G + 2 * c + 2 * h + i) (A + D + E + F + G + 2 * c + 2 * h + i) (nestCap q (h + A + c + F + D) (B)) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + 2 * c + 2 * h + i) (by omega) (B)).cast_counts (by omega) rfl
  have g11 : IsTLWord q (A + D + E + F + G + 2 * c + 2 * h + i) (A + D + E + F + G + 2 * c + 2 * h + i) (bundleX x (modelE q) (h + A + c + F) (D) (E)) :=
    isTLWord_bundleX_coef q x (m := A + D + E + F + G + 2 * c + 2 * h + i) (by omega)
  have g10 : IsTLWord q (A + D + E + F + G + 2 * c + 2 * h + i) (A + D + E + F + G + 2 * c + 2 * h + i) (bundleX x (modelE q) (h + A + c) (F) (E)) :=
    isTLWord_bundleX_coef q x (m := A + D + E + F + G + 2 * c + 2 * h + i) (by omega)
  have g9 : IsTLWord q (A + D + E + F + G + 2 * c + 2 * h + i) (A + E + F + I1 + 2 * c + 2 * h + i) (sh (h + A + c + E + F) (Wop q (D) (G) ((D + G - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := h + A + c + E + F) (x := D) (y := G) (f := ((D + G - I1) / 2)) (m := A + E + F + I1 + 2 * c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g8 : IsTLWord q (A + E + F + I1 + 2 * c + 2 * h + i) (A + I0 + I1 + 2 * c + 2 * h + i) (sh (h + A + c) (Wop q (E) (F) ((E + F - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + I0 + I1 + 2 * c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g7 : IsTLWord q (A + I0 + I1 + 2 * c + 2 * h + i) (A + I0 + 2 * c + 3 * h + i + j) (sh ((h + A) + c + I0) (Vop q (j) (h) ((j + h - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := (h + A) + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := A + I0 + I1 + 2 * c + 2 * h + i) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g6 : IsTLWord q (A + I0 + 2 * c + 3 * h + i + j) (A + 2 * c + 3 * h + 2 * i + 2 * j) (sh ((h + A) + c) (Vop q (i) (j) ((i + j - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := (h + A) + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := A + I0 + 2 * c + 3 * h + i + j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g5 : IsTLWord q (A + 2 * c + 3 * h + 2 * i + 2 * j) (A + 4 * c + 3 * h + 4 * i + 2 * j) (nestCup q (h + A) (i + c)) :=
    (isTLWord_nestCup q (m := A + 2 * c + 3 * h + 2 * i + 2 * j) (by omega) (i + c)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (A + 4 * c + 3 * h + 4 * i + 2 * j) (A + 4 * c + h + 4 * i + 2 * j) (nestCap q ((h + A) + (i + c) + 2 * i + 2 * j + 2 * c) (h)) :=
    (isTLWord_nestCap q (m := A + 4 * c + h + 4 * i + 2 * j) (by omega) (h)).cast_counts (by omega) rfl
  have g3 : IsTLWord q (A + 4 * c + h + 4 * i + 2 * j) (A + 2 * c + h + 4 * i + 2 * j) (nestCap q ((h + A) + (i + c) + i) (c)) :=
    (isTLWord_nestCap q (m := A + 2 * c + h + 4 * i + 2 * j) (by omega) (c)).cast_counts (by omega) rfl
  have g2 : IsTLWord q (A + 2 * c + h + 4 * i + 2 * j) (A + 2 * c + h + 4 * i) (nestCap q ((h + A) + (i + c) + 2 * i) (j)) :=
    (isTLWord_nestCap q (m := A + 2 * c + h + 4 * i) (by omega) (j)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (A + 2 * c + h + 4 * i) (A + 2 * c + h + 2 * i) (nestCap q ((h + A) + (i + c)) (i)) :=
    (isTLWord_nestCap q (m := A + 2 * c + h + 2 * i) (by omega) (i)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (A + 2 * c + h + 2 * i) (A + h) (nestCap q (h + A) (i + c)) :=
    (isTLWord_nestCap q (m := A + h) (by omega) (i + c)).cast_counts (by omega) rfl
  exact (((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21)

end word

section contword

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- **Continuity in the angle of the inverted cut word of `3̂`**: crossings with the coefficient `a⁻¹`. -/
theorem entryCont_net15jCut3RQ_inv (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 1, 4} + J {1, 2, 4} + w) (J {0, 1, 2} + J {0, 2, 4} + w)
      (fun θ => (net15jCut3RQ (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g11 := entryCont_bundleX_inv (N := A + D + E + F + G + 2 * c + 2 * h + i + w) θ₀ (h + A + c + F) (D) (E) (by omega)
  have g10 := entryCont_bundleX_inv (N := A + D + E + F + G + 2 * c + 2 * h + i + w) θ₀ (h + A + c) (F) (E) (by omega)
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
  simp only [net15jCut3RQ]
  rfl

end contword

/-- **Gluing along the tetrahedron `3̂` at the root of unity, against the inverted cut word** of a second colouring
`(J', I')` whose lower and upper legs have the strand counts of the host's slot. -/
theorem closedVal_net15jCut3_glue_root_inv {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {0, 1, 4}) (hc : 1 ≤ J {0, 2, 4})
    (hd' : 1 ≤ J {0, 1, 2}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (hn : J' {0, 1, 4} + J' {1, 2, 4} = J {1, 2, 4} + J {0, 1, 4})
    (hm : J' {0, 1, 2} + J' {0, 2, 4} = J {0, 2, 4} + J {0, 1, 2}) :
    closedVal (net15jCut3 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) *
      net15jCut3RQ (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) J' I' * Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter
          (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
          (kapRec (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2})
              (net15jCut3RQ (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) J' I') i *
            closedVal (net15jCut3 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j *
              Wop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ'' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hI'' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  exact closedVal_net15jCut3_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd'
    (X := fun θ => net15jCut3RQ (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) J' I')
    (fun θ => (isTLWord_net15jCut3RQ J' I' (qE θ) _ hT').cast_counts hn hm)
    (fun w => (entryCont_net15jCut3RQ_inv J' I' θ₀ w hd hJ'' hI'' hT').cast_counts (by rw [hn]) (by rw [hm]))

end Lightlike.TV
