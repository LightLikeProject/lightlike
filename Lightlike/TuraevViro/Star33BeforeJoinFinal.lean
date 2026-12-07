import Lightlike.TuraevViro.Star33BeforeJoinVanish

/-!
# The sum before the 3-3 move around `012` is the joined word, with no condition on the colouring

`star33Before_join_of_face` needed, for every colour `e` of `0123` admissible with `(123, 013)`, some colour `w` of
`012` admitting the glued host. Here that hypothesis is discharged: when no such `w` exists, every colour `w`
admissible with `(g, e)` has no colour of a slot (`star33BeforeAdm_colB1`), and the channel `e` of the joined word
vanishes (`closedVal_star33DumbW_channel_eq_zero`): the vertices `W(123, 134; I0)` are put back on the band `e`
(`star33Dumb_I0_vertex_off`), the bundle `(g, e)` is fused into its channels `w` (`closedVal_star33Dumb_Qab_off`), and
each channel vanishes at the root of unity for want of a slot colour (`closedVal_star33Dumb_slotless_off`).

These three steps used the full admissibility of the glued host, slot triads included, only through the words of
the host cut at `0̂, 1̂` and of the guests cut at `1̂`, which do not read the slot colours. They are restated on the
triads away from the slots: `Net15jAdmOff1` (guest, the two triads of the tetrahedron `1` replaced by the trivial
triad `(0, 0, 0)`) and `Net15jAdmOff01` (host, also those of `0`), so the proofs of the words carry over verbatim.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The triads of the 15j network away from the tetrahedron `1` (a guest cut at its slot `1̂`); the two triads of `1`
are replaced by the trivial triad, keeping the positions of `Net15jAdmissible`. -/
def Net15jAdmOff1 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧
  IsTriad 0 0 0 ∧ IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧
  IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧ IsTriad 0 0 0 ∧
  IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧ IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)

/-- The triads of the 15j network away from the tetrahedra `0` and `1` (a host cut at its slots `0̂, 1̂`), in the
positions of `Net15jAdmissible`. -/
def Net15jAdmOff01 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧
  IsTriad 0 0 0 ∧ IsTriad 0 0 0 ∧
  IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧ IsTriad 0 0 0 ∧
  IsTriad 0 0 0 ∧ IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)

section

variable {r : ℕ}

/-- A host colouring admissible away from its tetrahedra `3̂, 4̂` gives, reversed, the triads away from `0, 1`, with
any colours there. -/
theorem net15jAdmOff01_of_off34 {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdmOff34 r J I) (y z : ℕ) :
    Net15jAdmOff01 (revJ J) (Function.update (Function.update (revI I) 0 y) 1 z) := by
  obtain ⟨q0b, q1b, q0t, q1t, q2b, q2t⟩ := h
  have r2 : Fin.rev (2 : Fin 5) = 2 := rfl
  have r3 : Fin.rev (3 : Fin 5) = 1 := rfl
  have r4 : Fin.rev (4 : Fin 5) = 0 := rfl
  simp (config := {decide := true}) only [Net15jAdmOff01, revJ, revI, map_rev_124, map_rev_014,
    map_rev_024, map_rev_012, map_rev_123, map_rev_134, map_rev_034, map_rev_023, map_rev_013, Function.update_apply,
    ↓reduceIte, r2, r3, r4]
  unfold qAdm Lightlike.Pentagon.Tri at *
  unfold IsTriad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A guest colouring admissible away from its tetrahedron `3̂` gives, reversed, the triads away from `1`, with any
colour there. -/
theorem net15jAdmOff1_of_off3 {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdmOff3 r J I) (z : ℕ) :
    Net15jAdmOff1 (revJ J) (Function.update (revI I) 1 z) := by
  obtain ⟨q0b, q1b, q0t, q1t, q2b, q2t, q4b, q4t⟩ := h
  have r0 : Fin.rev (0 : Fin 5) = 4 := rfl
  have r2 : Fin.rev (2 : Fin 5) = 2 := rfl
  have r3 : Fin.rev (3 : Fin 5) = 1 := rfl
  have r4 : Fin.rev (4 : Fin 5) = 0 := rfl
  simp (config := {decide := true}) only [Net15jAdmOff1, revJ, revI, map_rev_124, map_rev_014, map_rev_234,
    map_rev_024, map_rev_012, map_rev_123, map_rev_134, map_rev_034, map_rev_023, map_rev_013, Function.update_apply,
    ↓reduceIte, r0, r2, r3, r4]
  unfold qAdm Lightlike.Pentagon.Tri at *
  unfold IsTriad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The colouring `c₁` of the star admits the glued host away from its two slots `0125` and `0124`. -/
def star33BeforeAdmOff (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Prop :=
  Net15jQAdmOff34 r (locCol v01245 c₁) (locTet v01245 c₁) ∧ Net15jQAdmOff3 r (locCol v01235 c₁) (locTet v01235 c₁) ∧
    Net15jQAdmOff3 r (locCol v01234 c₁) (locTet v01234 c₁)

end

section

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part above the cap of `024` is a word. -/
theorem isTLWord_net15jCutTop3Up_off (hT : Net15jAdmOff01 J I) :
    IsTLWord (a ^ 2) (J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) (J {0, 1, 2}) (net15jCutTop3Up a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jCutTop3Up
  simp only [bandCross]
  have g9 : IsTLWord q (D + E + F + G + c) (D + E + F + G + c) (bundleX (a : k) (eA a) (c) (E) (F)) :=
    isTLWord_bundleX (m := D + E + F + G + c) a (by omega)
  have g8 : IsTLWord q (D + E + F + G + c) (D + E + F + G + c) (bundleX (a : k) (eA a) (c + F) (E) (D)) :=
    isTLWord_bundleX (m := D + E + F + G + c) a (by omega)
  have g7 : IsTLWord q (D + E + F + G + c) (2 * B + D + E + F + G + c) (nestCup q (c + F + D) (B)) :=
    (isTLWord_nestCup q (m := D + E + F + G + c) (by omega) (B)).cast_counts rfl (by omega)
  have g6 : IsTLWord q (2 * B + D + E + F + G + c) (2 * B + D + E + G + I2) (sh (0) (Wop q (c) (F) ((c + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := 0) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := 2 * B + D + E + G + I2) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g5 : IsTLWord q (2 * B + D + E + G + I2) (B + D + G + I2 + I4) (sh (I2 + D + B) (Wop q (B) (E) ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := B + D + G + I2 + I4) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g4 : IsTLWord q (B + D + G + I2 + I4) (2 * B + 2 * D + G + I4) (sh (0) (Vop q (B) (D) ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := 0) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := B + D + G + I2 + I4) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g3 : IsTLWord q (2 * B + 2 * D + G + I4) (A + 2 * B + 2 * D + 2 * G) (sh (2 * B + 2 * D) (Vop q (A) (G) ((A + G - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := 2 * B + 2 * D + G + I4) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g2 : IsTLWord q (A + 2 * B + 2 * D + 2 * G) (A + 2 * B + 2 * G) (nestCap q (B) (D)) :=
    (isTLWord_nestCap q (m := A + 2 * B + 2 * G) (by omega) (D)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (A + 2 * B + 2 * G) (A + 2 * G) (nestCap q (0) (B)) :=
    (isTLWord_nestCap q (m := A + 2 * G) (by omega) (B)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (A + 2 * G) (A) (nestCap q (A) (G)) :=
    (isTLWord_nestCap q (m := A) (by omega) (G)).cast_counts (by omega) rfl
  exact (((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).cast_counts (by omega) (by omega)

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- Continuity in the angle of the part above the cap of `024`. -/
theorem entryCont_net15jCutTop3Up_off (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmOff01 J I) :
    EntryCont (J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w) (J {0, 1, 2} + w)
      (fun θ => (net15jCutTop3Up (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g9 := entryCont_bundleX (N := D + E + F + G + c + w) θ₀ (c) (E) (F) (by omega)
  have g8 := entryCont_bundleX (N := D + E + F + G + c + w) θ₀ (c + F) (E) (D) (by omega)
  have g7 := (entryCont_nestCup (l := c + F + D) (c := D + E + F + G + c + w) (by omega) θ₀ (B)).cast_counts rfl
      (show _ = 2 * B + D + E + F + G + c + w by omega)
  have g6 := (entryCont_sh_Wop (p := 0) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := 2 * B + D + E + G + I2 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * B + D + E + F + G + c + w by omega) rfl
  have g5 := (entryCont_sh_Wop (p := I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := B + D + G + I2 + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = 2 * B + D + E + G + I2 + w by omega) rfl
  have g4 := (entryCont_sh_Vop (p := 0) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := B + D + G + I2 + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = 2 * B + 2 * D + G + I4 + w by omega)
  have g3 := (entryCont_sh_Vop (p := 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := 2 * B + 2 * D + G + I4 + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + 2 * B + 2 * D + 2 * G + w by omega)
  have g2 := (entryCont_nestCap' (l := B) (m := A + 2 * B + 2 * G + w) (by omega) θ₀ (D)).cast_counts
      (show _ = A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g1 := (entryCont_nestCap' (l := 0) (m := A + 2 * G + w) (by omega) θ₀ (B)).cast_counts
      (show _ = A + 2 * B + 2 * G + w by omega) rfl
  have g0 := (entryCont_nestCap' (l := A) (m := A + w) (by omega) θ₀ (G)).cast_counts
      (show _ = A + 2 * G + w by omega) rfl
  refine ((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCutTop3Up, bandCross, aHalf_sq]
  rfl

end

section

variable {k : Type*} [Field k]
variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The top of the host cut at `0̂` and `1̂` is a costate on `024 + I3 + 014 + 123 + 134 + 034 + 023` strands. -/
theorem isTLWord_net15jCutTop01_off (hT : Net15jAdmOff01 J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) 0
      (net15jCutTop01 a J I : Module.End k (ModelSpace k)) := by
  have hU := isTLWord_net15jCutTop3Up_off (k := k) a J I hT
  obtain ⟨_, _, _, _, _, _, t3, _, _, _⟩ := hT
  obtain ⟨_, _, _⟩ := t3.arms
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set D := J {0, 3, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set G := J {0, 2, 3}; set I3 := I 3
  unfold net15jCutTop01
  have v3 : IsTLWord q (h + I3 + c + E + F + D + G) (h + h + A + c + E + F + D + G)
      (sh h (Vop q h A ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + c + E + F + D + G)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c2 : IsTLWord q (h + h + A + c + E + F + D + G) (A + c + E + F + D + G) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + c + E + F + D + G) (by omega) h).cast_counts (by omega) rfl
  have u : IsTLWord q (A + c + E + F + D + G) (2 * A) (sh A (net15jCutTop3Up a J I)) :=
    (hU.sh A).cast_counts (by omega) (by omega)
  have c1 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) le_rfl A).cast_counts (by omega) rfl
  exact ((c1.mul u).mul c2).mul v3

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCutTop01_off (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmOff01 J I) (w : ℕ) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop01 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hU := entryCont_net15jCutTop3Up_off J I θ₀ w hd hJ hI hT
  obtain ⟨_, _, _, _, _, _, t3, _, _, _⟩ := hT
  obtain ⟨_, _, _⟩ := t3.arms
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set D := J {0, 3, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set G := J {0, 2, 3}; set I3 := I 3
  have v3 := entryCont_sh_Vop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + c + E + F + D + G + w)
    (N := N) θ₀ (by omega) (by omega) (by omega) (hJ _) (hJ _) (by have := hI 3; omega) hd
  have c2 := (entryCont_nestCap' (l := 0) (m := A + c + E + F + D + G + w) (by omega) θ₀ h).cast_counts
    (show _ = h + I3 + c + E + F + D + G + w + 2 * ((h + A - I3) / 2) by omega) rfl
  have u := (hU.sh A).cast_counts (show _ = A + c + E + F + D + G + w by omega) (show _ = 2 * A + w by omega)
  have c1 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ A).cast_counts (show _ = 2 * A + w by omega) rfl
  refine (((c1.mul u).mul c2).mul v3).congr fun θ => ?_
  simp only [net15jCutTop01, aHalf_sq]
  rfl

end

section

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

set_option maxHeartbeats 1000000 in
/-- The state `cut1RState0` creates its `024 + 124 + I0 + 034 + 023` strands at the left end. -/
theorem isCreation_cut1RState0_off (q : kˣ) (c : k) (hT : Net15jAdmOff1 J I) :
    IsCreation (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 J I q c : Module.End k (ModelSpace k)) := by
  intro Y
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have pU : ∀ {l i s : ℕ}, l ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCup q l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup q l i * Z) :=
    fun h Z => pass_cup _ h Y Z
  have pC : ∀ {l i s : ℕ}, l + 2 * i ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCap q l i * (sh s Y * Z) = sh (s - 2 * i) Y * (nestCap q l i * Z) :=
    fun h Z => pass_cap _ h Y Z
  have pV : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y - 2 * f) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Vop q x y f) * (sh s Y * Z) = sh (s + 2 * f) Y * (sh p (Vop q x y f) * Z) :=
    fun hx hy h Z => pass_Vop _ hx hy h Y Z
  have pW : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop q x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop q x y f) * Z) :=
    fun hx hy h Z => pass_Wop _ hx hy h Y Z
  have pX : ∀ {s₀ m n s : ℕ}, s₀ + m + n ≤ s → ∀ Z : Module.End k (ModelSpace k),
      bundleX c (modelE q) s₀ m n * (sh s Y * Z) = sh s Y * (bundleX c (modelE q) s₀ m n * Z) :=
    fun h Z => push_aux (bundleX_modelE_comm_sh q c Y _ h) Z
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [cut1RState0, cut1RStateBot, mul_assoc]
  generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = e1 at *
  generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = e2 at *
  generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = e3 at *
  generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = e4 at *
  generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = e6 at *
  generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = e7 at *
  generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = e10 at *
  simp (disch := omega) only [pU, pC, pV, pW, pX]
  simp only [mul_one]
  congr 2
  omega

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state `cut1RState0` is a word from `w` strands to `024 + 124 + I0 + 034 + 023 + w`. -/
theorem isTLWord_cut1RState0_off {k : Type*} [Field k] (q : kˣ) (x : k) (hT : Net15jAdmOff1 J I) (w : ℕ) :
    IsTLWord q w (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (cut1RState0 J I q x : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold cut1RState0 cut1RStateBot
  dsimp only
  have g1 := (isTLWord_nestCup q (l := 0) (m := w) (by omega) A).cast_counts rfl (show _ = 2 * A + w by omega)
  have g2 := (isTLWord_nestCup q (l := 2 * A) (m := 2 * A + w) (by omega) G).cast_counts rfl
    (show _ = 2 * A + 2 * G + w by omega)
  have g3 := (isTLWord_nestCup q (l := A) (m := 2 * A + 2 * G + w) (by omega) B).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * G + w by omega)
  have g4 := (isTLWord_nestCup q (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) D).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega)
  have g5 := (isTLWord_sh_Wop q (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := (A + G - I4) / 2)
    (m := A + 2 * B + 2 * D + G + I4 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g6 := (isTLWord_sh_Wop q (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + B + D + G + I2 + I4 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + 2 * B + 2 * D + G + I4 + w by omega) rfl
  have g7 := (isTLWord_sh_Vop q (p := A + I2 + D + B) (x := B) (y := E) (f := (B + E - I4) / 2)
    (m := A + B + D + G + I2 + I4 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = A + 2 * B + D + E + G + I2 + w by omega)
  have g8 := (isTLWord_sh_Vop q (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + 2 * B + D + E + G + I2 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = A + 2 * B + D + E + F + G + c + w by omega)
  have g9 := (isTLWord_nestCap q (l := A + c + F + D) (m := A + D + E + F + G + c + w) (by omega) B).cast_counts
    (show _ = A + 2 * B + D + E + F + G + c + w by omega) rfl
  have g10 := isTLWord_bundleX_coef q x (s := A + c + F) (m' := D) (n' := E) (m := A + D + E + F + G + c + w)
    (by omega)
  have g11 := isTLWord_bundleX_coef q x (s := A + c) (m' := F) (n' := E) (m := A + D + E + F + G + c + w)
    (by omega)
  have g12 := (isTLWord_nestCup q (l := 0) (m := A + D + E + F + G + c + w) (by omega) h).cast_counts rfl
    (show _ = A + D + E + F + G + c + 2 * h + w by omega)
  have g13 := (isTLWord_sh_Wop q (p := 2 * h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := A + D + G + c + 2 * h + I0 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g14 := (isTLWord_sh_Wop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + D + G + c + 2 * h + I0 + w by omega) rfl
  have g15 := (isTLWord_sh_Vop q (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = D + G + 2 * c + h + i + I0 + w by omega)
  have g16 := (isTLWord_nestCap q (l := h + i) (m := h + i + I0 + (D + G) + w) (by omega) c).cast_counts
    (show _ = D + G + 2 * c + h + i + I0 + w by omega) rfl
  exact (((((((((((((((g16.mul g15).mul g14).mul g13).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1)

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **Continuity in the angle of the state `cut1RState0`**, for a family of crossing coefficients whose bundle
crossings have continuous entries. -/
theorem entryCont_cut1RState0_off {N : ℕ} (θ₀ : ℝ) (cf : ℝ → ℂ)
    (hX : ∀ s m n M, s + m + n ≤ M → EntryCont M M (fun θ => bundleX (cf θ) (modelE (qE θ)) s m n) θ₀)
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hT : Net15jAdmOff1 J I) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => (cut1RState0 J I (qE θ) (cf θ) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have hh := hJ {0, 2, 4}; have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hc := hJ {0, 1, 4}
  have hD := hJ {0, 3, 4}; have hE := hJ {1, 2, 3}; have hF := hJ {1, 3, 4}; have hG := hJ {0, 2, 3}
  have hi := hJ {1, 2, 4}
  have hI0 := hI 0; have hI2 := hI 2; have hI3 := hI 3; have hI4 := hI 4
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have g1 := (entryCont_nestCup (l := 0) (c := w) (by omega) θ₀ A).cast_counts rfl (show _ = 2 * A + w by omega)
  have g2 := (entryCont_nestCup (l := 2 * A) (c := 2 * A + w) (by omega) θ₀ G).cast_counts rfl
    (show _ = 2 * A + 2 * G + w by omega)
  have g3 := (entryCont_nestCup (l := A) (c := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * G + w by omega)
  have g4 := (entryCont_nestCup (l := A + B) (c := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega)
  have g5 := (entryCont_sh_Wop (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := (A + G - I4) / 2)
    (m := A + 2 * B + 2 * D + G + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g6 := (entryCont_sh_Wop (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + 2 * B + 2 * D + G + I4 + w by omega) rfl
  have g7 := (entryCont_sh_Vop (p := A + I2 + D + B) (x := B) (y := E) (f := (B + E - I4) / 2)
    (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = A + 2 * B + D + E + G + I2 + w by omega)
  have g8 := (entryCont_sh_Vop (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + 2 * B + D + E + G + I2 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = A + 2 * B + D + E + F + G + c + w by omega)
  have g9 := (entryCont_nestCap' (l := A + c + F + D) (m := A + D + E + F + G + c + w) (by omega) θ₀ B).cast_counts
    (show _ = A + 2 * B + D + E + F + G + c + w by omega) rfl
  have g10 := hX (A + c + F) D E (A + D + E + F + G + c + w) (by omega)
  have g11 := hX (A + c) F E (A + D + E + F + G + c + w) (by omega)
  have g12 := (entryCont_nestCup (l := 0) (c := A + D + E + F + G + c + w) (by omega) θ₀ h).cast_counts rfl
    (show _ = A + D + E + F + G + c + 2 * h + w by omega)
  have g13 := (entryCont_sh_Wop (p := 2 * h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := A + D + G + c + 2 * h + I0 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g14 := (entryCont_sh_Wop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + D + G + c + 2 * h + I0 + w by omega) rfl
  have g15 := (entryCont_sh_Vop (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = D + G + 2 * c + h + i + I0 + w by omega)
  have g16 := (entryCont_nestCap' (l := h + i) (m := h + i + I0 + (D + G) + w) (by omega) θ₀ c).cast_counts
    (show _ = D + G + 2 * c + h + i + I0 + w by omega) rfl
  refine (((((((((((((((g16.mul g15).mul g14).mul g13).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1).congr (fun θ => ?_)
  simp only [cut1RState0, cut1RStateBot, mul_assoc]
  rfl

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The costate `cut01DumbT` is a word from `024 + (g + e) + 034 + 023` strands to none. -/
theorem isTLWord_cut01DumbT_off (θ : ℝ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmOff01 J I) (hTC : Net15jAdmOff1 JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4}) :
    IsTLWord (qE θ) (J {0, 2, 4} + (JC {1, 2, 4} + IC 0) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  have hS := isTLWord_cut1RState0_off JC IC (qE θ) (aHalf θ : ℂ) hTC 0
  rw [e₁, e₃, e₄] at hS
  have hR := (hS.cast_counts rfl (add_zero _)).reflect
  rw [reflectOp_zero, mul_one] at hR
  have x1 := isTLWord_jwAt (qE θ) (s := 0) (n := hh) (m := hh + g + e) (by omega)
  have x2 := (hR.widen (hh + g + e)).cast_counts (zero_add _)
    (show _ = J {1, 3, 4} + J {1, 2, 3} + 2 * (e + g + hh) by omega)
  have x3 := isTLWord_nestCap (qE θ) (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3}) le_rfl
    (e + g + hh)
  have x4 := isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := J {1, 3, 4} + J {1, 2, 3})
    (by omega)
  have hX := (((x4.mul x3).mul x2).mul x1).widen t
  have hA := ((isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := t) le_rfl).sh U).widen 0
  have f3 := (((hA.cast_counts (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)
    (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)).mul hX).sh P0).cast_counts
    (show _ = P0 + hh + (g + e) + t by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by omega)
  have f4 := isTLWord_net15jCutTop01_off (k := ℂ) (aHalf θ) J I hT
  rw [aHalf_sq] at f4
  have f2 := ((isTLWord_host0E (k := ℂ) (aHalf θ) J I h3 (g + e + t)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + e) + t by omega) (show _ = P0 + hh + (g + e) + t by omega)
  rw [aHalf_sq] at f2
  have f1 := isTLWord_jwAt (qE θ) (s := 0) (n := J {0, 2, 4}) (m := J {0, 2, 4} + (g + e) + t) (by omega)
  have := (((f4.mul f3).mul f2).mul f1)
  unfold cut01DumbT
  simpa only [mul_assoc] using this

end

section

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **Continuity in the angle of the costate `cut01DumbT`**, on every window. -/
theorem entryCont_cut01DumbT_off (θ₀ : ℝ) {N : ℕ} (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmOff01 J I) (hTC : Net15jAdmOff1 JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hJC : ∀ s, JC s ≤ N) (hIC : ∀ m, IC m ≤ N) (w : ℕ) :
    EntryCont (J {0, 2, 4} + (JC {1, 2, 4} + IC 0) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) θ₀ := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  have b1 := hJ {0, 2, 4}; have b2 := hJ {1, 2, 4}; have b3 := hJ {1, 2, 3}; have b4 := hJ {1, 3, 4}
  have b5 := hJ {0, 3, 4}; have b6 := hJ {0, 2, 3}
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set M := J {1, 3, 4} + J {1, 2, 3}
  have x1 := entryCont_jwAt (n := hh + g + e + (t + w)) (s := 0) θ₀ hh (by omega) (fun j hj => hd j (by omega))
  have x2 := (entryCont_reflectOp _ (hh + g + e + (t + w)) θ₀).mul
    (entryCont_cut1RState0_off JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd hJC hIC hTC
      (hh + g + e + (t + w)))
  rw [e₁, e₃, e₄] at x2
  have x3 := entryCont_nestCap' (l := M) (m := M + (t + w)) (by omega) θ₀ (e + g + hh)
  have x4 := entryCont_sh_Qab θ₀ (u := 0) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := M + (t + w)) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have hX := (((x4.mul x3).cast_counts (show _ = hh + g + e + M + hh + g + e + (t + w) by omega) rfl).mul
    (x2.cast_counts rfl (show _ = hh + g + e + M + hh + g + e + (t + w) by omega))).mul x1
  have hA := entryCont_sh_Qab θ₀ (u := U) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := U + t + w) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have f3 := ((hA.mul (hX.cast_counts rfl (show _ = U + t + w by omega))).sh P0).cast_counts
    (show _ = P0 + hh + (g + e) + t + w by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w by omega)
  have f4 := entryCont_net15jCutTop01_off J I θ₀ hd hJ hI hT w
  have f2 := ((entryCont_host0E θ₀ J I h3 hd hJ hI (g + e + t + w)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + e) + t + w by omega) (show _ = P0 + hh + (g + e) + t + w by omega)
  have f1 := entryCont_jwAt (n := J {0, 2, 4} + (g + e) + t + w) (s := 0) θ₀ (J {0, 2, 4}) (by omega)
    (fun j hj => hd j (by omega))
  refine (((f4.mul f3).mul f2).mul f1).congr (fun θ => ?_)
  simp only [cut01DumbT, sh_zero_left, mul_assoc]
  rfl

end

section

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The vertex `W(123, 134; I0)` out of the state `cut1RState0`**: past the vertex of `3̂` of the bottom, the vertex
of `3̂` of the top and the cap of `014`, it sits on the strands after `024 + 124`, its output the band `I0`. -/
theorem cut1RState0_eq_W_off (q : kˣ) (c : k) (hT : Net15jAdmOff1 J I) :
    (cut1RState0 J I q c : Module.End k (ModelSpace k)) =
      sh (J {0, 2, 4} + J {1, 2, 4}) (Wop q (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
        cut1RState0W J I q c := by
  have t3 := hT.2.2.2.2.2.2.1
  have t3' := hT.2.2.2.2.2.2.2.2.2
  obtain ⟨a1, a2, a3⟩ := t3.arms
  obtain ⟨b1, b2, b3⟩ := t3'.arms
  unfold cut1RState0 cut1RStateBot cut1RState0W cut1RStateBotW
  simp only [mul_assoc]
  rw [pass_Wop q (p := J {0, 2, 4}) a2 a3 (by omega), pass_Vop q (p := J {0, 2, 4}) b2 b3 (by omega),
    pass_cap q (l := J {0, 2, 4} + J {1, 2, 4}) (by omega)]
  congr 2
  omega

end

section

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

set_option maxHeartbeats 4000000 in
/-- The state `cut1RState0W` creates its `024 + 124 + 123 + 134 + 034 + 023` strands at the left end. -/
theorem isCreation_cut1RState0W_off (q : kˣ) (c : k) (hT : Net15jAdmOff1 J I) :
    IsCreation (J {0, 2, 4} + J {1, 2, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0W J I q c : Module.End k (ModelSpace k)) := by
  intro Y
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have pU : ∀ {l i s : ℕ}, l ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCup q l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup q l i * Z) :=
    fun h Z => pass_cup _ h Y Z
  have pC : ∀ {l i s : ℕ}, l + 2 * i ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCap q l i * (sh s Y * Z) = sh (s - 2 * i) Y * (nestCap q l i * Z) :=
    fun h Z => pass_cap _ h Y Z
  have pV : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y - 2 * f) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Vop q x y f) * (sh s Y * Z) = sh (s + 2 * f) Y * (sh p (Vop q x y f) * Z) :=
    fun hx hy h Z => pass_Vop _ hx hy h Y Z
  have pW : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop q x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop q x y f) * Z) :=
    fun hx hy h Z => pass_Wop _ hx hy h Y Z
  have pX : ∀ {s₀ m n s : ℕ}, s₀ + m + n ≤ s → ∀ Z : Module.End k (ModelSpace k),
      bundleX c (modelE q) s₀ m n * (sh s Y * Z) = sh s Y * (bundleX c (modelE q) s₀ m n * Z) :=
    fun h Z => push_aux (bundleX_modelE_comm_sh q c Y _ h) Z
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [cut1RState0W, cut1RStateBotW, mul_assoc]
  generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = e1 at *
  generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = e2 at *
  generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = e3 at *
  generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = e4 at *
  generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = e6 at *
  generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = e7 at *
  generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = e10 at *
  simp (disch := omega) only [pU, pC, pV, pW, pX]
  simp only [mul_one]
  congr 2
  omega

end

section

variable {k : Type*} [Field k]

/-- **The mirrored vertex `W(123, 134; I0)` of the guest of the slot `0̂` turned onto the band `I0`**: in the slot,
the mirror of the vertex (`reflect_sh_Wop'`) under the rainbow is the vertex `V(123, 134; j)` on the input band `I0`
(`nestCap_Wop_eq_nestCap_Vop`, the one bend), which leaves the slot on the right past the mirrored state and the
projector on `124`. -/
theorem slot0_I0_vertex_off (q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ)
    (hTC : Net15jAdmOff1 JC IC) (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3})
    (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (hdx : ∀ j, j < JC {1, 2, 3} → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < JC {1, 3, 4} → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < IC 0 → chebD (loopVal q) j ≠ 0) :
    nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) *
        (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c) *
        jwAt q 0 (J {1, 2, 4}) =
      nestCap q (J {1, 3, 4} + J {1, 2, 3}) (JC {1, 3, 4} + JC {1, 2, 3} + (JC {1, 2, 4} + J {1, 2, 4})) *
        (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + JC {1, 2, 3} + JC {1, 3, 4} + (J {1, 3, 4} + J {1, 2, 3})) *
          cut1RState0W JC IC q c) *
        jwAt q 0 (J {1, 2, 4}) *
        sh (JC {1, 2, 4} + J {1, 2, 4})
          (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)) := by
  have t0 := hTC.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := t0.arms
  have hC := cut1RState0_eq_W_off JC IC q c hTC
  rw [e₁] at hC
  have hcr := isCreation_reflectOp (isCreation_cut1RState0W_off JC IC q c hTC)
    (sh (JC {1, 2, 4} + J {1, 2, 4}) (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)))
  have hjw := jwAt_comm_sh (k := k) q (u := 0) (n := J {1, 2, 4}) (s := JC {1, 2, 4} + J {1, 2, 4}) (by omega)
    (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2))
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set j := (x + y - e) / 2 with hj
  rw [e₁, e₃, e₄, sh_sh, show J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3}) + (g + J {1, 2, 4}) =
    J {1, 3, 4} + J {1, 2, 3} + y + x + 2 * (g + J {1, 2, 4}) by omega] at hcr
  have hW := reflect_sh_Wop' (k := k) q (n := J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}))
    (s := J {1, 2, 4} + g) (x := x) (y := y) (f := j) a2 a3 (by omega) hdx hdy (fun i hi => hde i (by omega))
  rw [show J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}) + 2 * j - (J {1, 2, 4} + g) - (x + y) =
      J {1, 3, 4} + J {1, 2, 3} by omega,
    show J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}) + 2 * j =
      J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3}) by omega] at hW
  have hT := nestCap_Wop_eq_nestCap_Vop (k := k) q (e := y) (g := x) (i := j) a3 a2
    (fun i hi => (lt_max_iff.mp hi).elim (hdx i) (hdy i)) (fun i hi => hde i (by omega))
    (J {1, 3, 4} + J {1, 2, 3}) (g + J {1, 2, 4})
  rw [show y + x - 2 * j + (g + J {1, 2, 4}) = e + g + J {1, 2, 4} by omega] at hT
  rw [hC, ← mul_assoc (reflectOp k _), hW]
  simp only [mul_assoc]
  have hcr' : ∀ Z : Module.End k (ModelSpace k),
      reflectOp k (J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3})) *
        (cut1RState0W JC IC q c * (sh (g + J {1, 2, 4}) (Vop q x y j) * Z)) =
      sh (J {1, 3, 4} + J {1, 2, 3} + y + x + 2 * (g + J {1, 2, 4})) (Vop q x y j) *
        (reflectOp k (J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3})) * (cut1RState0W JC IC q c * Z)) :=
    fun Z => by
      rw [← mul_assoc (cut1RState0W JC IC q c), ← mul_assoc (reflectOp k _), ← mul_assoc (reflectOp k _), hcr]
      simp only [mul_assoc]
  rw [← mul_assoc (nestCap q _ _) (sh _ (Wop _ _ _ _)), hT, hjw, hcr']
  simp only [mul_assoc]

end

section

variable {k : Type*} [Field k]

/-- **The vertices `W(123, 134; I0)` of both guests on the band `I0` of the dumbbell**: in the f-summed word
`cut01DumbT · sh_024 Q(g, e) · cut1RState0` (bundle `(g, e)` of the legs `124` and the bands `I0`), the vertex of the
guest `B` passes the vertex of `3̂` of its bottom, the vertex of `3̂` of its top and the cap of `014` to sit on the
band `e`; the mirrored vertex of the guest `C` is turned onto the band `e` (`slot0_I0_vertex_off`, one bend) and carried
down past the base of the host, its input absorbing the projector on `e` (`sh_Vop_mul_Qab`); the projector on `g`
joins the costate. The result is the dumbbell `V(x, y; j) · W(x, y; j)` on the band `e`, `x, y` the faces `123, 134`,
between `cut01DumbTW` and `cut1RState0W`, neither of which reads `e`. One vertex bend, no rotation. -/
theorem cut01_I0_vertex_off (a q : kˣ) (cC cB : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (JB : Finset (Fin 5) → ℕ) (IB : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hTC : Net15jAdmOff1 JC IC) (hTB : Net15jAdmOff1 JB IB)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (f₂ : JB {0, 2, 4} = J {0, 2, 4}) (hg : JB {1, 2, 4} = JC {1, 2, 4}) (he : IB 0 = IC 0)
    (hx : JB {1, 2, 3} = JC {1, 2, 3}) (hy : JB {1, 3, 4} = JC {1, 3, 4})
    (hdx : ∀ j, j < JC {1, 2, 3} → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < JC {1, 3, 4} → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < IC 0 → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q cC J I JC IC * sh (J {0, 2, 4}) (Qab q (JC {1, 2, 4}) (IC 0)) * cut1RState0 JB IB q cB =
      cut01DumbTW a q cC J I JC IC *
        sh (J {0, 2, 4} + JC {1, 2, 4})
          (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2) *
            Wop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)) *
        cut1RState0W JB IB q cB := by
  have t0 := hTC.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := t0.arms
  have hS := slot0_I0_vertex_off q cC J JC IC hTC e₁ e₃ e₄ hdx hdy hde
  have hB := cut1RState0_eq_W_off JB IB q cB hTB
  rw [f₂, hg, hx, hy, he] at hB
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set j := (x + y - e) / 2 with hj
  have hE := congrArg (sh (J {0, 2, 4})) (isCreation_host0E a J I h3 (sh g (Vop q x y j)))
  simp only [sh_mul, sh_sh] at hE
  rw [show J {0, 2, 4} + (I 3 + J {0, 1, 4} + J {1, 2, 4} + g) =
    J {0, 2, 4} + I 3 + J {0, 1, 4} + (g + J {1, 2, 4}) by omega] at hE
  have hjw := jwAt_comm_sh (k := k) q (u := 0) (n := J {0, 2, 4}) (s := J {0, 2, 4} + g) (by omega) (Vop q x y j)
  have hQ := congrArg (sh (J {0, 2, 4}))
    (sh_Vop_mul_Qab (k := k) q (a := x) (b := y) (i := j) (fun i hi => hde i (by omega)) g)
  rw [show x + y - 2 * j = e by omega, sh_mul, sh_mul, sh_sh, sh_jwAt, zero_add] at hQ
  unfold cut01DumbT cut01DumbTW
  rw [mul_assoc (Qab q _ _) (nestCap q _ _), mul_assoc (Qab q _ _), hS, ← mul_assoc (Qab q _ _) _ (sh _ (Vop _ _ _ _)),
    ← mul_assoc (sh _ (Qab _ _ _)) _ (sh _ (Vop _ _ _ _)), sh_mul (J {0, 2, 4} + I 3 + J {0, 1, 4}), sh_sh, hB,
    sh_mul (J {0, 2, 4} + g)]
  simp only [mul_assoc]
  rw [← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (host0E a J I)), ← hE, mul_assoc, ← mul_assoc (sh _ (Vop _ _ _ _)),
    ← hjw, mul_assoc, ← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (Qab _ _ _)), hQ]
  simp only [mul_assoc]
  rfl

end

section

open Finset

variable {k : Type*} [Field k]

/-- **The costate of the dumbbell absorbs the projectors of the legs `034, 023`**: the band `(034, 023)` of the slot
`1̂` passes down through the mirrored guest and the base of the host to the bottom of `cut01DumbT`, where it sits after
the strands `024, g, e`. -/
theorem cut01DumbT_mul_sh_Qab_off (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hTC : Net15jAdmOff1 JC IC) (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3})
    (e₄ : JC {0, 3, 4} = J {1, 3, 4}) (hd : ∀ j, j < max (J {0, 3, 4}) (J {0, 2, 3}) → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q c J I JC IC * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) =
      cut01DumbT a q c J I JC IC := by
  have c1 := isCreation_host0E a J I h3
  have c2 := isCreation_reflectOp (isCreation_cut1RState0_off JC IC q c hTC)
  rw [e₁, e₃, e₄] at c2
  unfold cut01DumbT
  set Y := Qab q (J {0, 3, 4}) (J {0, 2, 3}) with hY
  set P := J {0, 2, 4} + I 3 + J {0, 1, 4} with hP
  set V := J {1, 2, 4} + (JC {1, 2, 4} + IC 0) with hV
  set RS := reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c
    with hRS
  set A := sh (J {1, 2, 3} + J {1, 3, 4}) Y with hA
  set QQ := Qab q (J {1, 2, 3}) (J {1, 3, 4}) with hQQ
  set Nc := nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) with hNc
  set jw := (jwAt q 0 (J {1, 2, 4}) : Module.End k (ModelSpace k)) with hjw
  have i1 : jw * sh V Y = sh V Y * jw := jwAt_comm_sh q (by omega) _
  have i2 : RS * sh V Y = sh (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V) Y * RS := by
    rw [c2 (sh V Y), sh_sh]
  have i3 : Nc * sh (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V) Y =
      sh (J {1, 2, 3} + J {1, 3, 4}) Y * Nc := by
    have := nestCap_comm_sh q (s := J {1, 2, 3} + J {1, 3, 4}) (l := J {1, 3, 4} + J {1, 2, 3}) (by omega) Y
      (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
    rwa [show J {1, 2, 3} + J {1, 3, 4} + 2 * (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) =
      J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V by omega] at this
  have i4 : QQ * sh (J {1, 2, 3} + J {1, 3, 4}) Y = sh (J {1, 2, 3} + J {1, 3, 4}) Y * QQ :=
    Qab_comm_sh q le_rfl _
  have i5 : A * sh (J {1, 2, 3} + J {1, 3, 4}) Y = A := by rw [hA, ← sh_mul, Qab_idem q _ _ hd]
  have inner : A * (QQ * Nc * RS * jw) * sh V Y = A * (QQ * Nc * RS * jw) := by
    simp only [mul_assoc]
    rw [i1, ← mul_assoc RS, i2, mul_assoc, ← mul_assoc Nc, i3, mul_assoc, ← mul_assoc QQ, i4, mul_assoc,
      ← mul_assoc A, i5]
  have o1 : (jwAt q 0 (J {0, 2, 4}) : Module.End k (ModelSpace k)) * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y =
      sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y * jwAt q 0 (J {0, 2, 4}) := jwAt_comm_sh q (by omega) _
  have o2 : sh (J {0, 2, 4}) (host0E a J I) * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y =
      sh P (sh V Y) * sh (J {0, 2, 4}) (host0E a J I) := by
    have := congrArg (sh (J {0, 2, 4})) (c1 (sh (JC {1, 2, 4} + IC 0) Y))
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh] at this
    rw [this, sh_sh]
    congr 2
    omega
  have o3 : sh P (A * (QQ * Nc * RS * jw)) * sh P (sh V Y) = sh P (A * (QQ * Nc * RS * jw)) := by
    rw [← sh_mul, inner]
  rw [mul_assoc _ (jwAt q 0 (J {0, 2, 4})), o1, ← mul_assoc, mul_assoc _ (sh (J {0, 2, 4}) (host0E a J I)), o2,
    ← mul_assoc, mul_assoc _ (sh P _) (sh P (sh V Y)), o3]

end

section

open Finset

variable {r : ℕ}

/-- **The admissibility of a recoloured glued host**: away from the slots, the glued host of `star33ColB1 c e w` is
admissible as soon as that of one colouring `star33ColB1 c e0 w0` is and `(x, y, e)`, `(g, e, w)` are admissible
(`x, y, g = c {1, 2, 3}, c {0, 1, 3}, c {0, 2, 3}`); with the two slots it admits the glued host. -/
theorem star33BeforeAdmOff_colB1 {c : Finset (Fin 6) → ℕ} {e w e0 w0 : ℕ}
    (h0 : star33BeforeAdm r (star33ColB1 c e0 w0)) (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e)
    (hgw : qAdm r (c {0, 2, 3}) e w) :
    star33BeforeAdmOff r (star33ColB1 c e w) := by
  obtain ⟨oA, oB, oC, -, -⟩ := h0
  have i1 : (Finset.image ![0, 1, 2, 3, 5] {0, 1, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have i2 : (Finset.image ![0, 1, 2, 3, 5] {1, 2, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have i3 : (Finset.image ![0, 1, 2, 3, 5] {0, 2, 3} : Finset (Fin 6)) = {0, 2, 3} := by decide
  have j1 : (Finset.image ![0, 1, 2, 3, 4] {0, 1, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have j2 : (Finset.image ![0, 1, 2, 3, 4] {1, 2, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have j3 : (Finset.image ![0, 1, 2, 3, 4] {0, 2, 3} : Finset (Fin 6)) = {0, 2, 3} := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [Net15jQAdmOff34, locCol, locTet, star33ColB1, Function.update_apply,
      v01245, ↓reduceIte] at oA ⊢
    exact oA
  · simp (config := {decide := true}) only [Net15jQAdmOff3, locCol, locTet, star33ColB1, Function.update_apply,
      v01235, ↓reduceIte, i1, i2, i3] at oB ⊢
    obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := oB
    exact ⟨b1, b2, b3, b4, b5, b6, (by unfold qAdm Lightlike.Pentagon.Tri at hxy ⊢; omega),
      (by unfold qAdm Lightlike.Pentagon.Tri at hgw ⊢; omega)⟩
  · simp (config := {decide := true}) only [Net15jQAdmOff3, locCol, locTet, star33ColB1, Function.update_apply,
      v01234, ↓reduceIte, j1, j2, j3] at oC ⊢
    obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := oC
    exact ⟨b1, b2, b3, b4, b5, b6, (by unfold qAdm Lightlike.Pentagon.Tri at hxy ⊢; omega),
      (by unfold qAdm Lightlike.Pentagon.Tri at hgw ⊢; omega)⟩

end

section

variable {r : ℕ}

/-- **The fusion of the bundle `(g, e)` in the glued host before the move**, in the channels `i` of the dumbbell:
`⟨T · sh_024 Q(g, e) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_024 (V_i W_i) · B⟩` with `T = star33DumbT`, `B` the state `cut1RState0`
of `01235`, `g = c₁ {0, 2, 3}`, `e = c₁ {0, 1, 2, 3}`, over the channels with `g + e - i ≤ r - 2`. -/
theorem closedVal_star33Dumb_Qab_off (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdmOff r c₁) (hg : 1 ≤ c₁ {0, 2, 3}) (he : 1 ≤ c₁ {0, 1, 2, 3}) :
    closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) =
      ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
          (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
        (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ *
          closedVal (star33DumbT r c₁ *
            sh (revJ (locCol v01245 c₁) {0, 2, 4})
              (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
                Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
            cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
              ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  obtain ⟨oA, oB, oC⟩ := hA
  obtain ⟨z0, hz0'⟩ : ∃ z0 : ℕ, z0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  obtain ⟨y0, hy0'⟩ : ∃ y0 : ℕ, y0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  have hTA := net15jAdmOff01_of_off34 oA y0 z0
  have hTB := net15jAdmOff1_of_off3 oB z0
  have hTC := net15jAdmOff1_of_off3 oC y0
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE (-(Real.pi / r)))) j ≠ 0 := fun j hj =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega)
  have hJ : ∀ v : Fin 5 → Fin 6, ∀ s, revJ (locCol v c₁) s ≤ r - 1 := fun v s => le_trans (hc₁ _) (by omega)
  have hIv : ∀ v : Fin 5 → Fin 6, ∀ m, revI (locTet v c₁) m ≤ r - 1 := fun v m => le_trans (hc₁ _) (by omega)
  have hIA' : ∀ m, Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · omega
    · exact hIv _ m
  have hIB' : ∀ m, Function.update (revI (locTet v01235 c₁)) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  have hIC' : ∀ m, Function.update (revI (locTet v01234 c₁)) 1 y0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  set J := revJ (locCol v01245 c₁)
  set IA := Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0
  set JC := revJ (locCol v01234 c₁)
  set IC := Function.update (revI (locTet v01234 c₁)) 1 y0
  set JB := revJ (locCol v01235 c₁)
  set IB := Function.update (revI (locTet v01235 c₁)) 1 z0
  have hIC0 : IC 0 = c₁ {0, 1, 2, 3} := by
    simp only [IC, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s2
  have hIB0 : IB 0 = c₁ {0, 1, 2, 3} := by
    simp only [IB, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s1
  have hTθ : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) := fun θ => by
    have := isTLWord_cut01DumbT_off θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, hIC0] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0_off JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbT_off (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, hIC0] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0_off JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have key := closedVal_mid_band_Qab_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) hg he (hc₁ _) (hc₁ _)
    hTθ hBθ hTc hBc
  simp only [Units.val_inv_eq_inv_val] at key
  exact key

end

section

variable {r : ℕ}

/-- **The vertices `W(123, 134; I0)` of both guests as a dumbbell on the band `I0`** in the f-summed word of the glued
host before the 3-3 move: `T · sh_024 Q(g, e) · B = T' · sh_(024 + g) (V(x, y; j) · W(x, y; j)) · B'` with
`T = star33DumbT`, `B` the state `cut1RState0` of `01235`, `g = c₁ {0, 2, 3}`, `e = c₁ {0, 1, 2, 3}`,
`x = c₁ {1, 2, 3}`, `y = c₁ {0, 1, 3}`, `j = (x + y - e)/2`, and `T' = star33DumbTW`, `B' = star33DumbBW`, which do not
read `e` (`star33DumbI0_update`). An operator identity: one vertex bend, no rotation. -/
theorem star33Dumb_I0_vertex_off (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdmOff r c₁) :
    star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ =
      star33DumbTW r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4} + c₁ {0, 2, 3})
          (Vop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3})
              ((c₁ {1, 2, 3} + c₁ {0, 1, 3} - c₁ {0, 1, 2, 3}) / 2) *
            Wop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3})
              ((c₁ {1, 2, 3} + c₁ {0, 1, 3} - c₁ {0, 1, 2, 3}) / 2)) *
        star33DumbBW r c₁ := by
  obtain ⟨oA, oB, oC⟩ := hA
  obtain ⟨z0, hz0'⟩ : ∃ z0 : ℕ, z0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  obtain ⟨y0, hy0'⟩ : ∃ y0 : ℕ, y0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  have hTA := net15jAdmOff01_of_off34 oA y0 z0
  have hTB := net15jAdmOff1_of_off3 oB z0
  have hTC := net15jAdmOff1_of_off3 oC y0
  have h3A : IsTriad (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {0, 1, 4})
      (revI (locTet v01245 c₁) 3) := by
    have := hTA.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0)]
      at this
  have hd : ∀ t, t ≤ r - 2 → chebD (loopVal (qE (-(Real.pi / r)))) t ≠ 0 := fun t ht =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) ht
  obtain ⟨e₁, -, e₃, e₄, -, f₂, -, -⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  obtain ⟨l1, l2, l3, l4⟩ := star33_I0_legs c₁
  have u0 : ∀ x : Fin 5 → ℕ, ∀ t, Function.update x 1 t 0 = x 0 := fun x t =>
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1) _ _
  have key := cut01_I0_vertex_off (aHalf (-(Real.pi / r))) (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ)
    ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) (revJ (locCol v01234 c₁))
    (Function.update (revI (locTet v01234 c₁)) 1 y0) (revJ (locCol v01235 c₁))
    (Function.update (revI (locTet v01235 c₁)) 1 z0) h3A hTC hTB e₁ e₃ e₄ f₂ (s3.trans s4.symm)
    (by rw [u0, u0]; exact s1.trans s2.symm) (l1.trans l2.symm) (l3.trans l4.symm)
    (fun j hj => hd j (by have := hc₁ {1, 2, 3}; rw [l2] at hj; omega))
    (fun j hj => hd j (by have := hc₁ {0, 1, 3}; rw [l4] at hj; omega))
    (fun j hj => hd j (by have := hc₁ {0, 1, 2, 3}; rw [u0, s2] at hj; omega))
  rw [cut01DumbT_update1, cut01DumbTW_update1, cut1RState0_update1, cut1RState0W_update1, u0, s4, s2, l2, l4] at key
  exact key

end

section

open Finset

variable {r : ℕ}

/-- **A channel of the face `012` with no colour of a slot vanishes.** At `q = e^{-iπ/r}`, for an admissible base
colouring `c₁` and a channel `i` of the dumbbell `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})` within the level, whose
face colour `w = g + e - 2i` has no admissible colour of the slot `0125` (`(w, 025)` and `(015, 125)`) or none of the
slot `0124` (`(024, w)` and `(124, 014)`), the dumbbell term `⟨T · sh_024 (V_i W_i) · B⟩` is `0`.
Slot `0125`: the four bands `025, w, 015, 125` between `W_i` and `V_i` (`closedVal_four_legs_not_qAdm_root`; the
costate absorbs `Q(015, 125)`, `cut01DumbT_mul_sh_Qab_off`). Slot `0124`: the vertex `V_i` carried into the slot `0̂` of
the host (`cut01DumbT_mul_sh_Vop`), the slot vanishes (`closedVal_slot_not_qAdm_root`). -/
theorem closedVal_star33Dumb_slotless_off (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdmOff r c₁) {i : ℕ} (hig : i ≤ c₁ {0, 2, 3}) (hie : i ≤ c₁ {0, 1, 2, 3})
    (hle : c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2)
    (hslot : (¬ ∃ z, qAdm r (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) (c₁ {0, 2, 5}) z ∧
        qAdm r (c₁ {0, 1, 5}) (c₁ {1, 2, 5}) z) ∨
      ¬ ∃ y, qAdm r (c₁ {0, 2, 4}) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) y ∧
        qAdm r (c₁ {1, 2, 4}) (c₁ {0, 1, 4}) y) :
    closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
            Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) = 0 := by
  obtain ⟨oA, oB, oC⟩ := hA
  obtain ⟨z0, hz0'⟩ : ∃ z0 : ℕ, z0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  obtain ⟨y0, hy0'⟩ : ∃ y0 : ℕ, y0 ≤ r - 2 := ⟨0, Nat.zero_le _⟩
  have hTA := net15jAdmOff01_of_off34 oA y0 z0
  have hTB := net15jAdmOff1_of_off3 oB z0
  have hTC := net15jAdmOff1_of_off3 oC y0
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE (-(Real.pi / r)))) j ≠ 0 := fun j hj =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega)
  have hJ : ∀ v : Fin 5 → Fin 6, ∀ s, revJ (locCol v c₁) s ≤ r - 1 := fun v s => le_trans (hc₁ _) (by omega)
  have hIv : ∀ v : Fin 5 → Fin 6, ∀ m, revI (locTet v c₁) m ≤ r - 1 := fun v m => le_trans (hc₁ _) (by omega)
  have hIA' : ∀ m, Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · omega
    · exact hIv _ m
  have hIB' : ∀ m, Function.update (revI (locTet v01235 c₁)) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  have hIC' : ∀ m, Function.update (revI (locTet v01234 c₁)) 1 y0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := star33_rev_slots c₁
  set J := revJ (locCol v01245 c₁)
  set IA := Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0
  set JC := revJ (locCol v01234 c₁)
  set IC := Function.update (revI (locTet v01234 c₁)) 1 y0
  set JB := revJ (locCol v01235 c₁)
  set IB := Function.update (revI (locTet v01235 c₁)) 1 z0
  have hIC0 : IC 0 = c₁ {0, 1, 2, 3} := by
    simp only [IC, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s2
  have hIB0 : IB 0 = c₁ {0, 1, 2, 3} := by
    simp only [IB, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s1
  have hTθ : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) := fun θ => by
    have := isTLWord_cut01DumbT_off θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, hIC0] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0_off JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbT_off (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, hIC0] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0_off JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have h3A : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (IA 3) := hTA.2.2.2.2.2.2.2.2.2
  have hJ2 : ∀ s, J s ≤ r - 2 := fun s => hc₁ _
  have hθ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  set θ₀ : ℝ := -(Real.pi / r) with hθ₀
  set g := c₁ {0, 2, 3} with hgdef
  set e := c₁ {0, 1, 2, 3} with hedef
  set w := g + e - 2 * i with hw
  set t := J {0, 3, 4} + J {0, 2, 3} with ht
  have hg2 := hc₁ {0, 2, 3}
  have he2 := hc₁ {0, 1, 2, 3}
  have hconv : star33DumbT r c₁ * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i * Wop (qE θ₀) g e i) *
      cut1RState0 JB (revI (locTet v01235 c₁)) (qE θ₀) ((aHalf θ₀ : ℂ))⁻¹ =
      (cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)) *
        (sh (J {0, 2, 4}) (Wop (qE θ₀) g e i) * cut1RState0 JB IB (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ)) := by
    rw [sh_mul, Units.val_inv_eq_inv_val]
    simp only [mul_assoc]
    rfl
  rw [hconv]
  rcases hslot with hs | hs
  · -- the slot `0125`: four legs below the dumbbell
    have hdmax : ∀ j, j < max (J {0, 3, 4}) (J {0, 2, 3}) → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj =>
      hd j (by have := max_le (hJ2 {0, 3, 4}) (hJ2 {0, 2, 3}); omega)
    have t1 := cut01DumbT_mul_jw (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC
      (fun j hj => hd j (by have := hJ2 {0, 2, 4}; omega))
    have t2 := cut01DumbT_mul_sh_Qab_off (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC h3A hTC e₁ e₃ e₄ hdmax
    rw [s4, hIC0] at t2
    have v1 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) * jwAt (qE θ₀) 0 (J {0, 2, 4}) =
        jwAt (qE θ₀) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := (jwAt_comm_sh _ (by omega) _).symm
    have v2 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) * jwAt (qE θ₀) (J {0, 2, 4}) w =
        sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := by
      have hVw : Vop (qE θ₀) g e i * jwAt (qE θ₀) 0 w = Vop (qE θ₀) g e i := by
        rw [Vop, mul_assoc, jwAt_idem (qE θ₀) le_rfl (fun j hj => hd j (by omega))]
      rw [show (jwAt (qE θ₀) (J {0, 2, 4}) w : Module.End ℂ (ModelSpace ℂ)) = sh (J {0, 2, 4}) (jwAt (qE θ₀) 0 w)
        by rw [sh_jwAt, zero_add], ← sh_mul, hVw]
    have v3 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
        sh (J {0, 2, 4} + w) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) =
        sh (J {0, 2, 4} + (g + e)) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) *
          sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := by
      have := pass_Vop (qE θ₀) (p := J {0, 2, 4}) (x := g) (y := e) (f := i) (s := J {0, 2, 4} + w) hig hie
        (by omega) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) 1
      rwa [mul_one, mul_one, show J {0, 2, 4} + w + 2 * i = J {0, 2, 4} + (g + e) by omega] at this
    have key := closedVal_four_legs_not_qAdm_root (θ₀ := θ₀) hθ (by omega) (a := J {0, 2, 4}) (b := w)
      (c := J {0, 3, 4}) (d := J {0, 2, 3})
      (T := fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ) g e i))
      (B := fun θ => sh (J {0, 2, 4}) (Wop (qE θ) g e i) * cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (hJ2 _) (by omega) (hJ2 _) (hJ2 _)
      (fun θ => (hTθ θ).mul ((isTLWord_sh_Vop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t) hig hie (by omega)).cast_counts rfl (by omega)))
      (fun θ => ((isTLWord_sh_Wop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t) hig hie (by omega)).cast_counts (by omega) rfl).mul (hBθ θ))
      (fun w' => (hTc w').mul ((entryCont_sh_Vop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega)
        hd).cast_counts rfl (by omega)))
      (fun w' => ((entryCont_sh_Wop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega)
        hd).cast_counts (by omega) rfl).mul (hBc w'))
      (by
        show cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
          Qab (qE θ₀) (J {0, 2, 4}) w =
          cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)
        rw [Qab, ← mul_assoc, mul_assoc (cut01DumbT _ _ _ _ _ _ _), v1, ← mul_assoc, t1, mul_assoc, v2])
      (by
        show cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
          sh (J {0, 2, 4} + w) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) =
          cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)
        rw [mul_assoc, v3, ← mul_assoc, t2])
      (fun z h1 h2 => hs ⟨z, qAdm_swap12 (by rwa [u1] at h1), by rwa [u2, u3] at h2⟩)
    exact key
  · -- the slot `0124`: the slot `0̂` of the host
    have hig' : i ≤ JC {1, 2, 4} := by omega
    have hie' : i ≤ IC 0 := by omega
    have kV := cut01DumbT_mul_sh_Vop (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC h3A i
      (fun j hj => hd j (by have := hJ2 {1, 2, 4}; omega)) (fun j hj => hd j (by omega))
    rw [s4, hIC0] at kV
    rw [kV]
    have key := closedVal_slot_not_qAdm_root (θ₀ := θ₀) hθ (by omega) (s := J {0, 2, 4} + IA 3 + J {0, 1, 4})
      (t := t) (a := J {1, 2, 4}) (b := w) (c := J {1, 2, 3}) (d := J {1, 3, 4})
      (T := fun θ => net15jCutTop01 (aHalf θ) J IA * sh (J {0, 2, 4} + IA 3 + J {0, 1, 4})
        (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab (qE θ) (J {0, 3, 4}) (J {0, 2, 3}))))
      (B := fun θ => sh (J {0, 2, 4}) (host0E (aHalf θ) J IA) * jwAt (qE θ) 0 (J {0, 2, 4}) *
        (sh (J {0, 2, 4}) (Wop (qE θ) g e i) * cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)))
      (X := fun θ => cut01SlotX (qE θ) (aHalf θ : ℂ) J JC IC i)
      (hJ2 _) (by omega) (hJ2 _) (hJ2 _)
      (fun θ => by
        have f4 := isTLWord_net15jCutTop01_off (k := ℂ) (aHalf θ) J IA hTA
        rw [aHalf_sq] at f4
        have f3 := ((isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := t) le_rfl).sh
          (J {1, 2, 3} + J {1, 3, 4})).sh (J {0, 2, 4} + IA 3 + J {0, 1, 4})
        exact (f4.mul (f3.cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by omega)
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by
            omega))).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t by omega) rfl)
      (fun θ => by
        have b2 := isTLWord_sh_Wop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
          (m := J {0, 2, 4} + w + t) hig hie (by omega)
        have b3 := isTLWord_jwAt (qE θ) (s := 0) (n := J {0, 2, 4}) (m := J {0, 2, 4} + w + t) (by omega)
        have b4 := (isTLWord_host0E (k := ℂ) (aHalf θ) J IA h3A (w + t)).sh (J {0, 2, 4})
        rw [aHalf_sq] at b4
        exact ((b4.cast_counts (by omega) (by omega)).mul b3).mul
          ((b2.cast_counts (by omega) rfl).mul (hBθ θ)))
      (fun w' => by
        have f4 := entryCont_net15jCutTop01_off J IA θ₀ hd (hJ _) hIA' hTA w'
        have f3 := entryCont_sh_Qab θ₀ (u := J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}))
          (x := J {0, 3, 4}) (y := J {0, 2, 3})
          (m := J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t + w') (by omega)
          (fun j hj => hd j (by have := hJ2 {0, 3, 4}; omega)) (fun j hj => hd j (by have := hJ2 {0, 2, 3}; omega))
        exact (f4.mul ((f3.congr fun θ => (sh_sh _ _ _).symm).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w' by
            omega)
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w' by
            omega))).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t + w' by omega) rfl)
      (fun w' => by
        have b2 := entryCont_sh_Wop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
          (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega) hd
        have b3 := entryCont_jwAt (n := J {0, 2, 4} + w + t + w') (s := 0) θ₀ (J {0, 2, 4}) (by omega)
          (fun j hj => hd j (by have := hJ2 {0, 2, 4}; omega))
        have b4 := (entryCont_host0E θ₀ J IA h3A hd (hJ _) hIA' (w + t + w')).sh (J {0, 2, 4})
        exact ((b4.cast_counts (by omega) (by omega)).mul b3).mul
          ((b2.cast_counts (by omega) rfl).mul (hBc w')))
      (fun θ => by
        have hS := isTLWord_cut1RState0_off JC IC (qE θ) (aHalf θ : ℂ) hTC 0
        rw [e₁, e₃, e₄] at hS
        have hR := (hS.cast_counts rfl (add_zero _)).reflect
        rw [reflectOp_zero, mul_one] at hR
        have x1 := isTLWord_jwAt (qE θ) (s := 0) (n := J {1, 2, 4}) (m := J {1, 2, 4} + JC {1, 2, 4} + IC 0)
          (by omega)
        have x2 := (hR.widen (J {1, 2, 4} + JC {1, 2, 4} + IC 0)).cast_counts (zero_add _)
          (show _ = J {1, 3, 4} + J {1, 2, 3} + 2 * (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) by omega)
        have x3 := isTLWord_nestCap (qE θ) (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3}) le_rfl
          (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
        have x0 := isTLWord_sh_Vop (qE θ) (p := J {1, 2, 4}) (x := JC {1, 2, 4}) (y := IC 0) (f := i)
          (m := J {1, 2, 4} + w) hig' hie' (by omega)
        exact (((x3.mul x2).mul x1).mul (x0.cast_counts rfl (by omega))).cast_counts rfl (by omega))
      (fun w' => by
        have x1 := entryCont_jwAt (n := J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') (s := 0) θ₀ (J {1, 2, 4})
          (by omega) (fun j hj => hd j (by have := hJ2 {1, 2, 4}; omega))
        have x2 := (entryCont_reflectOp _ (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') θ₀).mul
          (entryCont_cut1RState0_off JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd (hJ _)
            hIC' hTC (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w'))
        rw [e₁, e₃, e₄] at x2
        have x3 := entryCont_nestCap' (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3} + w')
          (by omega) θ₀ (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
        have x0 := entryCont_sh_Vop (p := J {1, 2, 4}) (x := JC {1, 2, 4}) (y := IC 0) (f := i)
          (m := J {1, 2, 4} + w + w') (N := r - 1) θ₀ hig' hie' (by omega) (by omega) (by omega) (by omega) hd
        refine ((((x3.cast_counts (show _ = J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) +
          (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') by omega) rfl).mul x2).mul x1).mul
            (x0.cast_counts rfl (by omega))).cast_counts rfl (by omega) |>.congr fun θ => ?_
        rfl)
      (fun z h1 h2 => hs ⟨z, by rwa [u4] at h1, by rwa [u5, u6] at h2⟩)
    refine Eq.trans ?_ key
    simp only [mul_assoc]
    rfl

end

section

open Finset

variable {r : ℕ}

/-- **A channel of the joined word with no face colour admitting the glued host vanishes**: for a colouring `c` some
recolouring of which admits the glued host, and a colour `e` of `0123` admissible with `(x, y) = (123, 013)` such that
no colour `w` of `012` admissible with `(g, e)` (`g = 023`) admits the glued host, the channel `e` of the joined word,
`⟨T'' · sh_s (V(x, y; j) · W(x, y; j)) · B''⟩` with `j = (x + y - e)/2`, is `0` at `q = e^{-iπ/r}`. The vertices
`W(123, 134; I0)` go back onto the band `e` of the glued host of `c_{e, w₁}` for one `w₁` admissible with `(g, e)`
(`star33Dumb_I0_vertex_off`); the bundle `(g, e)` is fused (`closedVal_star33Dumb_Qab_off`); each channel `w` has no
slot colour (`star33BeforeAdm_colB1`) and vanishes (`closedVal_star33Dumb_slotless_off`). -/
theorem closedVal_star33DumbW_channel_eq_zero (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hJA : star33JoinAdm r c) {e : ℕ} (he : e ≤ r - 2) (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e)
    (hno : ¬ ∃ w, qAdm r (c {0, 2, 3}) e w ∧ star33BeforeAdm r (star33ColB1 c e w)) :
    closedVal (star33DumbTW r c *
        sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3})
          (Vop (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3}) ((c {1, 2, 3} + c {0, 1, 3} - e) / 2) *
            Wop (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3}) ((c {1, 2, 3} + c {0, 1, 3} - e) / 2)) *
        star33DumbBW r c) = 0 := by
  obtain ⟨e0, -, w0, -, hA0⟩ := hJA
  have hgr := hc {0, 2, 3}
  obtain ⟨w1, hq1⟩ : ∃ w1, qAdm r (c {0, 2, 3}) e w1 :=
    ⟨_, qAdm_channel (min_le_left (c {0, 2, 3}) e) (min_le_right (c {0, 2, 3}) e)
      (by have := min_choice (c {0, 2, 3}) e; omega)⟩
  have hw1 : w1 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hq1; omega
  have hc1 := star33ColB1_le hc he hw1
  have hA1 : star33BeforeAdmOff r (star33ColB1 c e w1) := star33BeforeAdmOff_colB1 hA0 hxy hq1
  have fc : ∀ w, ∀ F : Finset (Fin 6), F ≠ {0, 1, 2, 3} → F ≠ {0, 1, 2} → star33ColB1 c e w F = c F :=
    fun w F h1 h2 => by simp only [star33ColB1, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨f1, f2, f3, f4, -⟩ := star33ColB1_faces c e w1
  obtain ⟨t1, b1, p1⟩ := star33DumbW_colB1 r c e w1
  have key := star33Dumb_I0_vertex_off hr3 _ hc1 hA1
  have hz : closedVal (star33DumbT r (star33ColB1 c e w1) *
      sh (revJ (locCol v01245 (star33ColB1 c e w1)) {0, 2, 4})
        (Qab (qE (-(Real.pi / r))) (star33ColB1 c e w1 {0, 2, 3}) (star33ColB1 c e w1 {0, 1, 2, 3})) *
      cut1RState0 (revJ (locCol v01235 (star33ColB1 c e w1))) (revI (locTet v01235 (star33ColB1 c e w1)))
        (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) = 0 := by
    set c₁ := star33ColB1 c e w1 with hc₁d
    have hg := hc1 {0, 2, 3}
    have he1 := hc1 {0, 1, 2, 3}
    have hR : closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) =
        ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
            (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
          (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ *
            closedVal (star33DumbT r c₁ *
              sh (revJ (locCol v01245 c₁) {0, 2, 4})
                (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
                  Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
              cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
                ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
      by_cases h0 : c₁ {0, 2, 3} = 0 ∨ c₁ {0, 1, 2, 3} = 0
      · exact closedVal_mid_band_Qab_zero_leg (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) h0 hg he1
      · exact closedVal_star33Dumb_Qab_off hr3 c₁ hc1 hA1 (by omega) (by omega)
    rw [hR]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
    have := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
    have hig : i ≤ c₁ {0, 2, 3} := by omega
    have hie : i ≤ c₁ {0, 1, 2, 3} := by omega
    have hq := qAdm_channel hig hie hi.2
    refine mul_eq_zero_of_right _ (closedVal_star33Dumb_slotless_off hr3 c₁ hc1 hA1 hig hie hi.2 ?_)
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    obtain ⟨z, hz1, hz2⟩ := not_not.mp h1
    obtain ⟨y, hy1, hy2⟩ := not_not.mp h2
    rw [f2, f1] at hq hz1 hy1
    rw [hc₁d, fc _ _ (by decide) (by decide)] at hz1 hy1
    rw [hc₁d, fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)] at hz2 hy2
    apply hno
    have hfw := (star33ColB1_faces c e (c {0, 2, 3} + e - 2 * i)).2.2.2.2
    refine ⟨_, hq, star33BeforeAdm_colB1 hA0 hxy hq ⟨z, ?_, ?_⟩ ⟨y, ?_, ?_⟩⟩
    · rw [hfw, fc _ _ (by decide) (by decide)]; exact hz1
    · rw [fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)]; exact hz2
    · rw [hfw, fc _ _ (by decide) (by decide)]; exact hy1
    · rw [fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)]; exact hy2
  rw [key, p1, f3, f4, f1, t1, b1] at hz
  exact hz

end


section

open Finset

variable {r : ℕ}

/-- **The sum over `0123` and `012` of the glued hosts before the 3-3 move is the joined word**, for every colouring
within the level: `∑_{e, w} Δ_w · |0123|_{(e, w)} · G(c_{e, w}) = ⟨T'' · sh_s Q(x, y) · B''⟩` (gated). A colour `e`
admissible with `(x, y)` for which no colour `w` of `012` admits the glued host contributes `0` on both sides: on the
left every term has `θ(g, e, w) = 0` or an empty gate, on the right its channel vanishes
(`closedVal_star33DumbW_channel_eq_zero`). The other colours are handled as in `star33Before_join_of_face`. -/
theorem star33Before_join (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c x w) =
      star33JoinBefore r c := by
  unfold star33JoinBefore
  by_cases hr3 : 3 ≤ r
  swap
  · by_cases hr : 2 ≤ r
    swap
    · rw [ite_eq_right (fun h => hr h.1), show r - 1 = 0 by omega, Finset.sum_range_zero]
    have hr2 : r = 2 := by omega
    subst hr2
    have h0 : c = fun _ => 0 := funext fun F => by have := hc F; omega
    subst h0
    have hcol : star33ColB1 (fun _ => 0) 0 0 = fun _ => 0 := by
      funext F; simp [star33ColB1, Function.update_apply]
    have hadm : star33BeforeAdm 2 (fun _ => 0) := by
      have q : qAdm 2 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
      exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
    have hJ : star33JoinAdm 2 (fun _ => 0) := ⟨0, le_rfl, 0, le_rfl, by rw [hcol]; exact hadm⟩
    rw [ite_eq_left ⟨le_rfl, hJ⟩, show 2 - 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_one, hcol,
      cyTetWeight_zero le_rfl (by decide), tlDelta_zero le_rfl, star33GBefore, ite_eq_left hadm, star33BeforeWord_zero,
      star33DumbTW_zero, star33DumbBW_zero]
    simp [Qab, jwAt, jw_zero, sh_one]
  by_cases hJA : star33JoinAdm r c
  swap
  · rw [ite_eq_right (fun h => hJA h.2)]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun w hw => ?_
    simp only [mem_range] at he hw
    simp only [star33GBefore, ite_eq_right (fun h => hJA ⟨e, by omega, w, by omega, h⟩), mul_zero]
  rw [ite_eq_left ⟨by omega, hJA⟩]
  have hr : 2 ≤ r := by omega
  set q := qE (-(Real.pi / r)) with hq
  set x := c {1, 2, 3} with hx
  set y := c {0, 1, 3} with hy
  set g := c {0, 2, 3} with hg
  set s := revJ (locCol v01245 c) {0, 2, 4} + g with hs
  have hxr := hc {1, 2, 3}; have hyr := hc {0, 1, 3}; have hgr := hc {0, 2, 3}
  -- the inner sum over the face `012`, at a colour `e` of `0123`
  have inner : ∀ e ∈ range (r - 1), ∑ w ∈ range (r - 1),
      (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c e w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c e w) =
      if qAdm r x y e then (tlDelta r e : ℂ) / (tlTheta r x y e : ℂ) *
        closedVal (star33DumbTW r c * sh s (Vop q x y ((x + y - e) / 2) * Wop q x y ((x + y - e) / 2)) *
          star33DumbBW r c) else 0 := by
    intro e he
    have he' : e ≤ r - 2 := by simp only [mem_range] at he; omega
    have hwt : ∀ w, cyTetWeight r (star33ColB1 c e w) {0, 1, 2, 3} =
        tlDelta r e / (tlTheta r x y e * tlTheta r g e w) := fun w => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := star33ColB1_faces c e w
      rw [cyTetWeight_0123, f1, f2, f3, f4, f5, tlTheta_swap12 r g e w, tlTheta_swap12 r x e y,
        tlTheta_swap23 r x y e]
    simp only [hwt]
    by_cases hxy : qAdm r x y e
    · rw [ite_eq_left hxy]
      by_cases hex : ∃ w, qAdm r g e w ∧ star33BeforeAdm r (star33ColB1 c e w)
      swap
      · rw [show closedVal (star33DumbTW r c * sh s (Vop q x y ((x + y - e) / 2) * Wop q x y ((x + y - e) / 2)) *
            star33DumbBW r c) = 0 from closedVal_star33DumbW_channel_eq_zero hr3 c hc hJA he' hxy hex,
          mul_zero]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hgw : qAdm r g e w
        · simp only [star33GBefore, ite_eq_right (fun h => hex ⟨w, hgw, h⟩), mul_zero]
        · have h0 : tlTheta r g e w = 0 := by unfold tlTheta; rw [ite_eq_right hgw]
          rw [h0]
          simp
      obtain ⟨w1, hq1, hA1⟩ := hex
      have hw1 : w1 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hq1; omega
      have hc1 := star33ColB1_le hc he' hw1
      obtain ⟨f1, f2, f3, f4, -⟩ := star33ColB1_faces c e w1
      have face := star33Before_face_sum_gen hr3 (star33ColB1 c e w1) hc1 hA1 (by rw [f1, f3, f4]; exact hxy)
      rw [star33Dumb_I0_vertex hr3 _ hc1 hA1] at face
      obtain ⟨t1, b1, p1⟩ := star33DumbW_colB1 r c e w1
      have p1' : revJ (locCol v01245 (star33ColB1 c e w1)) {0, 2, 4} = revJ (locCol v01245 c) {0, 2, 4} := by
        rw [f2] at p1; omega
      simp only [f1, f2, f3, f4, star33ColB1_update012, t1, b1, p1'] at face
      rw [← face, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hgw : qAdm r g e w
      · rw [ite_eq_left hgw]
        push_cast
        ring
      · rw [ite_eq_right hgw]
        have h0 : tlTheta r g e w = 0 := by unfold tlTheta; rw [ite_eq_right hgw]
        rw [h0]
        simp
    · rw [ite_eq_right hxy]
      have h0 : tlTheta r x y e = 0 := by unfold tlTheta; rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [h0]
      simp
  rw [Finset.sum_congr rfl inner, ← sum_channels_eq hr hxr hyr (fun e => (tlDelta r e : ℂ) / (tlTheta r x y e : ℂ) *
    closedVal (star33DumbTW r c * sh s (Vop q x y ((x + y - e) / 2) * Wop q x y ((x + y - e) / 2)) *
      star33DumbBW r c))]
  obtain ⟨e0, he0, w0, hw0, hA0⟩ := hJA
  have key := closedVal_star33DumbW_Qab hr3 (star33ColB1 c e0 w0) (star33ColB1_le hc he0 hw0) hA0
  obtain ⟨t0, b0, p0⟩ := star33DumbW_colB1 r c e0 w0
  obtain ⟨-, -, f3, f4, -⟩ := star33ColB1_faces c e0 w0
  rw [t0, b0, p0, f3, f4] at key
  rw [key]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have := min_le_left x y; have := min_le_right x y
  have hqj : qAdm r x y (x + y - 2 * j) := by
    unfold qAdm Lightlike.Pentagon.Tri; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  rw [show (x + y - (x + y - 2 * j)) / 2 = j by omega,
    kapRec_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) hr (by omega) (by omega) hqj, inv_div,
    deltaKL_root_tl, thetaKL_root_tl hqj]

end

end Lightlike.TV
