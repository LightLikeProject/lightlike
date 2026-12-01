import Mathlib
import Lightlike.TuraevViro.BandSlotRoot
import Lightlike.TuraevViro.Star33Cut
import Lightlike.TuraevViro.Star33CutWords
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.BandRotation

/-!
# The fusion identity at the lower legs of the dumbbell of `3̂`, at the root of unity

In the network cut at its dumbbell of `3̂` (`net15jCut3`), the operator in the cut acts on the band `(124, 014)`, the
left legs of a rainbow of cups nested inside the cup of `024`. Taking the left legs of that cup to the right end
(`closedVal_rot_band`; the costate absorbs the projector of `024` from the upper legs of the operator, through the cap
of `024` above, `net15jCutTop3_mul_jwAt`) makes the band the left legs of the vacuum cup (`rot_net15jCutBot3`), so
`⟨Cut3(Z · P)⟩ = ⟨L · P · N(0, n)⟩` for every `P` on the band (`closedVal_net15jCut3_eq_first_band`). At
`q = e^{±iπ/r}` the projector pair of the lower legs then fuses in place (`closedVal_net15jCut3_Qab_root`):
`⟨Cut3(Z · Q(a, b))⟩ = Σ_i κ_i⁻¹ ⟨Cut3(Z · V_i W_i)⟩` with `(a, b) = (124, 014)`, the sum over the channels `i` with
`a + b - i ≤ r - 2`, for a continuous family of words `Z` from the lower legs to the upper legs that absorbs the
projector of `024` on its output. This is the hypothesis `hab` of the gluing at `3̂` at the root of unity.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section words

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The cups below the dumbbell of `3̂` are a word. -/
theorem isTLWord_net15jCutBot3 :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + (J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) (net15jCutBot3 a J : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  unfold net15jCutBot3
  have g3 := isTLWord_nestCup (k := k) q (l := 0) (m := 0) le_rfl h
  have g2 := isTLWord_nestCup (k := k) q (l := h) (m := 0 + 2 * h) (by omega) i
  have g1 := isTLWord_nestCup (k := k) q (l := h + 2 * i) (m := 0 + 2 * h + 2 * i) (by omega) j
  have g0 := isTLWord_nestCup (k := k) q (l := h + i) (m := 0 + 2 * h + 2 * i + 2 * j) (by omega) c
  exact (((g0.mul g1).mul g2).mul g3).cast_counts rfl (by omega)

/-- **The left legs of the cup of `024` taken to the right end**: the band `(124, 014)` becomes the left legs of the
vacuum cup. -/
theorem rot_net15jCutBot3 :
    rot (a ^ 2) (J {0, 2, 4}) (net15jCutBot3 a J) =
      (nestCup (a ^ 2) ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4})) (J {2, 3, 4}) * nestCup (a ^ 2) ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4})) (J {0, 2, 4}) *
        nestCup (a ^ 2) 0 (J {1, 2, 4} + J {0, 1, 4}) : Module.End k (ModelSpace k)) := by
  unfold rot net15jCutBot3
  simp only [sh_mul, sh_nestCup]
  set q := a ^ 2
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  have pc : ∀ {s x : ℕ}, nestCap q 0 h * nestCup q (s + 2 * h) x =
      (nestCup q s x * nestCap q 0 h : Module.End k (ModelSpace k)) := fun {s x} => by
    have := nestCap_comm_sh (k := k) q (s := s) (l := 0) (Nat.zero_le _) (nestCup q 0 x) h
    rwa [sh_nestCup, sh_nestCup, zero_add, zero_add] at this
  have sn : nestCap q 0 h * nestCup q h h = (1 : Module.End k (ModelSpace k)) := by
    have := nestCap_mul_nestCup_shift (k := k) q 0 h
    rwa [zero_add] at this
  have c1 : nestCup q i c * nestCup q (2 * i) j =
      (nestCup q (2 * i + 2 * c) j * nestCup q i c : Module.End k (ModelSpace k)) := by
    have := nestCup_comm_sh (k := k) q (s := 2 * i) (l := i) (by omega) (nestCup q 0 j) c
    rwa [sh_nestCup, sh_nestCup, zero_add, zero_add] at this
  have c2 : nestCup q 0 (i + c) * nestCup q 0 h =
      (nestCup q ((i + c) + (i + c)) h * nestCup q 0 (i + c) : Module.End k (ModelSpace k)) := by
    have := nestCup_comm_sh (k := k) q (s := 0) (l := 0) le_rfl (nestCup q 0 h) (i + c)
    simp only [sh_nestCup, zero_add, two_mul] at this
    exact this
  have ad : nestCup q i c * nestCup q 0 i = (nestCup q 0 (i + c) : Module.End k (ModelSpace k)) := by
    rw [nestCup_add, zero_add]
  rw [show h + i + h = i + 2 * h by ring, show h + 2 * i + h = 2 * i + 2 * h by ring,
    show h + h = 0 + 2 * h by ring, show 0 + h = h by ring]
  have pc' : ∀ {s x : ℕ} (Z : Module.End k (ModelSpace k)), nestCap q 0 h * (nestCup q (s + 2 * h) x * Z) =
      nestCup q s x * (nestCap q 0 h * Z) := fun Z => by rw [← mul_assoc, pc, mul_assoc]
  have sn' : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 h * (nestCup q h h * Z) = Z := fun Z => by
    rw [← mul_assoc, sn, one_mul]
  have c1' : ∀ Z : Module.End k (ModelSpace k), nestCup q i c * (nestCup q (2 * i) j * Z) =
      nestCup q (2 * i + 2 * c) j * (nestCup q i c * Z) := fun Z => by rw [← mul_assoc, c1, mul_assoc]
  simp only [mul_assoc]
  rw [pc', pc', pc', sn', c1', ← mul_assoc (nestCup q i c), ad, c2, show 2 * i + 2 * c = i + c + (i + c) by ring]

/-- A slot operator on the first band of a state stays there when the band before it is taken to the right end. -/
theorem rot_sh_mul (q : kˣ) (A : ℕ) (P B : Module.End k (ModelSpace k)) :
    rot q A (sh A P * B) = P * rot q A B := by
  have h := nestCap_comm_sh (k := k) q (s := 0) (l := 0) le_rfl P A
  rw [sh_zero_left, zero_add] at h
  unfold rot
  rw [sh_mul, sh_sh, ← two_mul, ← mul_assoc, h]
  simp only [mul_assoc]

/-- The costate above the dumbbell of `3̂` is a word. -/
theorem isTLWord_net15jCutTop3 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) (0) (net15jCutTop3 a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jCutTop3
  simp only [bandCross]
  have g15 : IsTLWord q (A + c + 3 * h + i + 2 * j) (A + I0 + c + 3 * h + j) (sh (h + (h + A) + c) (Wop q (i) (j) ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := h + (h + A) + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := A + I0 + c + 3 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g14 : IsTLWord q (A + I0 + c + 3 * h + j) (A + I0 + I1 + c + 2 * h) (sh (h + (h + A) + c + I0) (Wop q (j) (h) ((j + h - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := h + (h + A) + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := A + I0 + I1 + c + 2 * h) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g13 : IsTLWord q (A + I0 + I1 + c + 2 * h) (A + E + F + I1 + c + 2 * h) (sh (2 * h + A + c) (Vop q (E) (F) ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + I0 + I1 + c + 2 * h) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g12 : IsTLWord q (A + E + F + I1 + c + 2 * h) (A + D + E + F + G + c + 2 * h) (sh (2 * h + A + c + E + F) (Vop q (D) (G) ((D + G - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * h + A + c + E + F) (x := D) (y := G) (f := ((D + G - I1) / 2)) (m := A + E + F + I1 + c + 2 * h) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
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
  exact (((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).cast_counts (by omega) (by omega)

/-- **The costate above the dumbbell of `3̂` moves the projector of `024`** from its first band to the first band of
the upper legs of the cut, through the cap of `024`. -/
theorem net15jCutTop3_mul_jwAt (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    (net15jCutTop3 a J I * jwAt (a ^ 2) 0 (J {0, 2, 4}) : Module.End k (ModelSpace k)) =
      net15jCutTop3 a J I * jwAt (a ^ 2) (J {0, 2, 4}) (J {0, 2, 4}) := by
  set q := a ^ 2
  set h := J {0, 2, 4}
  have m0 : ∀ {p : ℕ} (Y Z : Module.End k (ModelSpace k)), h ≤ p →
      sh p Y * (jwAt q 0 h * Z) = jwAt q 0 h * (sh p Y * Z) := fun Y Z hp => by
    rw [← mul_assoc, ← jwAt_comm_sh q (u := 0) (by omega) Y, mul_assoc]
  have m1 : ∀ {p : ℕ} (Y Z : Module.End k (ModelSpace k)), h + h ≤ p →
      sh p Y * (jwAt q h h * Z) = jwAt q h h * (sh p Y * Z) := fun Y Z hp => by
    rw [← mul_assoc, ← jwAt_comm_sh q (u := h) (by omega) Y, mul_assoc]
  have sl : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 h * (jwAt q 0 h * Z) = nestCap q 0 h * (jwAt q h h * Z) :=
    fun Z => by
      have := nestCap_mul_jwAt_slide (k := k) q 0 h 0 h (by omega) hd
      rw [show 0 + h + 0 = h by ring, show 0 + h - 0 - h = 0 by omega] at this
      rw [← mul_assoc, ← mul_assoc, this]
  conv_lhs => rw [← mul_one (jwAt q 0 h)]
  conv_rhs => rw [← mul_one (jwAt q h h)]
  simp only [net15jCutTop3, mul_assoc]
  simp (disch := omega) only [m0, m1]
  rw [sl]

end words

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- Continuity in the angle of the cups below the dumbbell of `3̂`. -/
theorem entryCont_net15jCutBot3 (w : ℕ) :
    EntryCont w (J {0, 2, 4} + (J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => (net15jCutBot3 (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  have g3 := entryCont_nestCup (l := 0) (c := w) (Nat.zero_le _) θ₀ h
  have g2 := entryCont_nestCup (l := h) (c := w + 2 * h) (by omega) θ₀ i
  have g1 := entryCont_nestCup (l := h + 2 * i) (c := w + 2 * h + 2 * i) (by omega) θ₀ j
  have g0 := entryCont_nestCup (l := h + i) (c := w + 2 * h + 2 * i + 2 * j) (by omega) θ₀ c
  refine ((((g0.mul g1).mul g2).mul g3).cast_counts rfl (by omega)).congr fun θ => ?_
  simp only [net15jCutBot3, aHalf_sq]
  rfl

/-- Continuity in the angle of the costate above the dumbbell of `3̂`. -/
theorem entryCont_net15jCutTop3 (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}) + w) (0 + w)
      (fun θ => (net15jCutTop3 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g15 := (entryCont_sh_Wop (p := h + (h + A) + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := A + I0 + c + 3 * h + j + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + c + 3 * h + i + 2 * j + w by omega) rfl
  have g14 := (entryCont_sh_Wop (p := h + (h + A) + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := A + I0 + I1 + c + 2 * h + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
      (show _ = A + I0 + c + 3 * h + j + w by omega) rfl
  have g13 := (entryCont_sh_Vop (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + I0 + I1 + c + 2 * h + w) θ₀
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts rfl
      (show _ = A + E + F + I1 + c + 2 * h + w by omega)
  have g12 := (entryCont_sh_Vop (p := 2 * h + A + c + E + F) (x := D) (y := G) (f := ((D + G - I1) / 2)) (m := A + E + F + I1 + c + 2 * h + w) θ₀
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
  refine ((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).cast_counts (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jCutTop3, bandCross, aHalf_sq]
  rfl

end cont

section opening

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The network cut at `3̂` opened at the band `(124, 014)`: the costate on the band and its mirror strands, after the
left legs of the cup of `024` are taken to the right end. -/
noncomputable def net15jCut3Open (q : kˣ) (Z : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  nestCap q 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (net15jCutTop3 a J I * sh (J {0, 2, 4}) Z) * nestCup q 0 (J {0, 2, 4}) *
    (nestCup q ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4})) (J {2, 3, 4}) * nestCup q ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4})) (J {0, 2, 4}))

/-- The costate above the dumbbell of `3̂` with an operator in the cut is a word. -/
theorem isTLWord_net15jCutTop3_mul (q : kˣ) (hq : a ^ 2 = q) (hT : Net15jAdmissible J I)
    {Z : Module.End k (ModelSpace k)} (hZ : IsTLWord q (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) Z) :
    IsTLWord q (J {0, 2, 4} + ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}))) 0 (net15jCutTop3 a J I * sh (J {0, 2, 4}) Z) := by
  subst hq
  have hTop := isTLWord_net15jCutTop3 (k := k) a J I hT
  have hZ' : IsTLWord (a ^ 2) (J {0, 2, 4} + ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}))) (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) (sh (J {0, 2, 4}) Z) :=
    ((hZ.sh _).widen (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})).cast_counts (by omega) (by omega)
  exact hTop.mul hZ'

theorem isTLWord_net15jCut3Open (q : kˣ) (hq : a ^ 2 = q) (hT : Net15jAdmissible J I)
    {Z : Module.End k (ModelSpace k)} (hZ : IsTLWord q (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) Z) :
    IsTLWord q ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4})) 0 (net15jCut3Open a J I q Z) := by
  have hTw := isTLWord_net15jCutTop3_mul a J I q hq hT hZ
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  have g3 := isTLWord_nestCup (k := k) q (l := i + c + (i + c)) (m := i + c + (i + c)) le_rfl h
  have g2 := isTLWord_nestCup (k := k) q (l := i + c + (i + c)) (m := i + c + (i + c) + 2 * h) (by omega) j
  have g1 := isTLWord_nestCup (k := k) q (l := 0) (m := i + c + (i + c) + 2 * h + 2 * j) (Nat.zero_le _) h
  have g0 : IsTLWord q (i + c + (i + c) + 2 * h + 2 * j + 2 * h) (2 * h)
      (sh h (net15jCutTop3 a J I * sh h Z)) := ((hTw.sh h).widen h).cast_counts (by omega) (by omega)
  have gc := isTLWord_nestCap (k := k) q (l := 0) (m := 0) le_rfl h
  rw [zero_add] at gc
  unfold net15jCut3Open
  exact (((gc.mul g0).mul g1).mul (g2.mul g3))

/-- **The network cut at `3̂`, opened at the band of the lower legs**: for an operator `Z` from the lower legs to the
upper legs that absorbs the projector of `024` on its output, and any word `P` on the lower legs,
`⟨Cut3(Z · P)⟩ = ⟨L · P · N(0, n)⟩` with `L = net15jCut3Open Z`. -/
theorem closedVal_net15jCut3_eq_first_band (q : kˣ) (hq : a ^ 2 = q) (hT : Net15jAdmissible J I)
    (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal q) j ≠ 0) {Z P : Module.End k (ModelSpace k)}
    (hZ : IsTLWord q (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) Z)
    (hZp : jwAt q 0 (J {0, 2, 4}) * Z = Z) (hP : IsTLWord q (J {1, 2, 4} + J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4}) P) :
    closedVal (net15jCut3 a J I (Z * P)) =
      closedVal (net15jCut3Open a J I q Z * P * nestCup q 0 (J {1, 2, 4} + J {0, 1, 4})) := by
  have hTw := isTLWord_net15jCutTop3_mul a J I q hq hT hZ
  subst hq
  have hBot := isTLWord_net15jCutBot3 (k := k) a J
  have hrot := rot_net15jCutBot3 (k := k) a J
  unfold net15jCut3 net15jCut3Open
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  have hP' : IsTLWord (a ^ 2) (h + (i + c + (i + c + 2 * j + h))) (h + (i + c + (i + c + 2 * j + h))) (sh h P) :=
    ((hP.sh h).widen (i + c + 2 * j + h)).cast_counts (by omega) (by omega)
  have hB' : IsTLWord (a ^ 2) 0 (h + (i + c + (i + c + 2 * j + h))) (net15jCutBot3 a J : Module.End k (ModelSpace k)) :=
    hBot.cast_counts rfl (by omega)
  have hBw : IsTLWord (a ^ 2) 0 (h + (i + c + (i + c + 2 * j + h))) (sh h P * net15jCutBot3 a J) := hP'.mul hB'
  have hTp : net15jCutTop3 a J I * sh h Z * jwAt (a ^ 2) 0 h = net15jCutTop3 a J I * sh h Z := by
    have e1 : (jwAt (a ^ 2) h h : Module.End k (ModelSpace k)) * sh h Z = sh h Z := by
      rw [show (jwAt (a ^ 2) h h : Module.End k (ModelSpace k)) = sh h (jwAt (a ^ 2) 0 h) by rw [sh_jwAt, zero_add],
        ← sh_mul, hZp]
    rw [mul_assoc, ← jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Z, ← mul_assoc, net15jCutTop3_mul_jwAt a J I hd,
      mul_assoc, e1]
  have hPc : ∀ x, P * nestCup (a ^ 2) (i + c + (i + c)) x = nestCup (a ^ 2) (i + c + (i + c)) x * P := fun x => by
    have := hP.comm_sh (nestCup (a ^ 2) (i + c) x)
    rwa [sh_nestCup] at this
  have e0 : net15jCutTop3 a J I * sh h (Z * P) * net15jCutBot3 a J =
      net15jCutTop3 a J I * sh h Z * (sh h P * net15jCutBot3 a J) := by
    rw [sh_mul]; simp only [mul_assoc]
  rw [e0, ← closedVal_rot_band (a ^ 2) hd hBw hTw hTp, rot_sh_mul, hrot]
  have hPc' : ∀ x (Z' : Module.End k (ModelSpace k)), P * (nestCup (a ^ 2) (i + c + (i + c)) x * Z') =
      nestCup (a ^ 2) (i + c + (i + c)) x * (P * Z') := fun x Z' => by rw [← mul_assoc, hPc, mul_assoc]
  simp only [mul_assoc, hPc']

end opening

section opencont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- Continuity in the angle of the network cut at `3̂` and opened at the band of the lower legs. -/
theorem entryCont_net15jCut3Open (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) Z θ₀) :
    EntryCont ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4}) + w) w (fun θ => net15jCut3Open (aHalf θ) J I (qE θ) (Z θ)) θ₀ := by
  have hTc : ∀ w', EntryCont (J {0, 2, 4} + ((J {1, 2, 4} + J {0, 1, 4}) + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})) + w') w'
      (fun θ => (net15jCutTop3 (aHalf θ) J I * sh (J {0, 2, 4}) (Z θ) : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w' =>
    ((entryCont_net15jCutTop3 J I θ₀ w' hd hJ hI hT).cast_counts rfl (zero_add w')).mul
      (((hZc ((J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}) + w')).sh _).cast_counts (by omega) (by omega))
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}
  have g3 := entryCont_nestCup (l := i + c + (i + c)) (c := i + c + (i + c) + w) (by omega) θ₀ h
  have g2 := entryCont_nestCup (l := i + c + (i + c)) (c := i + c + (i + c) + w + 2 * h) (by omega) θ₀ j
  have g1 := (entryCont_nestCup (l := 0) (c := i + c + (i + c) + w + 2 * h + 2 * j) (Nat.zero_le _) θ₀ h)
  have g0 := ((hTc (w + h)).sh h).cast_counts (show _ = i + c + (i + c) + w + 2 * h + 2 * j + 2 * h by omega)
    (show _ = w + 2 * h by omega)
  have gc := entryCont_nestCap' (l := 0) (m := w) (Nat.zero_le _) θ₀ h
  exact (((gc.mul g0).mul g1).mul (g2.mul g3)).congr fun θ => rfl

end opencont

/-- **The projector pair of the lower legs of `3̂` fuses in place at the root of unity**, for a continuous family of
words `Z` from the lower legs to the upper legs that absorbs the projector of `024` on its output. -/
theorem closedVal_net15jCut3_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {0, 1, 4})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (Z θ))
    (hZp : ∀ θ, jwAt (qE θ) 0 (J {0, 2, 4}) * Z θ = Z θ)
    (hZc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) Z θ₀) :
    closedVal (net15jCut3 (aHalf θ₀) J I (Z θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ * closedVal (net15jCut3 (aHalf θ₀) J I
          (Z θ₀ * (Vop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i * Wop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i))) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hdh : ∀ j, j < J {0, 2, 4} → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hd j (by have := hJ {0, 2, 4}; omega)
  have hQ : IsTLWord (qE θ₀) (J {1, 2, 4} + J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4})
      (Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4})) := isTLWord_of_mem (Qab_mem _ _ _)
  rw [closedVal_net15jCut3_eq_first_band (aHalf θ₀) J I (qE θ₀) (aHalf_sq θ₀) hT hdh (hZ θ₀) (hZp θ₀) hQ]
  rw [closedVal_first_band_Qab_root (L := fun θ => net15jCut3Open (aHalf θ) J I (qE θ) (Z θ)) hθ₀ hr ha hb (hJ _)
    (hJ _) (fun θ => isTLWord_net15jCut3Open (aHalf θ) J I (qE θ) (aHalf_sq θ) hT (hZ θ))
    (fun w => entryCont_net15jCut3Open J I θ₀ w hd hJ' hI' hT hZc)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {0, 1, 4}); omega
  have hib : i ≤ J {0, 1, 4} := by have := min_le_right (J {1, 2, 4}) (J {0, 1, 4}); omega
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ₀) (p := 0) (m := J {1, 2, 4} + J {0, 1, 4} - 2 * i) hia hib (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ₀) (p := 0) (m := J {1, 2, 4} + J {0, 1, 4} - 2 * i) hia hib (by omega)
  rw [sh_zero_left, show J {1, 2, 4} + J {0, 1, 4} - 2 * i + 2 * i = J {1, 2, 4} + J {0, 1, 4} by omega] at hV
  rw [sh_zero_left, show J {1, 2, 4} + J {0, 1, 4} - 2 * i + 2 * i = J {1, 2, 4} + J {0, 1, 4} by omega] at hW
  rw [closedVal_net15jCut3_eq_first_band (aHalf θ₀) J I (qE θ₀) (aHalf_sq θ₀) hT hdh (hZ θ₀) (hZp θ₀) (hV.mul hW)]

end Lightlike.TV
