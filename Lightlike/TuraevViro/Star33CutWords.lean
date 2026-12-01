import Mathlib
import Lightlike.TuraevViro.Star33Cut
import Lightlike.TuraevViro.Star33OpenWord

/-!
# The opened and cut words of the 3-3 star are Temperley–Lieb words

* The cut words `net15jCut3R`, `net15jCut1R` and `net15jCut1RH` are words of the model from their lower legs to their
  upper legs (`isTLWord_net15jCut3R`, `isTLWord_net15jCut1R`, `isTLWord_net15jCut1RH`).
* The 15j network opened at the band of `1̂` is a word on that band (`isTLWord_net15jOpen1`), hence a Temperley–Lieb
  element (`net15jOpen1_mem`).
* Hypotheses: the ten vertices of the colouring are admissible.
* **Schur on the diagonal** (`Wop_mul_word_mul_Vop`): a word between a vertex and a dual vertex of the same channel
  `e` is its Markov trace over `Δ_e` times the projector `p_e`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Schur on the diagonal**: a word from `a + b` to `c + d` strands, between the vertex `V_i(a, b)` and the dual vertex
`W_j(c, d)` of the same channel `e`, is a multiple of the projector `p_e`, the multiple being its Markov trace over
`Δ_e`. -/
theorem Wop_mul_word_mul_Vop (q : kˣ) {a b c d i j e : ℕ} (hia : i ≤ a) (hib : i ≤ b) (hjc : j ≤ c) (hjd : j ≤ d)
    (hei : a + b - 2 * i = e) (hej : c + d - 2 * j = e) {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord q (a + b) (c + d) X) (hd : ∀ t, t < e → chebD (loopVal q) t ≠ 0) (hΔ : chebD (loopVal q) e ≠ 0) :
    Wop q c d j * X * Vop q a b i = (mtr q e (Wop q c d j * X * Vop q a b i) / chebD (loopVal q) e) • jwAt q 0 e := by
  have hV : IsTLWord q e (a + b) (Vop q a b i) := by
    have := isTLWord_sh_Vop q (p := 0) (x := a) (y := b) (f := i) (m := e) hia hib (by omega)
    rw [sh_zero_left] at this; exact this.cast_counts rfl (by omega)
  have hW : IsTLWord q (c + d) e (Wop q c d j) := by
    have := isTLWord_sh_Wop q (p := 0) (x := c) (y := d) (f := j) (m := e) hjc hjd (by omega)
    rw [sh_zero_left] at this; exact this.cast_counts (by omega) rfl
  have hZ := ((hW.mul hX).mul hV).mem_CSub
  obtain ⟨ε, -, hε⟩ := proj_absorb q hd hZ
  have hp : jwAt q 0 e * (Wop q c d j * X * Vop q a b i) = Wop q c d j * X * Vop q a b i := by
    have idem := jwAt_idem (k := k) q (le_refl e) hd
    rw [Wop, hej]; simp only [← mul_assoc, idem]
  rw [hp] at hε
  have htr : mtr q e (Wop q c d j * X * Vop q a b i) = ε * chebD (loopVal q) e := by
    rw [hε, mtr_smul, mtr_jwAt q hd]
  rw [htr, mul_div_cancel_right₀ _ hΔ, ← hε]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section cut

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The cut word at `3̂` is a word from its lower legs to its upper legs. -/
theorem isTLWord_net15jCut3R (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 1, 4} + J {1, 2, 4}) (J {0, 1, 2} + J {0, 2, 4}) (net15jCut3R a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jCut3R
  simp only [bandCross]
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
  have g11 : IsTLWord q (A + D + E + F + G + 2 * c + 2 * h + i) (A + D + E + F + G + 2 * c + 2 * h + i) (bundleX (a : k) (eA a) (h + A + c + F) (D) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + 2 * c + 2 * h + i) a (by omega)
  have g10 : IsTLWord q (A + D + E + F + G + 2 * c + 2 * h + i) (A + D + E + F + G + 2 * c + 2 * h + i) (bundleX (a : k) (eA a) (h + A + c) (F) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + 2 * c + 2 * h + i) a (by omega)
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

/-- The cut word at `1̂` is a word from its lower legs to its upper legs. -/
theorem isTLWord_net15jCut1R (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + J {2, 3, 4}) (J {0, 3, 4} + J {0, 2, 3}) (net15jCut1R a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jCut1R
  simp only [bandCross]
  have g21 : IsTLWord q (h + j) (2 * A + h + j) (nestCup q (j + h) (A)) :=
    (isTLWord_nestCup q (m := h + j) (by omega) (A)).cast_counts rfl (by omega)
  have g20 : IsTLWord q (2 * A + h + j) (2 * A + 2 * G + h + j) (nestCup q ((j + h) + 2 * A) (G)) :=
    (isTLWord_nestCup q (m := 2 * A + h + j) (by omega) (G)).cast_counts rfl (by omega)
  have g19 : IsTLWord q (2 * A + 2 * G + h + j) (2 * A + 2 * B + 2 * G + h + j) (nestCup q ((j + h) + A) (B)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * G + h + j) (by omega) (B)).cast_counts rfl (by omega)
  have g18 : IsTLWord q (2 * A + 2 * B + 2 * G + h + j) (2 * A + 2 * B + 2 * D + 2 * G + h + j) (nestCup q ((j + h) + A + B) (D)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * B + 2 * G + h + j) (by omega) (D)).cast_counts rfl (by omega)
  have g17 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G + h + j) (A + 2 * B + 2 * D + G + I4 + h + j) (sh ((j + h) + A + 2 * B + 2 * D) (Wop q (A) (G) ((A + G - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := (j + h) + A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g16 : IsTLWord q (A + 2 * B + 2 * D + G + I4 + h + j) (A + B + D + G + I2 + I4 + h + j) (sh ((j + h) + A) (Wop q (B) (D) ((B + D - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := (j + h) + A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g15 : IsTLWord q (A + B + D + G + I2 + I4 + h + j) (A + 2 * B + D + E + G + I2 + h + j) (sh ((j + h) + A + I2 + D + B) (Vop q (B) (E) ((B + E - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := (j + h) + A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g14 : IsTLWord q (A + 2 * B + D + E + G + I2 + h + j) (A + 2 * B + D + E + F + G + c + h + j) (sh ((j + h) + A) (Vop q (c) (F) ((c + F - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := (j + h) + A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + h + j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g13 : IsTLWord q (A + 2 * B + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (nestCap q ((j + h) + A + c + F + D) (B)) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + c + h + j) (by omega) (B)).cast_counts (by omega) rfl
  have g12 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX (a : k) (eA a) ((j + h) + A + c + F) (D) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c + h + j) a (by omega)
  have g11 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX (a : k) (eA a) ((j + h) + A + c) (F) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c + h + j) a (by omega)
  have g10 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + 3 * h + j) (nestCup q (j + h) (h)) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c + h + j) (by omega) (h)).cast_counts rfl (by omega)
  have g9 : IsTLWord q (A + D + E + F + G + c + 3 * h + j) (A + D + G + I0 + c + 3 * h + j) (sh ((j + h) + 2 * h + A + c) (Wop q (E) (F) ((E + F - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := (j + h) + 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + D + G + I0 + c + 3 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g8 : IsTLWord q (A + D + G + I0 + c + 3 * h + j) (D + G + I0 + I3 + c + 2 * h + j) (sh ((j + h) + h) (Wop q (h) (A) ((h + A - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := (j + h) + h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := D + G + I0 + I3 + c + 2 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g7 : IsTLWord q (D + G + I0 + I3 + c + 2 * h + j) (D + G + I0 + I3 + c + 4 * h + 3 * j) (nestCup q ((j + h) + (h + I3 + c + I0)) (j + h)) :=
    (isTLWord_nestCup q (m := D + G + I0 + I3 + c + 2 * h + j) (by omega) (j + h)).cast_counts rfl (by omega)
  have g6 : IsTLWord q (D + G + I0 + I3 + c + 4 * h + 3 * j) (D + G + I3 + c + 4 * h + i + 4 * j) (sh ((j + h) + h + I3 + c) (Vop q (i) (j) ((i + j - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := (j + h) + h + I3 + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := D + G + I0 + I3 + c + 4 * h + 3 * j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g5 : IsTLWord q (D + G + I3 + c + 4 * h + i + 4 * j) (D + G + 2 * c + 4 * h + 2 * i + 4 * j) (sh ((j + h) + h) (Vop q (i) (c) ((i + c - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := (j + h) + h) (x := i) (y := c) (f := ((i + c - I3) / 2)) (m := D + G + I3 + c + 4 * h + i + 4 * j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (D + G + 2 * c + 4 * h + 2 * i + 4 * j) (D + G + 4 * h + 2 * i + 4 * j) (nestCap q ((j + h) + h + i) (c)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * i + 4 * j) (by omega) (c)).cast_counts (by omega) rfl
  have g3 : IsTLWord q (D + G + 4 * h + 2 * i + 4 * j) (D + G + 4 * h + 2 * i + 2 * j) (nestCap q ((j + h) + h + 2 * i) (j)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * i + 2 * j) (by omega) (j)).cast_counts (by omega) rfl
  have g2 : IsTLWord q (D + G + 4 * h + 2 * i + 2 * j) (D + G + 4 * h + 2 * j) (nestCap q ((j + h) + h) (i)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * j) (by omega) (i)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (D + G + 4 * h + 2 * j) (D + G + 2 * h + 2 * j) (nestCap q (j + h) (h)) :=
    (isTLWord_nestCap q (m := D + G + 2 * h + 2 * j) (by omega) (h)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (D + G + 2 * h + 2 * j) (D + G) (nestCap q (0) (j + h)) :=
    (isTLWord_nestCap q (m := D + G) (by omega) (j + h)).cast_counts (by omega) rfl
  exact (((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21)

/-- The mirrored cut word at `1̂` is a word from its lower legs to its upper legs. -/
theorem isTLWord_net15jCut1RH (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + J {2, 3, 4}) (J {0, 3, 4} + J {0, 2, 3}) (net15jCut1RH a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jCut1RH
  simp only [bandCross]
  have g21 : IsTLWord q (h + j) (2 * A + h + j) (nestCup q (0) (A)) :=
    (isTLWord_nestCup q (m := h + j) (by omega) (A)).cast_counts rfl (by omega)
  have g20 : IsTLWord q (2 * A + h + j) (2 * A + 2 * G + h + j) (nestCup q (0) (G)) :=
    (isTLWord_nestCup q (m := 2 * A + h + j) (by omega) (G)).cast_counts rfl (by omega)
  have g19 : IsTLWord q (2 * A + 2 * G + h + j) (2 * A + 2 * B + 2 * G + h + j) (nestCup q (A + 2 * G) (B)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * G + h + j) (by omega) (B)).cast_counts rfl (by omega)
  have g18 : IsTLWord q (2 * A + 2 * B + 2 * G + h + j) (2 * A + 2 * B + 2 * D + 2 * G + h + j) (nestCup q (A + B + 2 * G) (D)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * B + 2 * G + h + j) (by omega) (D)).cast_counts rfl (by omega)
  have g17 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G + h + j) (A + 2 * B + 2 * D + G + I4 + h + j) (sh (G) (Wop q (G) (A) ((G + A - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := G) (x := G) (y := A) (f := ((G + A - I4) / 2)) (m := A + 2 * B + 2 * D + G + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g16 : IsTLWord q (A + 2 * B + 2 * D + G + I4 + h + j) (A + B + D + G + I2 + I4 + h + j) (sh (I4 + B + G + D) (Wop q (D) (B) ((D + B - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := I4 + B + G + D) (x := D) (y := B) (f := ((D + B - I2) / 2)) (m := A + B + D + G + I2 + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g15 : IsTLWord q (A + B + D + G + I2 + I4 + h + j) (A + 2 * B + D + E + G + I2 + h + j) (sh (G) (Vop q (E) (B) ((E + B - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := G) (x := E) (y := B) (f := ((E + B - I4) / 2)) (m := A + B + D + G + I2 + I4 + h + j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g14 : IsTLWord q (A + 2 * B + D + E + G + I2 + h + j) (A + 2 * B + D + E + F + G + c + h + j) (sh (2 * B + G + D + E) (Vop q (F) (c) ((F + c - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * B + G + D + E) (x := F) (y := c) (f := ((F + c - I2) / 2)) (m := A + 2 * B + D + E + G + I2 + h + j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g13 : IsTLWord q (A + 2 * B + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (nestCap q (G + E) (B)) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + c + h + j) (by omega) (B)).cast_counts (by omega) rfl
  have g12 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX (a : k) (eA a) (G) (E) (D)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c + h + j) a (by omega)
  have g11 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX (a : k) (eA a) (G + D) (E) (F)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c + h + j) a (by omega)
  have g10 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + 3 * h + j) (nestCup q (A + c + G + D + E + F) (h)) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c + h + j) (by omega) (h)).cast_counts rfl (by omega)
  have g9 : IsTLWord q (A + D + E + F + G + c + 3 * h + j) (A + D + G + I0 + c + 3 * h + j) (sh (G + D) (Wop q (F) (E) ((F + E - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := G + D) (x := F) (y := E) (f := ((F + E - I0) / 2)) (m := A + D + G + I0 + c + 3 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g8 : IsTLWord q (A + D + G + I0 + c + 3 * h + j) (D + G + I0 + I3 + c + 2 * h + j) (sh (I0 + c + G + D) (Wop q (A) (h) ((A + h - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := I0 + c + G + D) (x := A) (y := h) (f := ((A + h - I3) / 2)) (m := D + G + I0 + I3 + c + 2 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g7 : IsTLWord q (D + G + I0 + I3 + c + 2 * h + j) (D + G + I0 + I3 + c + 4 * h + 3 * j) (nestCup q (G + D) (h + j)) :=
    (isTLWord_nestCup q (m := D + G + I0 + I3 + c + 2 * h + j) (by omega) (h + j)).cast_counts rfl (by omega)
  have g6 : IsTLWord q (D + G + I0 + I3 + c + 4 * h + 3 * j) (D + G + I3 + c + 4 * h + i + 4 * j) (sh (G + 2 * h + D + 2 * j) (Vop q (j) (i) ((j + i - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := G + 2 * h + D + 2 * j) (x := j) (y := i) (f := ((j + i - I0) / 2)) (m := D + G + I0 + I3 + c + 4 * h + 3 * j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g5 : IsTLWord q (D + G + I3 + c + 4 * h + i + 4 * j) (D + G + 2 * c + 4 * h + 2 * i + 4 * j) (sh (c + G + 2 * h + D + i + 3 * j) (Vop q (c) (i) ((c + i - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := c + G + 2 * h + D + i + 3 * j) (x := c) (y := i) (f := ((c + i - I3) / 2)) (m := D + G + I3 + c + 4 * h + i + 4 * j) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (D + G + 2 * c + 4 * h + 2 * i + 4 * j) (D + G + 4 * h + 2 * i + 4 * j) (nestCap q (G + 2 * h + D + i + 3 * j) (c)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * i + 4 * j) (by omega) (c)).cast_counts (by omega) rfl
  have g3 : IsTLWord q (D + G + 4 * h + 2 * i + 4 * j) (D + G + 4 * h + 2 * i + 2 * j) (nestCap q (G + 2 * h + D + j) (j)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * i + 2 * j) (by omega) (j)).cast_counts (by omega) rfl
  have g2 : IsTLWord q (D + G + 4 * h + 2 * i + 2 * j) (D + G + 4 * h + 2 * j) (nestCap q (G + 2 * h + D + j) (i)) :=
    (isTLWord_nestCap q (m := D + G + 4 * h + 2 * j) (by omega) (i)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (D + G + 4 * h + 2 * j) (D + G + 2 * h + 2 * j) (nestCap q (G + h + D + j) (h)) :=
    (isTLWord_nestCap q (m := D + G + 2 * h + 2 * j) (by omega) (h)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (D + G + 2 * h + 2 * j) (D + G) (nestCap q (G + D) (h + j)) :=
    (isTLWord_nestCap q (m := D + G) (by omega) (h + j)).cast_counts (by omega) rfl
  exact (((((((((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14).mul g15).mul g16).mul g17).mul g18).mul g19).mul g20).mul g21)

/-- The bottom of the 15j network up to the bottom vertex of `1̂` is a word. -/
theorem isTLWord_net15jBot1 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (0) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4}) (net15jBot1 a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jBot1
  simp only []
  have g6 : IsTLWord q (0) (2 * h) (nestCup q (0) (h)) :=
    (isTLWord_nestCup q (m := 0) (by omega) (h)).cast_counts rfl (by omega)
  have g5 : IsTLWord q (2 * h) (2 * h + 2 * i) (nestCup q (h) (i)) :=
    (isTLWord_nestCup q (m := 2 * h) (by omega) (i)).cast_counts rfl (by omega)
  have g4 : IsTLWord q (2 * h + 2 * i) (2 * h + 2 * i + 2 * j) (nestCup q (h + 2 * i) (j)) :=
    (isTLWord_nestCup q (m := 2 * h + 2 * i) (by omega) (j)).cast_counts rfl (by omega)
  have g3 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * c + 2 * h + 2 * i + 2 * j) (nestCup q (h + i) (c)) :=
    (isTLWord_nestCup q (m := 2 * h + 2 * i + 2 * j) (by omega) (c)).cast_counts rfl (by omega)
  have g2 : IsTLWord q (2 * c + 2 * h + 2 * i + 2 * j) (I3 + c + 2 * h + i + 2 * j) (sh (h) (Wop q (i) (c) ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := h) (x := i) (y := c) (f := ((i + c - I3) / 2)) (m := I3 + c + 2 * h + i + 2 * j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g1 : IsTLWord q (I3 + c + 2 * h + i + 2 * j) (I0 + I3 + c + 2 * h + j) (sh (h + I3 + c) (Wop q (i) (j) ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := h + I3 + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := I0 + I3 + c + 2 * h + j) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have g0 : IsTLWord q (I0 + I3 + c + 2 * h + j) (I0 + I1 + I3 + c + h) (sh (h + I3 + c + I0) (Wop q (j) (h) ((j + h - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := h + I3 + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := I0 + I1 + I3 + c + h) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact ((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6)

/-- The top of the 15j network above the bottom vertex of `1̂` is a word. -/
theorem isTLWord_net15jTop1 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4}) (0) (net15jTop1 a J I : Module.End k (ModelSpace k)) := by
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
  unfold net15jTop1
  simp only [bandCross]
  have g14 : IsTLWord q (I0 + I1 + I3 + c + h) (A + I0 + I1 + c + 2 * h) (sh (h) (Vop q (h) (A) ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := I0 + I1 + I3 + c + h) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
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
  exact ((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul g12).mul g13).mul g14)

/-- **The 15j network opened at the band of `1̂` is a word** from the `I 1` strands of the band to themselves. -/
theorem isTLWord_net15jOpen1 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (I 1) (I 1) (net15jOpen1 a J I : Module.End k (ModelSpace k)) := by
  have hB := isTLWord_net15jBot1 (k := k) a J I hT
  have hTp := isTLWord_net15jTop1 (k := k) a J I hT
  unfold net15jOpen1
  have u : IsTLWord (a ^ 2) (I 1) (I 1 + 2 * I 1) (nestCup (a ^ 2) 0 (I 1)) :=
    isTLWord_nestCup (a ^ 2) (m := I 1) (Nat.zero_le _) (I 1)
  have b : IsTLWord (a ^ 2) (I 1 + 2 * I 1) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4} + I 1 + 2 * I 1) (sh (I 1) (net15jBot1 a J I)) :=
    ((hB.sh (I 1)).widen (2 * I 1)).cast_counts (by omega) rfl
  have cp : IsTLWord (a ^ 2) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4} + I 1 + 2 * I 1) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4} + I 1)
      (nestCap (a ^ 2) (I 1 + (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)) (I 1)) :=
    isTLWord_nestCap (a ^ 2) (m := I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4} + I 1) (by omega) (I 1)
  have t : IsTLWord (a ^ 2) (I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4} + I 1) (I 1) (sh (I 1) (net15jTop1 a J I)) :=
    (hTp.sh (I 1)).cast_counts (by omega) (by omega)
  exact ((t.mul cp).mul b).mul u

/-- **The 15j network opened at the band of `1̂` is a Temperley–Lieb element of `I 1` strands.** -/
theorem net15jOpen1_mem (hT : Net15jAdmissible J I) :
    net15jOpen1 a J I ∈ CSub (k := k) (a ^ 2) (I 1 - 1) :=
  (isTLWord_net15jOpen1 a J I hT).mem_CSub

end cut

end Lightlike.TV
