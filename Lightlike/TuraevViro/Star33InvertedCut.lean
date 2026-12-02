import Lightlike.TuraevViro.Star33GlueSchur
import Lightlike.TuraevViro.ModelFlipCut

/-!
# The inverted cut word of `1̂`

The cut word of the tetrahedron `1̂` with its crossings inverted, `net15jCut1RQ (a²) a⁻¹`, is the word that the
gluing along a tetrahedron between two 4-simplices of opposite orientation closes against (`conj_closedVal_net15j_eq_mirror`).
A bundle crossing with any coefficient is a word (`isTLWord_bundleX_coef`), and with the coefficient `a⁻¹` it has
continuous entries in the angle (`entryCont_bundleX_inv`). So the inverted cut word is a word from its lower legs to
its upper legs (`isTLWord_net15jCut1RQ`) with continuous entries (`entryCont_net15jCut1RQ_inv`), and the gluing at
`1̂` at the root of unity holds for it (`closedVal_net15jCut1_glue_root_inv`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A crossing with any coefficient lies in the Temperley–Lieb subalgebra of its two strands. -/
theorem cross_coef_mem (q : kˣ) (x : k) {m N : ℕ} (hm : m < N) : cross x (modelE q) m ∈ CSub q N := by
  unfold cross
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ ?_ _)
  exact Algebra.subset_adjoin ⟨m, hm, rfl⟩

theorem strandT_coef_mem (q : kˣ) (x : k) (s : ℕ) {N : ℕ} :
    ∀ n, s + n ≤ N → strandT x (modelE q) s n ∈ CSub q N
  | 0, _ => by simp [strandT]
  | n + 1, h => Subalgebra.mul_mem _ (strandT_coef_mem q x s n (by omega)) (cross_coef_mem q x (by omega))

theorem bundleX_coef_mem (q : kˣ) (x : k) (s m : ℕ) {N : ℕ} : ∀ n, s + m + n ≤ N + 1 → 0 < m →
    bundleX x (modelE q) s m n ∈ CSub q N
  | 0, _, _ => by simp [bundleX]
  | n + 1, h, hm => Subalgebra.mul_mem _ (strandT_coef_mem q x (s + n) m (by omega))
      (bundleX_coef_mem q x s m n (by omega) hm)

lemma bundleX_coef_zero_block (x : k) (q : kˣ) (s : ℕ) : ∀ n, bundleX x (modelE q) s 0 n = 1
  | 0 => by simp [bundleX]
  | n + 1 => by simp [bundleX, strandT, bundleX_coef_zero_block x q s n]

/-- **A bundle crossing with any coefficient is a word.** -/
theorem isTLWord_bundleX_coef (q : kˣ) (x : k) {s m' n' m : ℕ} (h : s + m' + n' ≤ m) :
    IsTLWord q m m (bundleX x (modelE q) s m' n') := by
  rcases Nat.eq_zero_or_pos m' with h0 | hpos
  · rw [h0, bundleX_coef_zero_block]; exact IsTLWord.one m
  · exact isTLWord_of_mem (bundleX_coef_mem q x s m' n' (by omega) hpos)

end Lightlike.TemperleyLieb

namespace Lightlike.TV

section cont

lemma entryCont_cross_inv {N j : ℕ} (hj : j + 2 ≤ N) (θ₀ : ℝ) :
    EntryCont N N (fun θ => (cross (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) j : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => (cross (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) j : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      ((aHalf θ : ℂˣ) : ℂ)⁻¹ • (1 : Module.End ℂ (ModelSpace ℂ)) + ((aHalf θ : ℂˣ) : ℂ) • modelE (qE θ) j := by
    funext θ; simp only [cross, Units.val_inv_eq_inv_val, inv_inv]
  rw [e]
  exact ((EntryCont.one N θ₀).smul continuous_coe_aHalf_inv.continuousAt).add
    ((entryCont_modelE hj θ₀).smul continuous_coe_aHalf.continuousAt)

lemma entryCont_strandT_inv {N : ℕ} (θ₀ : ℝ) (s : ℕ) : ∀ n, s + n + 1 ≤ N →
    EntryCont N N (fun θ => (strandT (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s n : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => (strandT (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s (n + 1) : Module.End ℂ (ModelSpace ℂ))) =
        fun θ => strandT (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s n *
          cross (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) (s + n) := rfl
    rw [e]; exact (ih (by omega)).mul (entryCont_cross_inv (by omega) θ₀)

/-- **A bundle crossing with the inverse coefficient has continuous entries.** -/
lemma entryCont_bundleX_inv {N : ℕ} (θ₀ : ℝ) (s m : ℕ) : ∀ n, s + m + n ≤ N →
    EntryCont N N (fun θ => (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s m n : Module.End ℂ (ModelSpace ℂ)))
      θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s m (n + 1) :
        Module.End ℂ (ModelSpace ℂ))) = fun θ => strandT (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) (s + n) m *
          bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) s m n := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact (EntryCont.one N θ₀).mul (ih (by omega))
    · exact (entryCont_strandT_inv θ₀ (s + n) m (by omega)).mul (ih (by omega))

end cont

section word

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The inverted cut word of `1̂` is a word** from its lower legs to its upper legs, for any crossing
coefficient. -/
theorem isTLWord_net15jCut1RQ (q : kˣ) (x : k) (hT : Net15jAdmissible J I) :
    IsTLWord q (J {0, 2, 4} + J {2, 3, 4}) (J {0, 3, 4} + J {0, 2, 3}) (net15jCut1RQ q x J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15jCut1RQ
  dsimp only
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
  have g12 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX x (modelE q) ((j + h) + A + c + F) (D) (E)) :=
    isTLWord_bundleX_coef q x (m := A + D + E + F + G + c + h + j) (by omega)
  have g11 : IsTLWord q (A + D + E + F + G + c + h + j) (A + D + E + F + G + c + h + j) (bundleX x (modelE q) ((j + h) + A + c) (F) (E)) :=
    isTLWord_bundleX_coef q x (m := A + D + E + F + G + c + h + j) (by omega)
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

end word

section contword

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- **Continuity in the angle of the inverted cut word of `1̂`**: crossings with the coefficient `a⁻¹`. -/
theorem entryCont_net15jCut1RQ_inv (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + J {2, 3, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jCut1RQ (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g12 := entryCont_bundleX_inv (N := A + D + E + F + G + c + h + j + w) θ₀ ((j + h) + A + c + F) (D) (E) (by omega)
  have g11 := entryCont_bundleX_inv (N := A + D + E + F + G + c + h + j + w) θ₀ ((j + h) + A + c) (F) (E) (by omega)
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
  simp only [net15jCut1RQ]
  rfl

end contword

/-- **Gluing along the tetrahedron `1̂` at the root of unity, against the inverted cut word** of a second colouring
`(J', I')` whose lower and upper legs have the strand counts of the host's slot. -/
theorem closedVal_net15jCut1_glue_root_inv {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {2, 3, 4}) (hb : 1 ≤ J {0, 2, 4}) (hc : 1 ≤ J {0, 3, 4})
    (hd' : 1 ≤ J {0, 2, 3}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (hn : J' {0, 2, 4} + J' {2, 3, 4} = J {2, 3, 4} + J {0, 2, 4})
    (hm : J' {0, 3, 4} + J' {0, 2, 3} = J {0, 3, 4} + J {0, 2, 3}) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) *
      net15jCut1RQ (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) J' I' * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
              (net15jCut1RQ (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) J' I') i *
            closedVal (net15jCut1 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ'' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hI'' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  exact closedVal_net15jCut1_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd'
    (X := fun θ => net15jCut1RQ (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) J' I')
    (fun θ => (isTLWord_net15jCut1RQ J' I' (qE θ) _ hT').cast_counts hn hm)
    (fun w => (entryCont_net15jCut1RQ_inv J' I' θ₀ w hd hJ'' hI'' hT').cast_counts (by rw [hn]) (by rw [hm]))

end Lightlike.TV
