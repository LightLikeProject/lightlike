import Lightlike.TuraevViro.Star33BeforeJoinFinal
import Lightlike.TuraevViro.Star33AfterMirror
import Lightlike.TemperleyLieb.ChannelVanish

/-!
# The joined word before the 3-3 move vanishes when no colouring of `0123` and `012` admits the glued host

The joined word `⟨T'' · sh_s Q(x, y) · B''⟩` of the star around `012` (`star33JoinBefore` without its gate) is `0` at
`q = e^{-iπ/r}` for every colouring within the level whose 18 boundary triads are admissible (`star33BeforeBdry`: the
six triads away from the slots and from the faces `012`, `0123` in each of the 4-simplices `01245`, `01235`, `01234`)
and for which no colouring of `0123` and `012` admits the glued host (`star33JoinWord_eq_zero`).

* The costate `star33DumbTW` and the state `star33DumbBW` are words with continuous entries in the angle away from the
  slots (`isTLWord_cut1RState0W_off`, `entryCont_cut1RState0W_off`, `isTLWord_cut01DumbTW_off`,
  `entryCont_cut01DumbTW_off`: the proofs of the full statements read only the triads of `Net15jAdmOff1` and
  `Net15jAdmOff01`), so the bundle `(x, y)` fuses at the root (`closedVal_star33DumbW_Qab_off`).
* With the boundary triads, every colour `e` of `0123` and `w` of `012` admissible at the two dumbbells gives a
  colouring admissible away from the slots (`star33BeforeAdmOff_of_bdry`); a channel `e` with no `w` admitting the
  glued host then vanishes as in `closedVal_star33DumbW_channel_eq_zero`
  (`closedVal_star33DumbW_channel_eq_zero_bdry`).
* Both steps are instances of the general vanishing of a pair projector that fuses only into vanishing channels
  (`Lightlike.TemperleyLieb.eq_zero_of_fusion_channels`, `Lightlike.TemperleyLieb.eq_zero_of_fusion_colours`): the
  channels `w` of `Q(g, e)` by index, the channels `e` of `Q(x, y)` by colour.
* The boundary triads hold for every colouring that admits the glued host (`star33BeforeBdry_of_joinAdm`) and are
  invariant under the mirror `v ↦ 5 - v` (`star33BeforeBdry_mirror`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

section dumbWOff

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state `cut1RState0W` is a word from `w` strands to `024 + 124 + (123 + 134) + (034 + 023) + w`, for a colouring
admissible away from the tetrahedron `1`. -/
theorem isTLWord_cut1RState0W_off {k : Type*} [Field k] (q : kˣ) (x : k) (hT : Net15jAdmOff1 J I) (w : ℕ) :
    IsTLWord q w (J {0, 2, 4} + J {1, 2, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (cut1RState0W J I q x : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold cut1RState0W cut1RStateBotW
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
  have g14 := (isTLWord_sh_Wop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + E + F + G + c + h + I3 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g15 := (isTLWord_sh_Vop q (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + E + F + G + c + h + I3 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = D + E + F + G + 2 * c + h + i + w by omega)
  have g16 := (isTLWord_nestCap q (l := h + i) (m := h + i + (E + F) + (D + G) + w) (by omega) c).cast_counts
    (show _ = D + E + F + G + 2 * c + h + i + w by omega) rfl
  exact ((((((((((((((g16.mul g15).mul g14).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1)

/-- **Continuity in the angle of the state `cut1RState0W`**, away from the tetrahedron `1`. -/
theorem entryCont_cut1RState0W_off {N : ℕ} (θ₀ : ℝ) (cf : ℝ → ℂ)
    (hX : ∀ s m n M, s + m + n ≤ M → EntryCont M M (fun θ => bundleX (cf θ) (modelE (qE θ)) s m n) θ₀)
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hT : Net15jAdmOff1 J I) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + J {1, 2, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => (cut1RState0W J I (qE θ) (cf θ) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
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
  have g14 := (entryCont_sh_Wop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + E + F + G + c + h + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g15 := (entryCont_sh_Vop (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + E + F + G + c + h + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = D + E + F + G + 2 * c + h + i + w by omega)
  have g16 := (entryCont_nestCap' (l := h + i) (m := h + i + (E + F) + (D + G) + w) (by omega) θ₀ c).cast_counts
    (show _ = D + E + F + G + 2 * c + h + i + w by omega) rfl
  refine ((((((((((((((g16.mul g15).mul g14).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1).congr (fun θ => ?_)
  simp only [cut1RState0W, cut1RStateBotW, mul_assoc]
  rfl

/-- The costate `cut01DumbTW` is a word from `024 + g + (x + y) + (034 + 023)` strands to none (`g = JC 124`,
`x = JC 123`, `y = JC 134`), for a host admissible away from its tetrahedra `0, 1` and a guest away from `1`. -/
theorem isTLWord_cut01DumbTW_off (θ : ℝ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (hT : Net15jAdmOff01 J I) (hTC : Net15jAdmOff1 JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4}) :
    IsTLWord (qE θ) (J {0, 2, 4} + JC {1, 2, 4} + (JC {1, 2, 3} + JC {1, 3, 4}) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbTW (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  have hS := isTLWord_cut1RState0W_off JC IC (qE θ) (aHalf θ : ℂ) hTC 0
  rw [e₁, e₃, e₄] at hS
  have hR := (hS.cast_counts rfl
    (show _ = J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3}) by omega)).reflect
  rw [reflectOp_zero, mul_one] at hR
  have x1 := isTLWord_jwAt (qE θ) (s := 0) (n := hh) (m := hh + g + x + y) (by omega)
  have x2 := (hR.widen (hh + g + x + y)).cast_counts (zero_add _)
    (show _ = J {1, 3, 4} + J {1, 2, 3} + 2 * (y + x + (g + hh)) by omega)
  have x3 := isTLWord_nestCap (qE θ) (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3}) le_rfl
    (y + x + (g + hh))
  have x4 := isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := J {1, 3, 4} + J {1, 2, 3})
    (by omega)
  have hX := (((x4.mul x3).mul x2).mul x1).widen t
  have hA := ((isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := t) le_rfl).sh U).widen 0
  have f3 := (((hA.cast_counts (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)
    (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)).mul hX).sh P0).cast_counts
    (show _ = P0 + hh + (g + x + y) + t by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by omega)
  have f4 := isTLWord_net15jCutTop01_off (k := ℂ) (aHalf θ) J I hT
  rw [aHalf_sq] at f4
  have f2 := ((isTLWord_host0E (k := ℂ) (aHalf θ) J I h3 (g + x + y + t)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + x + y) + t by omega) (show _ = P0 + hh + (g + x + y) + t by omega)
  rw [aHalf_sq] at f2
  have f1 := isTLWord_jwAt (qE θ) (s := 0) (n := J {0, 2, 4}) (m := J {0, 2, 4} + (g + x + y) + t) (by omega)
  have f0 := isTLWord_jwAt (qE θ) (s := J {0, 2, 4}) (n := g) (m := J {0, 2, 4} + (g + x + y) + t) (by omega)
  have := ((((f4.mul f3).mul f2).mul f1).mul f0).cast_counts
    (show _ = J {0, 2, 4} + g + (x + y) + t by omega) rfl
  unfold cut01DumbTW
  simpa only [mul_assoc] using this

/-- **Continuity in the angle of the costate `cut01DumbTW`**, on every window, for a host admissible away from its
tetrahedra `0, 1` and a guest away from `1`. -/
theorem entryCont_cut01DumbTW_off (θ₀ : ℝ) {N : ℕ} (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (hT : Net15jAdmOff01 J I) (hTC : Net15jAdmOff1 JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hJC : ∀ s, JC s ≤ N) (hIC : ∀ m, IC m ≤ N) (w : ℕ) :
    EntryCont (J {0, 2, 4} + JC {1, 2, 4} + (JC {1, 2, 3} + JC {1, 3, 4}) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbTW (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) θ₀ := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  have b1 := hJ {0, 2, 4}; have b2 := hJ {1, 2, 4}; have b3 := hJ {1, 2, 3}; have b4 := hJ {1, 3, 4}
  have b5 := hJ {0, 3, 4}; have b6 := hJ {0, 2, 3}; have b7 := hJC {1, 2, 4}
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  set M := J {1, 3, 4} + J {1, 2, 3}
  have x1 := entryCont_jwAt (n := hh + g + x + y + (t + w)) (s := 0) θ₀ hh (by omega) (fun j hj => hd j (by omega))
  have x2 := (entryCont_reflectOp _ (hh + g + x + y + (t + w)) θ₀).mul
    (entryCont_cut1RState0W_off JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd hJC hIC
      hTC
      (hh + g + x + y + (t + w)))
  rw [e₁, e₃, e₄] at x2
  have x3 := entryCont_nestCap' (l := M) (m := M + (t + w)) (by omega) θ₀ (y + x + (g + hh))
  have x4 := entryCont_sh_Qab θ₀ (u := 0) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := M + (t + w)) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have hX := (((x4.mul x3).cast_counts (show _ = hh + g + x + y + M + hh + g + x + y + (t + w) by omega) rfl).mul
    (x2.cast_counts rfl (show _ = hh + g + x + y + M + hh + g + x + y + (t + w) by omega))).mul x1
  have hA := entryCont_sh_Qab θ₀ (u := U) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := U + t + w) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have f3 := ((hA.mul (hX.cast_counts rfl (show _ = U + t + w by omega))).sh P0).cast_counts
    (show _ = P0 + hh + (g + x + y) + t + w by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w by omega)
  have f4 := entryCont_net15jCutTop01_off J I θ₀ hd hJ hI hT w
  have f2 := ((entryCont_host0E θ₀ J I h3 hd hJ hI (g + x + y + t + w)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + x + y) + t + w by omega) (show _ = P0 + hh + (g + x + y) + t + w by omega)
  have f1 := entryCont_jwAt (n := J {0, 2, 4} + (g + x + y) + t + w) (s := 0) θ₀ (J {0, 2, 4}) (by omega)
    (fun j hj => hd j (by omega))
  have f0 := entryCont_jwAt (n := J {0, 2, 4} + (g + x + y) + t + w) (s := J {0, 2, 4}) θ₀ g (by omega)
    (fun j hj => hd j (by omega))
  have key := ((((f4.mul f3).mul f2).mul f1).mul f0).cast_counts
    (show _ = J {0, 2, 4} + g + (x + y) + t + w by omega) rfl
  refine key.congr (fun θ => ?_)
  simp only [cut01DumbTW, sh_zero_left, mul_assoc]
  rw [show hh + JC {1, 2, 4} + (JC {1, 2, 3} + JC {1, 3, 4}) + (J {1, 3, 4} + J {1, 2, 3}) =
    J {1, 2, 4} + JC {1, 2, 4} + JC {1, 2, 3} + JC {1, 3, 4} + (J {1, 3, 4} + J {1, 2, 3}) by omega]

end dumbWOff

section bdry

variable {r : ℕ}

/-- **The boundary triads of the star before the 3-3 move**: in each of the 4-simplices `01245`, `01235`, `01234`, the
six triads away from its tetrahedra `3̂` and `4̂` (the slots `0125`, `0124` and the faces `012`, `0123`). -/
def star33BeforeBdry (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  Net15jQAdmOff34 r (locCol v01245 c) (locTet v01245 c) ∧ Net15jQAdmOff34 r (locCol v01235 c) (locTet v01235 c) ∧
    Net15jQAdmOff34 r (locCol v01234 c) (locTet v01234 c)

/-- **A colouring some recolouring of which at `0123` and `012` admits the glued host has its boundary triads**: they
read neither `0123` nor `012`. -/
theorem star33BeforeBdry_of_joinAdm {r : ℕ} {c : Finset (Fin 6) → ℕ} (h : star33JoinAdm r c) :
    star33BeforeBdry r c := by
  obtain ⟨e, -, w, -, oA, oB, oC, -, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa (config := {decide := true}) only [Net15jQAdmOff34, locCol, locTet, star33ColB1, Function.update_apply,
      v01245, ↓reduceIte] using oA
  · obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := oB
    simpa (config := {decide := true}) only [Net15jQAdmOff34, locCol, locTet, star33ColB1, Function.update_apply,
      v01235, ↓reduceIte] using (⟨b1, b2, b3, b4, b5, b6⟩ : Net15jQAdmOff34 r _ _)
  · obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := oC
    simpa (config := {decide := true}) only [Net15jQAdmOff34, locCol, locTet, star33ColB1, Function.update_apply,
      v01234, ↓reduceIte] using (⟨b1, b2, b3, b4, b5, b6⟩ : Net15jQAdmOff34 r _ _)

/-- **The boundary triads give the admissibility away from the slots** of every recolouring `star33ColB1 c e w` with
`(x, y, e)` and `(g, e, w)` admissible (`x, y, g = c {1, 2, 3}, c {0, 1, 3}, c {0, 2, 3}`). -/
theorem star33BeforeAdmOff_of_bdry {c : Finset (Fin 6) → ℕ} {e w : ℕ} (hB : star33BeforeBdry r c)
    (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e) (hgw : qAdm r (c {0, 2, 3}) e w) :
    star33BeforeAdmOff r (star33ColB1 c e w) := by
  obtain ⟨oA, oB, oC⟩ := hB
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
  · simp (config := {decide := true}) only [Net15jQAdmOff34, Net15jQAdmOff3, locCol, locTet, star33ColB1,
      Function.update_apply, v01235, ↓reduceIte, i1, i2, i3] at oB ⊢
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := oB
    exact ⟨b1, b2, b3, b4, b5, b6, (by unfold qAdm Lightlike.Pentagon.Tri at hxy ⊢; omega),
      (by unfold qAdm Lightlike.Pentagon.Tri at hgw ⊢; omega)⟩
  · simp (config := {decide := true}) only [Net15jQAdmOff34, Net15jQAdmOff3, locCol, locTet, star33ColB1,
      Function.update_apply, v01234, ↓reduceIte, j1, j2, j3] at oC ⊢
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := oC
    exact ⟨b1, b2, b3, b4, b5, b6, (by unfold qAdm Lightlike.Pentagon.Tri at hxy ⊢; omega),
      (by unfold qAdm Lightlike.Pentagon.Tri at hgw ⊢; omega)⟩

/-- With the boundary triads and a colour at each of the two slots, the recolouring `star33ColB1 c e w` admits the
glued host. -/
theorem star33BeforeAdm_of_bdry {c : Finset (Fin 6) → ℕ} {e w : ℕ} (hB : star33BeforeBdry r c)
    (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e) (hgw : qAdm r (c {0, 2, 3}) e w)
    (hs1 : ∃ z, star33BSlot1 r (star33ColB1 c e w) z) (hs0 : ∃ y, star33BSlot0 r (star33ColB1 c e w) y) :
    star33BeforeAdm r (star33ColB1 c e w) := by
  obtain ⟨oA, oB, oC⟩ := star33BeforeAdmOff_of_bdry hB hxy hgw
  exact ⟨oA, oB, oC, hs1, hs0⟩

end bdry

section mirror

/-- **The boundary triads one by one**: the 18 triads of `star33BeforeBdry`, in the faces of the six vertices. -/
theorem star33BeforeBdry_iff (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33BeforeBdry r c ↔
      qAdm r (c {1, 2, 5}) (c {2, 4, 5}) (c {1, 2, 4, 5}) ∧ qAdm r (c {2, 4, 5}) (c {0, 2, 5}) (c {0, 2, 4, 5}) ∧
      qAdm r (c {1, 2, 4}) (c {1, 4, 5}) (c {1, 2, 4, 5}) ∧ qAdm r (c {0, 4, 5}) (c {0, 2, 4}) (c {0, 2, 4, 5}) ∧
      qAdm r (c {0, 1, 5}) (c {1, 4, 5}) (c {0, 1, 4, 5}) ∧ qAdm r (c {0, 1, 4}) (c {0, 4, 5}) (c {0, 1, 4, 5}) ∧
      qAdm r (c {1, 2, 5}) (c {2, 3, 5}) (c {1, 2, 3, 5}) ∧ qAdm r (c {2, 3, 5}) (c {0, 2, 5}) (c {0, 2, 3, 5}) ∧
      qAdm r (c {1, 2, 3}) (c {1, 3, 5}) (c {1, 2, 3, 5}) ∧ qAdm r (c {0, 3, 5}) (c {0, 2, 3}) (c {0, 2, 3, 5}) ∧
      qAdm r (c {0, 1, 5}) (c {1, 3, 5}) (c {0, 1, 3, 5}) ∧ qAdm r (c {0, 1, 3}) (c {0, 3, 5}) (c {0, 1, 3, 5}) ∧
      qAdm r (c {1, 2, 4}) (c {2, 3, 4}) (c {1, 2, 3, 4}) ∧ qAdm r (c {2, 3, 4}) (c {0, 2, 4}) (c {0, 2, 3, 4}) ∧
      qAdm r (c {1, 2, 3}) (c {1, 3, 4}) (c {1, 2, 3, 4}) ∧ qAdm r (c {0, 3, 4}) (c {0, 2, 3}) (c {0, 2, 3, 4}) ∧
      qAdm r (c {0, 1, 4}) (c {1, 3, 4}) (c {0, 1, 3, 4}) ∧ qAdm r (c {0, 1, 3}) (c {0, 3, 4}) (c {0, 1, 3, 4}) := by
  have i0 : (Finset.image v01245 {0, 1, 3}) = ({0, 1, 4} : Finset (Fin 6)) := by decide
  have i1 : (Finset.image v01245 {0, 1, 4}) = ({0, 1, 5} : Finset (Fin 6)) := by decide
  have i2 : (Finset.image v01245 {0, 2, 3}) = ({0, 2, 4} : Finset (Fin 6)) := by decide
  have i3 : (Finset.image v01245 {0, 2, 4}) = ({0, 2, 5} : Finset (Fin 6)) := by decide
  have i4 : (Finset.image v01245 {0, 3, 4}) = ({0, 4, 5} : Finset (Fin 6)) := by decide
  have i5 : (Finset.image v01245 {1, 2, 3}) = ({1, 2, 4} : Finset (Fin 6)) := by decide
  have i6 : (Finset.image v01245 {1, 2, 4}) = ({1, 2, 5} : Finset (Fin 6)) := by decide
  have i7 : (Finset.image v01245 {1, 3, 4}) = ({1, 4, 5} : Finset (Fin 6)) := by decide
  have i8 : (Finset.image v01245 {2, 3, 4}) = ({2, 4, 5} : Finset (Fin 6)) := by decide
  have i9 : (Finset.image v01245 (Finset.univ.erase (0 : Fin 5))) = ({1, 2, 4, 5} : Finset (Fin 6)) := by decide
  have i10 : (Finset.image v01245 (Finset.univ.erase (1 : Fin 5))) = ({0, 2, 4, 5} : Finset (Fin 6)) := by decide
  have i11 : (Finset.image v01245 (Finset.univ.erase (2 : Fin 5))) = ({0, 1, 4, 5} : Finset (Fin 6)) := by decide
  have i12 : (Finset.image v01235 {0, 1, 3}) = ({0, 1, 3} : Finset (Fin 6)) := by decide
  have i13 : (Finset.image v01235 {0, 1, 4}) = ({0, 1, 5} : Finset (Fin 6)) := by decide
  have i14 : (Finset.image v01235 {0, 2, 3}) = ({0, 2, 3} : Finset (Fin 6)) := by decide
  have i15 : (Finset.image v01235 {0, 2, 4}) = ({0, 2, 5} : Finset (Fin 6)) := by decide
  have i16 : (Finset.image v01235 {0, 3, 4}) = ({0, 3, 5} : Finset (Fin 6)) := by decide
  have i17 : (Finset.image v01235 {1, 2, 3}) = ({1, 2, 3} : Finset (Fin 6)) := by decide
  have i18 : (Finset.image v01235 {1, 2, 4}) = ({1, 2, 5} : Finset (Fin 6)) := by decide
  have i19 : (Finset.image v01235 {1, 3, 4}) = ({1, 3, 5} : Finset (Fin 6)) := by decide
  have i20 : (Finset.image v01235 {2, 3, 4}) = ({2, 3, 5} : Finset (Fin 6)) := by decide
  have i21 : (Finset.image v01235 (Finset.univ.erase (0 : Fin 5))) = ({1, 2, 3, 5} : Finset (Fin 6)) := by decide
  have i22 : (Finset.image v01235 (Finset.univ.erase (1 : Fin 5))) = ({0, 2, 3, 5} : Finset (Fin 6)) := by decide
  have i23 : (Finset.image v01235 (Finset.univ.erase (2 : Fin 5))) = ({0, 1, 3, 5} : Finset (Fin 6)) := by decide
  have i24 : (Finset.image v01234 {0, 1, 3}) = ({0, 1, 3} : Finset (Fin 6)) := by decide
  have i25 : (Finset.image v01234 {0, 1, 4}) = ({0, 1, 4} : Finset (Fin 6)) := by decide
  have i26 : (Finset.image v01234 {0, 2, 3}) = ({0, 2, 3} : Finset (Fin 6)) := by decide
  have i27 : (Finset.image v01234 {0, 2, 4}) = ({0, 2, 4} : Finset (Fin 6)) := by decide
  have i28 : (Finset.image v01234 {0, 3, 4}) = ({0, 3, 4} : Finset (Fin 6)) := by decide
  have i29 : (Finset.image v01234 {1, 2, 3}) = ({1, 2, 3} : Finset (Fin 6)) := by decide
  have i30 : (Finset.image v01234 {1, 2, 4}) = ({1, 2, 4} : Finset (Fin 6)) := by decide
  have i31 : (Finset.image v01234 {1, 3, 4}) = ({1, 3, 4} : Finset (Fin 6)) := by decide
  have i32 : (Finset.image v01234 {2, 3, 4}) = ({2, 3, 4} : Finset (Fin 6)) := by decide
  have i33 : (Finset.image v01234 (Finset.univ.erase (0 : Fin 5))) = ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
  have i34 : (Finset.image v01234 (Finset.univ.erase (1 : Fin 5))) = ({0, 2, 3, 4} : Finset (Fin 6)) := by decide
  have i35 : (Finset.image v01234 (Finset.univ.erase (2 : Fin 5))) = ({0, 1, 3, 4} : Finset (Fin 6)) := by decide
  simp only [star33BeforeBdry, Net15jQAdmOff34, locCol, locTet, and_assoc, i0, i1, i2, i3, i4,
    i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28,
    i29, i30, i31, i32, i33, i34, i35]

/-- **The boundary triads are invariant under the mirror** `v ↦ 5 - v` of the six vertices: the mirror permutes
the 18 triads, exchanging the two triangles of some of them. -/
theorem star33BeforeBdry_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33BeforeBdry r (star33Mirror c) ↔ star33BeforeBdry r c := by
  have m0 : (Finset.image Fin.rev ({0, 1, 3} : Finset (Fin 6))) = {2, 4, 5} := by decide
  have m1 : (Finset.image Fin.rev ({0, 1, 4} : Finset (Fin 6))) = {1, 4, 5} := by decide
  have m2 : (Finset.image Fin.rev ({0, 1, 5} : Finset (Fin 6))) = {0, 4, 5} := by decide
  have m3 : (Finset.image Fin.rev ({0, 2, 3} : Finset (Fin 6))) = {2, 3, 5} := by decide
  have m4 : (Finset.image Fin.rev ({0, 2, 4} : Finset (Fin 6))) = {1, 3, 5} := by decide
  have m5 : (Finset.image Fin.rev ({0, 2, 5} : Finset (Fin 6))) = {0, 3, 5} := by decide
  have m6 : (Finset.image Fin.rev ({0, 3, 4} : Finset (Fin 6))) = {1, 2, 5} := by decide
  have m7 : (Finset.image Fin.rev ({0, 3, 5} : Finset (Fin 6))) = {0, 2, 5} := by decide
  have m8 : (Finset.image Fin.rev ({0, 4, 5} : Finset (Fin 6))) = {0, 1, 5} := by decide
  have m9 : (Finset.image Fin.rev ({1, 2, 3} : Finset (Fin 6))) = {2, 3, 4} := by decide
  have m10 : (Finset.image Fin.rev ({1, 2, 4} : Finset (Fin 6))) = {1, 3, 4} := by decide
  have m11 : (Finset.image Fin.rev ({1, 2, 5} : Finset (Fin 6))) = {0, 3, 4} := by decide
  have m12 : (Finset.image Fin.rev ({1, 3, 4} : Finset (Fin 6))) = {1, 2, 4} := by decide
  have m13 : (Finset.image Fin.rev ({1, 3, 5} : Finset (Fin 6))) = {0, 2, 4} := by decide
  have m14 : (Finset.image Fin.rev ({1, 4, 5} : Finset (Fin 6))) = {0, 1, 4} := by decide
  have m15 : (Finset.image Fin.rev ({2, 3, 4} : Finset (Fin 6))) = {1, 2, 3} := by decide
  have m16 : (Finset.image Fin.rev ({2, 3, 5} : Finset (Fin 6))) = {0, 2, 3} := by decide
  have m17 : (Finset.image Fin.rev ({2, 4, 5} : Finset (Fin 6))) = {0, 1, 3} := by decide
  have m18 : (Finset.image Fin.rev ({0, 1, 3, 4} : Finset (Fin 6))) = {1, 2, 4, 5} := by decide
  have m19 : (Finset.image Fin.rev ({0, 1, 3, 5} : Finset (Fin 6))) = {0, 2, 4, 5} := by decide
  have m20 : (Finset.image Fin.rev ({0, 1, 4, 5} : Finset (Fin 6))) = {0, 1, 4, 5} := by decide
  have m21 : (Finset.image Fin.rev ({0, 2, 3, 4} : Finset (Fin 6))) = {1, 2, 3, 5} := by decide
  have m22 : (Finset.image Fin.rev ({0, 2, 3, 5} : Finset (Fin 6))) = {0, 2, 3, 5} := by decide
  have m23 : (Finset.image Fin.rev ({0, 2, 4, 5} : Finset (Fin 6))) = {0, 1, 3, 5} := by decide
  have m24 : (Finset.image Fin.rev ({1, 2, 3, 4} : Finset (Fin 6))) = {1, 2, 3, 4} := by decide
  have m25 : (Finset.image Fin.rev ({1, 2, 3, 5} : Finset (Fin 6))) = {0, 2, 3, 4} := by decide
  have m26 : (Finset.image Fin.rev ({1, 2, 4, 5} : Finset (Fin 6))) = {0, 1, 3, 4} := by decide
  rw [star33BeforeBdry_iff, star33BeforeBdry_iff]
  simp only [star33Mirror, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19,
    m20, m21, m22, m23, m24, m25, m26]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    exact ⟨(qAdm_comm12 r _ _ _).mp h17, h11, (qAdm_comm12 r _ _ _).mp h16, h10, (qAdm_comm12 r _ _ _).mp h5,
      (qAdm_comm12 r _ _ _).mp h4, h15, (qAdm_comm12 r _ _ _).mp h9, h13, (qAdm_comm12 r _ _ _).mp h7, h3, h1,
      (qAdm_comm12 r _ _ _).mp h14, h8, (qAdm_comm12 r _ _ _).mp h12, h6, (qAdm_comm12 r _ _ _).mp h2,
      (qAdm_comm12 r _ _ _).mp h0⟩
  · rintro ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩
    exact ⟨(qAdm_comm12 r _ _ _).mp g17, g11, (qAdm_comm12 r _ _ _).mp g16, g10, (qAdm_comm12 r _ _ _).mp g5,
      (qAdm_comm12 r _ _ _).mp g4, g15, (qAdm_comm12 r _ _ _).mp g9, g13, (qAdm_comm12 r _ _ _).mp g7, g3, g1,
      (qAdm_comm12 r _ _ _).mp g14, g8, (qAdm_comm12 r _ _ _).mp g12, g6, (qAdm_comm12 r _ _ _).mp g2,
      (qAdm_comm12 r _ _ _).mp g0⟩

end mirror

section vanish

variable {r : ℕ}

/-- **The fusion of the bundle `(x, y)` on the band `I0`**: with `T' = star33DumbTW`, `B' = star33DumbBW`,
`x = c₁ {1, 2, 3}`, `y = c₁ {0, 1, 3}` and `s` the position `024 + c₁ {0, 2, 3}` of the host,
`⟨T' · sh_s Q(x, y) · B'⟩ = Σ_j κ_j⁻¹ ⟨T' · sh_s (V_j W_j) · B'⟩` over the channels within the level, for every leg
colour (an empty leg has the one channel `j = 0`). -/
theorem closedVal_star33DumbW_Qab_off (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdmOff r c₁) :
    closedVal (star33DumbTW r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4} + c₁ {0, 2, 3})
          (Qab (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3})) * star33DumbBW r c₁) =
      ∑ j ∈ (Finset.range (min (c₁ {1, 2, 3}) (c₁ {0, 1, 3}) + 1)).filter
          (fun j => c₁ {1, 2, 3} + c₁ {0, 1, 3} - j ≤ r - 2),
        (kapRec (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3}) j)⁻¹ *
          closedVal (star33DumbTW r c₁ *
            sh (revJ (locCol v01245 c₁) {0, 2, 4} + c₁ {0, 2, 3})
              (Vop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3}) j *
                Wop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3}) j) * star33DumbBW r c₁) := by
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
  obtain ⟨l1, l2, l3, l4⟩ := star33_I0_legs c₁
  set J := revJ (locCol v01245 c₁)
  set IA := Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0
  set JC := revJ (locCol v01234 c₁)
  set IC := Function.update (revI (locTet v01234 c₁)) 1 y0
  set JB := revJ (locCol v01235 c₁)
  set IB := Function.update (revI (locTet v01235 c₁)) 1 z0
  have hTθ : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3})) 0 (cut01DumbTW (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) := fun θ => by
    have := isTLWord_cut01DumbTW_off θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, l2, l4] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3})) (cut1RState0W JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0W_off JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, l1, l3] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbTW (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbTW_off (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, l2, l4] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0W JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0W_off JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, l1, l3] at this
    exact this.cast_counts rfl (by omega)
  have key := closedVal_mid_band_Qab_root_gen (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (hc₁ _) (hc₁ _)
    hTθ hBθ hTc hBc
  simp only [Units.val_inv_eq_inv_val] at key
  exact key

/-- **A channel of the joined word with no face colour admitting the glued host vanishes, with the boundary
triads**: for a colouring `c` within the level with its boundary triads (`star33BeforeBdry`) and a colour `e` of
`0123` admissible with `(x, y) = (123, 013)` such that no colour `w` of `012` admissible with `(g, e)` (`g = 023`)
admits the glued host, the channel `e` of the joined word, `⟨T'' · sh_s (V(x, y; j) · W(x, y; j)) · B''⟩` with
`j = (x + y - e)/2`, is `0` at `q = e^{-iπ/r}`. The proof of `closedVal_star33DumbW_channel_eq_zero`, with the
admissibility away from the slots from the boundary triads (`star33BeforeAdmOff_of_bdry`). -/
theorem closedVal_star33DumbW_channel_eq_zero_bdry (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) {e : ℕ} (he : e ≤ r - 2) (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e)
    (hno : ¬ ∃ w, qAdm r (c {0, 2, 3}) e w ∧ star33BeforeAdm r (star33ColB1 c e w)) :
    closedVal (star33DumbTW r c *
        sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3})
          (Vop (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3}) ((c {1, 2, 3} + c {0, 1, 3} - e) / 2) *
            Wop (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3}) ((c {1, 2, 3} + c {0, 1, 3} - e) / 2)) *
        star33DumbBW r c) = 0 := by
  have hgr := hc {0, 2, 3}
  obtain ⟨w1, hq1⟩ : ∃ w1, qAdm r (c {0, 2, 3}) e w1 :=
    ⟨_, qAdm_channel (min_le_left (c {0, 2, 3}) e) (min_le_right (c {0, 2, 3}) e)
      (by have := min_choice (c {0, 2, 3}) e; omega)⟩
  have hw1 : w1 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hq1; omega
  have hc1 := star33ColB1_le hc he hw1
  have hA1 : star33BeforeAdmOff r (star33ColB1 c e w1) := star33BeforeAdmOff_of_bdry hB hxy hq1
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
    refine eq_zero_of_fusion_channels (qE (-(Real.pi / r))) (L := r - 2)
      (fun Y => closedVal (star33DumbT r c₁ * sh (revJ (locCol v01245 c₁) {0, 2, 4}) Y *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹)) hR fun i hig hie hle => ?_
    have hq := qAdm_channel hig hie hle
    refine closedVal_star33Dumb_slotless_off hr3 c₁ hc1 hA1 hig hie hle ?_
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    obtain ⟨z, hz1, hz2⟩ := not_not.mp h1
    obtain ⟨y, hy1, hy2⟩ := not_not.mp h2
    rw [f2, f1] at hq hz1 hy1
    rw [hc₁d, fc _ _ (by decide) (by decide)] at hz1 hy1
    rw [hc₁d, fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)] at hz2 hy2
    apply hno
    have hfw := (star33ColB1_faces c e (c {0, 2, 3} + e - 2 * i)).2.2.2.2
    refine ⟨_, hq, star33BeforeAdm_of_bdry hB hxy hq ⟨z, ?_, ?_⟩ ⟨y, ?_, ?_⟩⟩
    · rw [hfw, fc _ _ (by decide) (by decide)]; exact hz1
    · rw [fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)]; exact hz2
    · rw [hfw, fc _ _ (by decide) (by decide)]; exact hy1
    · rw [fc _ _ (by decide) (by decide), fc _ _ (by decide) (by decide)]; exact hy2
  rw [key, p1, f3, f4, f1, t1, b1] at hz
  exact hz

/-- **The joined word before the 3-3 move vanishes when no colouring of `0123` and `012` admits the glued host**: for a
colouring within the level with its 18 boundary triads, `⟨T'' · sh_s Q(x, y) · B''⟩ = 0` at `q = e^{-iπ/r}`
(`T'' = star33DumbTW`, `B'' = star33DumbBW`, `s = 024 + c {0, 2, 3}`, `x = c {1, 2, 3}`, `y = c {0, 1, 3}`). The
bundle `(x, y)` fuses (`closedVal_star33DumbW_Qab_off`, at one recolouring admissible away from the slots), and every
channel vanishes (`closedVal_star33DumbW_channel_eq_zero_bdry`), so the word vanishes
(`Lightlike.TemperleyLieb.eq_zero_of_fusion_colours`). For `r ≤ 2` the zero colouring admits the glued
host, so the hypothesis is empty. -/
theorem star33JoinWord_eq_zero (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) (hJA : ¬ star33JoinAdm r c) :
    closedVal (star33DumbTW r c *
      sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) (Qab (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3})) *
      star33DumbBW r c) = 0 := by
  by_cases hr3 : 3 ≤ r
  swap
  · exfalso
    apply hJA
    have h0 : c = fun _ => 0 := funext fun F => by have := hc F; omega
    subst h0
    have hcol : star33ColB1 (fun _ => 0) 0 0 = fun _ => 0 := by
      funext F; simp [star33ColB1, Function.update_apply]
    have q : qAdm r 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
    refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ?_⟩
    rw [hcol]
    exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
  have hxr := hc {1, 2, 3}; have hyr := hc {0, 1, 3}; have hgr := hc {0, 2, 3}
  have hxy0 := qAdm_channel (r := r) (min_le_left (c {1, 2, 3}) (c {0, 1, 3}))
    (min_le_right (c {1, 2, 3}) (c {0, 1, 3})) (by have := min_choice (c {1, 2, 3}) (c {0, 1, 3}); omega)
  set e0 := c {1, 2, 3} + c {0, 1, 3} - 2 * min (c {1, 2, 3}) (c {0, 1, 3}) with he0d
  have he0 : e0 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hxy0; omega
  have hgw0 := qAdm_channel (r := r) (min_le_left (c {0, 2, 3}) e0) (min_le_right (c {0, 2, 3}) e0)
    (by have := min_choice (c {0, 2, 3}) e0; omega)
  set w0 := c {0, 2, 3} + e0 - 2 * min (c {0, 2, 3}) e0 with hw0d
  have hw0 : w0 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hgw0; omega
  have hc1 := star33ColB1_le hc he0 hw0
  have hA1 := star33BeforeAdmOff_of_bdry hB hxy0 hgw0
  have key := closedVal_star33DumbW_Qab_off hr3 _ hc1 hA1
  obtain ⟨t1, b1, p1⟩ := star33DumbW_colB1 r c e0 w0
  obtain ⟨-, -, f3, f4, -⟩ := star33ColB1_faces c e0 w0
  rw [t1, b1, p1, f3, f4] at key
  refine eq_zero_of_fusion_colours (qE (-(Real.pi / r))) (L := r - 2)
    (fun Y => closedVal (star33DumbTW r c * sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) Y *
      star33DumbBW r c)) key fun e h1 h2 h3 h4 h5 =>
    closedVal_star33DumbW_channel_eq_zero_bdry hr3 c hc hB (by omega) ⟨⟨h1, h2, h3, h4⟩, h5⟩ ?_
  rintro ⟨w, hgw, hA⟩
  exact hJA ⟨e, by omega, w, by unfold qAdm Lightlike.Pentagon.Tri at hgw; omega, hA⟩

end vanish

end Lightlike.TV
