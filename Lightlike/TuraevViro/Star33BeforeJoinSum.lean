import Lightlike.TuraevViro.Star33BeforeJoin
import Lightlike.TuraevViro.Star33GlueGen
import Lightlike.TuraevViro.LadderCoefTL

/-!
# The sum over the colours of `0123` and `012` of the glued hosts before the 3-3 move

The local sum of `star33Sum_before`, `Σ_{e, w} Δ_w · wt(0123) · ⟨glued host⟩` over the colours `e` of `0123` and `w`
of `012`, is the closed value of one word, the joined word `star33JoinBefore`: the glued host with the two dumbbells of
`0123` and the band of `012` removed and their legs joined, `⟨T'' · sh_s Q(x, y) · B''⟩` (CKY, Lemma 3.5, Fig. 25).

* The costate `star33DumbTW` and the state `star33DumbBW` of the dumbbell on the band `I0` are words with continuous
  entries in the angle (`isTLWord_cut01DumbTW`, `entryCont_cut01DumbTW`, `isTLWord_cut1RState0W`,
  `entryCont_cut1RState0W`), so the bundle `(x, y)` fuses at the root (`closedVal_star33DumbW_Qab`, any leg colour).
* They read neither `012` nor `0123` (`star33DumbW_update012`, with `star33DumbI0_update`: `star33DumbW_colB1`).
* The face sum for every leg colour with the Crane–Yetter weights `Δ_w / θ(g, e, w)` (`star33Before_face_sum_tl`), the
  weight `Δ_e / (θ(e, x, y) θ(e, g, w))` of `0123` (`cyTetWeight_0123`), the channels of a band as colours
  (`sum_channels_eq`): `star33Before_join_of_full`, for colourings where every colouring of `0123` and `012` admissible
  at the two dumbbells admits the glued host; the admissibility away from the slots transfers
  (`star33BeforeAdm_colB1`), so the hypothesis is only that the slots `0125` and `0124` have an admissible colour for
  every colour `w` of `012` reached by the dumbbells (`star33Before_join_of_slots`). Small `r` and empty legs are
  included.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

section dumbWCont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state `cut1RState0W` is a word from `w` strands to `024 + 124 + (123 + 134) + (034 + 023) + w`. -/
theorem isTLWord_cut1RState0W {k : Type*} [Field k] (q : kˣ) (x : k) (hT : Net15jAdmissible J I) (w : ℕ) :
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

/-- **Continuity in the angle of the state `cut1RState0W`.** -/
theorem entryCont_cut1RState0W {N : ℕ} (θ₀ : ℝ) (cf : ℝ → ℂ)
    (hX : ∀ s m n M, s + m + n ≤ M → EntryCont M M (fun θ => bundleX (cf θ) (modelE (qE θ)) s m n) θ₀)
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hT : Net15jAdmissible J I) (w : ℕ) :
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

/-- The costate `cut01DumbTW` is a word from `024 + g + (x + y) + (034 + 023)` strands to none, `g = JC 124`,
`x = JC 123`, `y = JC 134`. -/
theorem isTLWord_cut01DumbTW (θ : ℝ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (hTC : Net15jAdmissible JC IC)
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
  have hS := isTLWord_cut1RState0W JC IC (qE θ) (aHalf θ : ℂ) hTC 0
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
  have f4 := isTLWord_net15jCutTop01 (k := ℂ) (aHalf θ) J I hT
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

/-- **Continuity in the angle of the costate `cut01DumbTW`**, on every window. -/
theorem entryCont_cut01DumbTW (θ₀ : ℝ) {N : ℕ} (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (hTC : Net15jAdmissible JC IC)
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
    (entryCont_cut1RState0W JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd hJC hIC hTC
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
  have f4 := entryCont_net15jCutTop01 J I θ₀ hd hJ hI hT w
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

end dumbWCont

section freeW

variable {k : Type*} [Field k]

lemma cut1RState0W_update234 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (q : kˣ) (c : k) (x : ℕ) :
    (cut1RState0W (Function.update J {2, 3, 4} x) I q c : Module.End k (ModelSpace k)) = cut1RState0W J I q c := by
  unfold cut1RState0W cut1RStateBotW
  simp (disch := decide) only [Function.update_of_ne]

lemma cut01DumbTW_update234 (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (x y : ℕ) :
    (cut01DumbTW a q c (Function.update J {2, 3, 4} x) I (Function.update JC {2, 3, 4} y) IC :
        Module.End k (ModelSpace k)) = cut01DumbTW a q c J I JC IC := by
  unfold cut01DumbTW net15jCutTop01 net15jCutTop3Up host0E cut1RState0W cut1RStateBotW
  simp (disch := decide) only [Function.update_of_ne]

end freeW

section starFree

variable {r : ℕ}

/-- The costate and the state of the dumbbell on the band `I0` do not read the face `012`. -/
theorem star33DumbW_update012 (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (x : ℕ) :
    star33DumbTW r (Function.update c₁ {0, 1, 2} x) = star33DumbTW r c₁ ∧
    star33DumbBW r (Function.update c₁ {0, 1, 2} x) = star33DumbBW r c₁ := by
  unfold star33DumbTW star33DumbBW
  rw [revJ_locCol_update (v := v01245) (by decide) (by decide),
    revJ_locCol_update (v := v01235) (by decide) (by decide),
    revJ_locCol_update (v := v01234) (by decide) (by decide), revI_locTet_update (v := v01245) (by decide),
    revI_locTet_update (v := v01235) (by decide), revI_locTet_update (v := v01234) (by decide),
    cut01DumbTW_update234, cut1RState0W_update234]
  exact ⟨rfl, rfl⟩

lemma star33ColB1_eq (c : Finset (Fin 6) → ℕ) (e w : ℕ) :
    star33ColB1 c e w = Function.update (Function.update c {0, 1, 2, 3} e) {0, 1, 2} w := rfl

/-- **The joined word does not read `0123` or `012`**: the costate, the state and the position of the dumbbell on the
band `I0` are the same for every colouring `star33ColB1 c e w`. -/
theorem star33DumbW_colB1 (r : ℕ) (c : Finset (Fin 6) → ℕ) (e w : ℕ) :
    star33DumbTW r (star33ColB1 c e w) = star33DumbTW r c ∧ star33DumbBW r (star33ColB1 c e w) = star33DumbBW r c ∧
    revJ (locCol v01245 (star33ColB1 c e w)) {0, 2, 4} + star33ColB1 c e w {0, 2, 3} =
      revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3} := by
  obtain ⟨t1, b1⟩ := star33DumbW_update012 r (Function.update c {0, 1, 2, 3} e) w
  obtain ⟨t2, b2, p2⟩ := star33DumbI0_update r c e
  obtain ⟨-, -, -⟩ := star33Dumb_update r (Function.update c {0, 1, 2, 3} e) w
  refine ⟨?_, ?_, ?_⟩
  · rw [star33ColB1_eq, t1, t2]
  · rw [star33ColB1_eq, b1, b2]
  · rw [star33ColB1_eq, (star33Dumb_update r (Function.update c {0, 1, 2, 3} e) w).2.2,
      Function.update_of_ne (by decide : ({0, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 2}), p2]

lemma star33ColB1_faces (c : Finset (Fin 6) → ℕ) (e w : ℕ) :
    star33ColB1 c e w {0, 1, 2, 3} = e ∧ star33ColB1 c e w {0, 2, 3} = c {0, 2, 3} ∧
    star33ColB1 c e w {1, 2, 3} = c {1, 2, 3} ∧ star33ColB1 c e w {0, 1, 3} = c {0, 1, 3} ∧
    star33ColB1 c e w {0, 1, 2} = w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [star33ColB1]

lemma star33ColB1_update012 (c : Finset (Fin 6) → ℕ) (e w f : ℕ) :
    Function.update (star33ColB1 c e w) {0, 1, 2} f = star33ColB1 c e f := by
  simp [star33ColB1]

/-- The weight of the tetrahedron `0123` in the vertex order. -/
theorem cyTetWeight_0123 (col : Finset (Fin 6) → ℕ) :
    cyTetWeight r col {0, 1, 2, 3} = tlDelta r (col {0, 1, 2, 3}) /
      (tlTheta r (col {0, 1, 2, 3}) (col {1, 2, 3}) (col {0, 1, 3}) *
        tlTheta r (col {0, 1, 2, 3}) (col {0, 2, 3}) (col {0, 1, 2})) := by
  have hc : #({0, 1, 2, 3} : Finset (Fin 6)) = 4 := by decide
  have hv : ∀ i, ({0, 1, 2, 3} : Finset (Fin 6)).orderEmbOfFin hc i = (![0, 1, 2, 3] : Fin 4 → Fin 6) i := fun i =>
    (congrFun (orderEmbOfFin_unique hc (f := ![0, 1, 2, 3]) (by intro x; fin_cases x <;> decide) (by decide)) i).symm
  have e0 : ({0, 1, 2, 3} : Finset (Fin 6)).erase ((![0, 1, 2, 3] : Fin 4 → Fin 6) 0) = {1, 2, 3} := by decide
  have e2 : ({0, 1, 2, 3} : Finset (Fin 6)).erase ((![0, 1, 2, 3] : Fin 4 → Fin 6) 2) = {0, 1, 3} := by decide
  have e1 : ({0, 1, 2, 3} : Finset (Fin 6)).erase ((![0, 1, 2, 3] : Fin 4 → Fin 6) 1) = {0, 2, 3} := by decide
  have e3 : ({0, 1, 2, 3} : Finset (Fin 6)).erase ((![0, 1, 2, 3] : Fin 4 → Fin 6) 3) = {0, 1, 2} := by decide
  unfold cyTetWeight
  simp only [hc, ↓reduceDIte, hv, e0, e1, e2, e3]

/-- **The channels of a band as colours**: the channels `i` of `(a, b)` within the level are the colours
`w = a + b - 2i` below `r - 1` admissible with `a, b`. -/
lemma sum_channels_eq (hr : 2 ≤ r) {a b : ℕ} (ha : a ≤ r - 2) (hb : b ≤ r - 2) (F : ℕ → ℂ) :
    ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2), F (a + b - 2 * i) =
      ∑ w ∈ range (r - 1), if qAdm r a b w then F w else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i => a + b - 2 * i) (fun w => (a + b - w) / 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have := min_le_left a b; have := min_le_right a b
    unfold qAdm Lightlike.Pentagon.Tri
    refine ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
    unfold qAdm Lightlike.Pentagon.Tri at hw
    refine ⟨?_, by omega⟩
    rw [Nat.lt_succ_iff, le_min_iff]; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have := min_le_left a b; have := min_le_right a b
    omega
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    unfold qAdm Lightlike.Pentagon.Tri at hw
    omega
  · intro i _; rfl

end starFree

section starW

variable {r : ℕ}

/-- **The fusion of the bundle `(x, y)` on the band `I0`**: with `T' = star33DumbTW`, `B' = star33DumbBW`,
`x = c₁ {1, 2, 3}`, `y = c₁ {0, 1, 3}` and `s` the position `024 + c₁ {0, 2, 3}` of the host,
`⟨T' · sh_s Q(x, y) · B'⟩ = Σ_j κ_j⁻¹ ⟨T' · sh_s (V_j W_j) · B'⟩` over the channels within the level, for every leg
colour (an empty leg has the one channel `j = 0`). -/
theorem closedVal_star33DumbW_Qab (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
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
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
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
    have := isTLWord_cut01DumbTW θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, l2, l4] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3})) (cut1RState0W JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0W JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, l1, l3] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbTW (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbTW (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, l2, l4] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + c₁ {0, 2, 3} + (c₁ {1, 2, 3} + c₁ {0, 1, 3}) +
      (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0W JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0W JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, l1, l3] at this
    exact this.cast_counts rfl (by omega)
  have key := closedVal_mid_band_Qab_root_gen (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (hc₁ _) (hc₁ _)
    hTθ hBθ hTc hBc
  simp only [Units.val_inv_eq_inv_val] at key
  exact key

end starW

section join

variable {r : ℕ}

/-- **The face sum of the glued host before the move, for every leg colour, with the Crane–Yetter weights**: the sum
over the colours `w` of the face `012` admissible with `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})` of
`Δ_w / θ(g, e, w)` times the closed glued host recoloured at `012` is the closed value of the f-summed word, when every
such recolouring admits the glued host. An empty leg (`g = 0` or `e = 0`) has the one channel `w = g + e`. -/
theorem star33Before_face_sum_tl (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁)
    (hAll : ∀ w, qAdm r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w → star33BeforeAdm r (Function.update c₁ {0, 1, 2} w)) :
    ∑ w ∈ range (r - 1), (if qAdm r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w then
        (tlDelta r w : ℂ) / (tlTheta r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w : ℂ) *
          closedVal (star33BeforeWord r (Function.update c₁ {0, 1, 2} w)) else 0) =
      closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  have hg := hc₁ {0, 2, 3}
  have he := hc₁ {0, 1, 2, 3}
  rw [← sum_channels_eq (r := r) (by omega) hg he (fun w => (tlDelta r w : ℂ) /
    (tlTheta r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w : ℂ) *
      closedVal (star33BeforeWord r (Function.update c₁ {0, 1, 2} w)))]
  have hAll' : ∀ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
      (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      star33BeforeAdm r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}); have := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
    exact hAll _ (by unfold qAdm Lightlike.Pentagon.Tri; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)
  have hkap : ∀ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
      (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      (tlDelta r (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) : ℂ) /
        (tlTheta r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) : ℂ) =
      (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}); have := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
    have hq : qAdm r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) := by
      unfold qAdm Lightlike.Pentagon.Tri; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    rw [kapRec_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega) (by omega) hq, inv_div,
      deltaKL_root_tl, thetaKL_root_tl hq]
  rw [Finset.sum_congr rfl fun i hi => by rw [hkap i hi]]
  by_cases h0 : c₁ {0, 2, 3} = 0 ∨ c₁ {0, 1, 2, 3} = 0
  · rw [closedVal_mid_band_Qab_zero_leg (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) h0 hg he]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi'
    have := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}); have := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
    rw [closedVal_star33Dumb_term hr3 c₁ hc₁ (by omega) (by omega) hi'.2 (hAll' i hi)]
  · exact closedVal_star33Before_face_sum_kap hr3 c₁ hc₁ hA (by omega) (by omega) hAll'

/-- The costate of the joined word at the zero colouring is the identity. -/
lemma star33DumbTW_zero (r : ℕ) : star33DumbTW r (fun _ => 0) = 1 := by
  simp [star33DumbTW, cut01DumbTW, cut1RState0W, cut1RStateBotW, net15jCutTop01, net15jCutTop3Up, host0E,
    nestCap, nestCup, bandCross_zero, Vop_zero, Wop_zero, sh_one, Qab, jwAt, jw, bundleX, reflectOp_zero,
    revJ, revI, locCol, locTet]

/-- The state of the joined word at the zero colouring is the identity. -/
lemma star33DumbBW_zero (r : ℕ) : star33DumbBW r (fun _ => 0) = 1 := by
  simp [star33DumbBW, cut1RState0W, cut1RStateBotW, nestCap, nestCup, Vop_zero, Wop_zero, sh_one, bundleX,
    revJ, revI, locCol, locTet]

/-- Some colouring of `0123` and `012` admits the glued host before the move. -/
def star33JoinAdm (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  ∃ e ≤ r - 2, ∃ w ≤ r - 2, star33BeforeAdm r (star33ColB1 c e w)

/-- Every colouring of `0123` and `012` admissible at the two vertices of the dumbbells (`(x, y, e)` and `(g, e, w)`)
admits the glued host before the move: the slots `0125` and `0124` have a colour for every such `w`. -/
def star33JoinFull (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  ∀ e w, qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e → qAdm r (c {0, 2, 3}) e w → star33BeforeAdm r (star33ColB1 c e w)

open Classical in
/-- **The joined word of the 3-3 star around `012` before the move**, gated: the glued host with the two dumbbells of
`0123` and the band of the face `012` removed and their legs joined, `⟨T'' · sh_s Q(x, y) · B''⟩` with
`T'' = star33DumbTW`, `B'' = star33DumbBW`, `s = 024 + c {0, 2, 3}`, `x = c {1, 2, 3}`, `y = c {0, 1, 3}`, at
`q = e^{-iπ/r}`, when `2 ≤ r` and some colouring of `0123` and `012` admits the glued host; `0` otherwise. It reads
neither `c {0, 1, 2}` nor `c {0, 1, 2, 3}` (`star33DumbW_colB1`). -/
noncomputable def star33JoinBefore (r : ℕ) (c : Finset (Fin 6) → ℕ) : ℂ :=
  if 2 ≤ r ∧ star33JoinAdm r c then
    closedVal (star33DumbTW r c *
      sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) (Qab (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3})) *
      star33DumbBW r c)
  else 0

/-- **The sum over `0123` and `012` of the glued hosts before the 3-3 move is the joined word**, for every colouring
within the level for which every colouring of `0123` and `012` admissible at the dumbbells admits the glued host. -/
theorem star33Before_join_of_full (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hfull : star33JoinAdm r c → star33JoinFull r c) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c x w) =
      star33JoinBefore r c := by
  unfold star33JoinBefore
  by_cases hr3 : 3 ≤ r
  swap
  · by_cases hr : 2 ≤ r
    swap
    · rw [if_neg (fun h => hr h.1), show r - 1 = 0 by omega, Finset.sum_range_zero]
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
    rw [if_pos ⟨le_rfl, hJ⟩, show 2 - 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_one, hcol,
      cyTetWeight_zero le_rfl (by decide), tlDelta_zero le_rfl, star33GBefore, if_pos hadm, star33BeforeWord_zero,
      star33DumbTW_zero, star33DumbBW_zero]
    simp [Qab, jwAt, jw_zero, sh_one]
  by_cases hJA : star33JoinAdm r c
  swap
  · rw [if_neg (fun h => hJA h.2)]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun w hw => ?_
    simp only [mem_range] at he hw
    simp only [star33GBefore, if_neg (fun h => hJA ⟨e, by omega, w, by omega, h⟩), mul_zero]
  rw [if_pos ⟨by omega, hJA⟩]
  have hF := hfull hJA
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
    · rw [if_pos hxy]
      set w1 := g + e - 2 * min g e
      have hw1d : w1 = g + e - 2 * min g e := rfl
      have hq1 : qAdm r g e w1 := by
        have := min_le_left g e; have := min_le_right g e
        unfold qAdm Lightlike.Pentagon.Tri
        rcases le_total g e with h | h
        · have hm := min_eq_left h
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        · have hm := min_eq_right h
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      have hw1 : w1 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hq1; omega
      have hA1 := hF e w1 hxy hq1
      have hc1 := star33ColB1_le hc he' hw1
      obtain ⟨f1, f2, f3, f4, -⟩ := star33ColB1_faces c e w1
      have face := star33Before_face_sum_tl hr3 (star33ColB1 c e w1) hc1 hA1 (fun w hw => by
        rw [star33ColB1_update012]; rw [f1, f2] at hw; exact hF e w hxy hw)
      rw [star33Dumb_I0_vertex hr3 _ hc1 hA1] at face
      obtain ⟨t1, b1, p1⟩ := star33DumbW_colB1 r c e w1
      have p1' : revJ (locCol v01245 (star33ColB1 c e w1)) {0, 2, 4} = revJ (locCol v01245 c) {0, 2, 4} := by
        rw [f2] at p1; omega
      simp only [f1, f2, f3, f4, star33ColB1_update012, t1, b1, p1'] at face
      rw [← face, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hgw : qAdm r g e w
      · rw [if_pos hgw, star33GBefore, if_pos (hF e w hxy hgw)]
        push_cast
        ring
      · rw [if_neg hgw]
        have h0 : tlTheta r g e w = 0 := by unfold tlTheta; rw [if_neg hgw]
        rw [h0]
        simp
    · rw [if_neg hxy]
      have h0 : tlTheta r x y e = 0 := by unfold tlTheta; rw [if_neg hxy]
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

/-- **The admissibility of a recoloured glued host**: away from the slots, the glued host of `star33ColB1 c e w` is
admissible as soon as that of one colouring `star33ColB1 c e0 w0` is and `(x, y, e)`, `(g, e, w)` are admissible
(`x, y, g = c {1, 2, 3}, c {0, 1, 3}, c {0, 2, 3}`); with the two slots it admits the glued host. -/
theorem star33BeforeAdm_colB1 {c : Finset (Fin 6) → ℕ} {e w e0 w0 : ℕ}
    (h0 : star33BeforeAdm r (star33ColB1 c e0 w0)) (hxy : qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e)
    (hgw : qAdm r (c {0, 2, 3}) e w) (hs1 : ∃ z, star33BSlot1 r (star33ColB1 c e w) z)
    (hs0 : ∃ y, star33BSlot0 r (star33ColB1 c e w) y) : star33BeforeAdm r (star33ColB1 c e w) := by
  obtain ⟨oA, oB, oC, -, -⟩ := h0
  have i1 : (Finset.image ![0, 1, 2, 3, 5] {0, 1, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have i2 : (Finset.image ![0, 1, 2, 3, 5] {1, 2, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have i3 : (Finset.image ![0, 1, 2, 3, 5] {0, 2, 3} : Finset (Fin 6)) = {0, 2, 3} := by decide
  have j1 : (Finset.image ![0, 1, 2, 3, 4] {0, 1, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have j2 : (Finset.image ![0, 1, 2, 3, 4] {1, 2, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have j3 : (Finset.image ![0, 1, 2, 3, 4] {0, 2, 3} : Finset (Fin 6)) = {0, 2, 3} := by decide
  refine ⟨?_, ?_, ?_, hs1, hs0⟩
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

/-- **The sum over `0123` and `012` of the glued hosts before the 3-3 move is the joined word**, for every colouring
within the level whose two slots `0125` and `0124` have an admissible colour for every colour `w` of the face `012`
reached by the dumbbells (`(x, y, e)` and `(g, e, w)` admissible for some `e`), when some colouring admits the glued
host. The slot condition is the only hypothesis beyond the statement of `star33Before_join`. -/
theorem star33Before_join_of_slots (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hslots : star33JoinAdm r c → ∀ w, (∃ e, qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e ∧ qAdm r (c {0, 2, 3}) e w) →
      (∃ z, qAdm r w (c {0, 2, 5}) z ∧ qAdm r (c {0, 1, 5}) (c {1, 2, 5}) z) ∧
        ∃ y, qAdm r (c {0, 2, 4}) w y ∧ qAdm r (c {1, 2, 4}) (c {0, 1, 4}) y) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c x w) =
      star33JoinBefore r c := by
  refine star33Before_join_of_full r c hc fun hJA e w hxy hgw => ?_
  obtain ⟨⟨z, hz1, hz2⟩, ⟨y, hy1, hy2⟩⟩ := hslots hJA w ⟨e, hxy, hgw⟩
  obtain ⟨e0, -, w0, -, hA0⟩ := hJA
  have f : ∀ F : Finset (Fin 6), F ≠ {0, 1, 2, 3} → F ≠ {0, 1, 2} → star33ColB1 c e w F = c F := fun F h1 h2 => by
    simp only [star33ColB1, Function.update_of_ne h1, Function.update_of_ne h2]
  refine star33BeforeAdm_colB1 hA0 hxy hgw ⟨z, ?_, ?_⟩ ⟨y, ?_, ?_⟩
  · rw [(star33ColB1_faces c e w).2.2.2.2, f _ (by decide) (by decide)]; exact hz1
  · rw [f _ (by decide) (by decide), f _ (by decide) (by decide)]; exact hz2
  · rw [(star33ColB1_faces c e w).2.2.2.2, f _ (by decide) (by decide)]; exact hy1
  · rw [f _ (by decide) (by decide), f _ (by decide) (by decide)]; exact hy2

end join

end Lightlike.TV
