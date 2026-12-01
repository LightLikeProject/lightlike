import Lightlike.TuraevViro.Star33Cut4
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.Star33GlueSchur

/-!
# The gluing along `4̂` at the root of unity

The host at `4̂` is `Top4 · sh_P X · Bot4` with `P = 012 + 2·013 + 2·034`, the band of its slot in the middle of the
network (the strands of `023` behind it). The caps above the slot are a costate (`isTLWord_net15jCutTop4`), the
network below it is a state (`isTLWord_net15jCutBot4`, through the lower part `net15jLower` of the 15j network), both
with continuous entries in the angle. So the projector pairs of the lower legs `(013, 123)` and of the upper legs
`(012, 023)` fuse in place at the root of unity (`closedVal_net15jCut4_Qab_root`, `closedVal_net15jCut4_Qcd_root`, by
`closedVal_mid_band_Qab_root`), and the gluing along `4̂` holds at the root with Schur discharged
(`closedVal_net15jCut4_glue_root`, `closedVal_net15jCut4_glue_root_schur`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section words

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the host at `4̂` between its slot and the cap of `024`: the top vertex of `2̂`, its bottom vertex, the
cup of `013` and the two band crossings. -/
noncomputable def net15jCutMid4 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f034 := j 0 3 4; let f123 := j 1 2 3
  let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134

/-- The network below the slot of `4̂` is the middle part on the left closure of the lower part of the 15j network. -/
theorem net15jCutBot4_eq :
    (net15jCutBot4 a J I : Module.End k (ModelSpace k)) =
      net15jCutMid4 a J I * (nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (net15jLower a J I) *
        nestCup (a ^ 2) 0 (J {0, 2, 4})) := by
  simp only [net15jCutBot4, net15jCutMid4, net15jLower, sh_mul, sh_sh, sh_nestCup, sh_zero_left, mul_assoc]
  simp only [two_mul, zero_add, add_assoc, add_comm, add_left_comm]

theorem isTLWord_net15jCutMid4 (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    IsTLWord (a ^ 2) (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3})
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutMid4 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h2t
  set q := a ^ 2
  set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}; set D := J {0, 3, 4}
  set G := J {0, 2, 3}; set B := J {0, 1, 3}
  set I2 := I 2
  set K := A + c + E + F + D + G with hK
  unfold net15jCutMid4 bandCross
  simp only []
  have x1 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c) E F) := isTLWord_bundleX a (by omega)
  have x2 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c + F) E D) := isTLWord_bundleX a (by omega)
  have u : IsTLWord q K (K + 2 * B) (nestCup q (A + c + F + D) B) := isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (K + 2 * B) (A + I2 + D + 2 * B + E + G) (sh A (Wop q c F ((c + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := A) (x := c) (y := F) (f := (c + F - I2) / 2) (m := A + I2 + D + 2 * B + E + G)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have v2 : IsTLWord q (A + I2 + D + 2 * B + E + G) (A + 2 * B + 2 * D + (B + E) + G)
      (sh A (Vop q B D ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := B) (y := D) (f := (B + D - I2) / 2) (m := A + I2 + D + 2 * B + E + G)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  exact (((v2.mul w2).mul u).mul x2).mul x1

/-- **The network below the slot of `4̂` is a state** on `P + (013 + 123) + 023` strands. -/
theorem isTLWord_net15jCutBot4 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) 0 (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutBot4 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, h0t, h3t, h1b, h0b, h3b⟩ := hT
  have hM := isTLWord_net15jCutMid4 (k := k) a J I h2b h2t
  have hL := (isTLWord_net15jLower (k := k) a J I h3b h0b h1b h3t h0t h1t).sh (J {0, 2, 4})
  have cu := isTLWord_nestCup (k := k) (a ^ 2) (l := 0) (m := 0) le_rfl (J {0, 2, 4})
  have ca := isTLWord_nestCap (k := k) (a ^ 2) (l := 0)
    (m := J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) (by omega) (J {0, 2, 4})
  rw [net15jCutBot4_eq]
  exact hM.mul ((ca.mul (hL.cast_counts (by omega) (by omega))).mul (cu.cast_counts rfl (by omega)))

/-- **The caps above the slot of `4̂` are a costate** on `P + (012 + 023) + 023` strands. -/
theorem isTLWord_net15jCutTop4 :
    IsTLWord (a ^ 2) (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 a J : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  unfold net15jCutTop4
  simp only []
  have c1 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (2 * A + 2 * B + 2 * G) (nestCap q (A + B) D) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * B + 2 * G) (by omega) D).cast_counts (by omega) rfl
  have c2 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * G) (nestCap q A B) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * G) (by omega) B).cast_counts (by omega) rfl
  have c3 : IsTLWord q (2 * A + 2 * G) (2 * A) (nestCap q (2 * A) G) := isTLWord_nestCap q (m := 2 * A) (by omega) G
  have c4 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) (by omega) A).cast_counts (by omega) rfl
  exact ((((c4.mul c3).mul c2).mul c1)).cast_counts (by omega) rfl

end words

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCutTop4 (w : ℕ) :
    EntryCont (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop4 (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  have c1 := (entryCont_nestCap' (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts
    (n' := A + 2 * B + 2 * D + (A + G) + G + w) (by omega) rfl
  have c2 := (entryCont_nestCap' (l := A) (m := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts
    (n' := 2 * A + 2 * B + 2 * G + w) (by omega) rfl
  have c3 := (entryCont_nestCap' (l := 2 * A) (m := 2 * A + w) (by omega) θ₀ G).cast_counts
    (n' := 2 * A + 2 * G + w) (by omega) rfl
  have c4 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ A).cast_counts (n' := 2 * A + w) (by omega) rfl
  refine (((c4.mul c3).mul c2).mul c1).congr fun θ => ?_
  simp only [net15jCutTop4, aHalf_sq]

theorem entryCont_net15jCutMid4 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) (w : ℕ) :
    EntryCont (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w)
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutMid4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h2t
  have := hJ {0, 1, 3}; have := hJ {0, 3, 4}; have := hJ {0, 1, 4}; have := hJ {1, 3, 4}; have := hI 2
  set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}; set D := J {0, 3, 4}
  set G := J {0, 2, 3}; set B := J {0, 1, 3}
  set I2 := I 2
  have x1 := entryCont_bundleX (N := A + c + E + F + D + G + w) θ₀ (A + c) E F (by omega)
  have x2 := entryCont_bundleX (N := A + c + E + F + D + G + w) θ₀ (A + c + F) E D (by omega)
  have u := entryCont_nestCup (l := A + c + F + D) (c := A + c + E + F + D + G + w) (by omega) θ₀ B
  have w2 := (entryCont_sh_Wop (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + I2 + D + 2 * B + E + G + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (n' := A + c + E + F + D + G + w + 2 * B) (by omega) rfl
  have v2 := (entryCont_sh_Vop (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + I2 + D + 2 * B + E + G + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (m' := A + 2 * B + 2 * D + (B + E) + G + w) rfl (by omega)
  refine ((((v2.mul w2).mul u).mul x2).mul x1).congr fun θ => ?_
  simp only [net15jCutMid4, bandCross, aHalf_sq]

theorem entryCont_net15jLower (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (w : ℕ) :
    EntryCont (J {0, 2, 4} + w)
      (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (net15jLower (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _, _⟩ := h3b; obtain ⟨_, _, _, _⟩ := h0b; obtain ⟨_, _, _, _⟩ := h1b
  obtain ⟨_, _, _, _⟩ := h3t; obtain ⟨_, _, _, _⟩ := h0t; obtain ⟨_, _, _, _⟩ := h1t
  have := hJ {0, 2, 4}; have := hJ {0, 1, 2}; have := hJ {0, 1, 4}; have := hJ {1, 2, 3}; have := hJ {1, 3, 4}
  have := hJ {0, 3, 4}; have := hJ {0, 2, 3}; have := hJ {1, 2, 4}; have := hJ {2, 3, 4}
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set D := J {0, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I3 := I 3
  have k1 := entryCont_nestCup (l := 0) (c := h + w) (by omega) θ₀ i
  have k2 := (entryCont_nestCup (l := 2 * i) (c := h + w + 2 * i) (by omega) θ₀ j)
  have k3 := (entryCont_nestCup (l := i) (c := h + w + 2 * i + 2 * j) (by omega) θ₀ c)
  have w3 := (entryCont_sh_Wop (p := 0) (x := i) (y := c) (f := (i + c - I3) / 2) (m := I3 + c + i + 2 * j + h + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := h + w + 2 * i + 2 * j + 2 * c) (by omega) rfl
  have w0 := (entryCont_sh_Wop (p := I3 + c) (x := i) (y := j) (f := (i + j - I0) / 2) (m := I3 + c + I0 + j + h + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := I3 + c + i + 2 * j + h + w) (by omega) rfl
  have w1 := (entryCont_sh_Wop (p := I3 + c + I0) (x := j) (y := h) (f := (j + h - I1) / 2) (m := I3 + c + I0 + I1 + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (n' := I3 + c + I0 + j + h + w) (by omega) rfl
  have v3 := (entryCont_sh_Vop (p := 0) (x := h) (y := A) (f := (h + A - I3) / 2) (m := I3 + c + I0 + I1 + w)
    θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (m' := h + A + c + I0 + I1 + w) rfl (by omega)
  have v0 := (entryCont_sh_Vop (p := h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := h + A + c + I0 + I1 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (m' := h + A + c + E + F + I1 + w) rfl (by omega)
  have v1 := (entryCont_sh_Vop (p := h + A + c + E + F) (x := D) (y := G) (f := (D + G - I1) / 2)
    (m := h + A + c + E + F + I1 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (m' := h + A + c + E + F + D + G + w) rfl (by omega)
  refine ((((((((v1.mul v0).mul v3).mul w1).mul w0).mul w3).mul k3).mul k2).mul k1).congr fun θ => ?_
  simp only [net15jLower, aHalf_sq]

theorem entryCont_net15jCutBot4 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) (w : ℕ) :
    EntryCont w
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutBot4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, h0t, h3t, h1b, h0b, h3b⟩ := hT
  set K := J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} with hK
  have hM := entryCont_net15jCutMid4 J I θ₀ hd hJ hI h2b h2t w
  have hL := (entryCont_net15jLower J I θ₀ hd hJ hI h3b h0b h1b h3t h0t h1t w).sh (J {0, 2, 4})
  have cu := entryCont_nestCup (l := 0) (c := w) (Nat.zero_le _) θ₀ (J {0, 2, 4})
  have ca := entryCont_nestCap' (l := 0) (m := K + w) (Nat.zero_le _) θ₀ (J {0, 2, 4})
  refine (hM.mul ((ca.mul (hL.cast_counts (by omega) (by omega))).mul (cu.cast_counts rfl (by omega)))).congr
    fun θ => ?_
  rw [net15jCutBot4_eq]

end cont

/-- **The projector pair of the lower legs of `4̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut4_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Z θ₀ * Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ * closedVal (net15jCut4 (aHalf θ₀) J I
          (Z θ₀ * (Vop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i * Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i))) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 (aHalf θ) J * sh P (Z θ)) := fun θ => by
    have h1 := isTLWord_net15jCutTop4 (k := ℂ) (aHalf θ) J
    rw [aHalf_sq] at h1
    exact h1.mul ((((hZ θ).sh P).widen (J {0, 2, 3})).cast_counts (by omega) (by omega))
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutBot4 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot4 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => net15jCutTop4 (aHalf θ) J * sh P (Z θ)) θ₀ := fun w =>
    (entryCont_net15jCutTop4 J θ₀ w).mul (((hZc (J {0, 2, 3} + w)).sh P).cast_counts (by omega) (by omega))
  have hBc : ∀ w, EntryCont w (P + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => (net15jCutBot4 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutBot4 J I θ₀ hd hJ' hI' hT w
  have key := closedVal_mid_band_Qab_root hθ₀ hr ha hb (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut4, sh_mul, mul_assoc]
  exact key

/-- **The projector pair of the upper legs of `4̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut4_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (hc : 1 ≤ J {0, 1, 2}) (hd' : 1 ≤ J {0, 2, 3})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (Z θ))
    (hZc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) Z θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * Z θ₀)) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 2} + J {0, 2, 3} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i)⁻¹ * closedVal (net15jCut4 (aHalf θ₀) J I
          ((Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i * Wop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) i) * Z θ₀)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 (aHalf θ) J) := fun θ => by
    have h1 := isTLWord_net15jCutTop4 (k := ℂ) (aHalf θ) J
    rwa [aHalf_sq] at h1
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3})
      (sh P (Z θ) * net15jCutBot4 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot4 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact ((((hZ θ).sh P).widen (J {0, 2, 3})).cast_counts (by omega) (by omega)).mul h1
  have hTc : ∀ w, EntryCont (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop4 (aHalf θ) J : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutTop4 J θ₀ w
  have hBc : ∀ w, EntryCont w (P + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3} + w)
      (fun θ => sh P (Z θ) * net15jCutBot4 (aHalf θ) J I) θ₀ := fun w =>
    (((hZc (J {0, 2, 3} + w)).sh P).cast_counts (by omega) (by omega)).mul
      (entryCont_net15jCutBot4 J I θ₀ hd hJ' hI' hT w)
  have key := closedVal_mid_band_Qab_root hθ₀ hr hc hd' (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut4, sh_mul, mul_assoc]
  exact key

/-- **Gluing along the tetrahedron `4̂` by the 4-band cut at the root of unity**: for a continuous family of words `X`
from the lower legs `(013, 123)` to the upper legs `(012, 023)` and the Schur hypothesis at `θ₀` on the channels within
the level, the network with `Q(012, 023) X Q(013, 123)` in its dumbbell of `4̂` is the sum over the common channels of
`κ_j⁻¹ κ_i⁻¹ x_i` times the network with `V_j W_i` there. -/
theorem closedVal_net15jCut4_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
        (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
      Wop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j * X θ₀ * Vop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i =
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          x i • jwAt (qE θ₀) 0 (J {0, 1, 3} + J {1, 2, 3} - 2 * i) else 0) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * X θ₀ *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ * x i *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJa := hJ {0, 1, 3}; have hJb := hJ {1, 2, 3}; have hJc := hJ {0, 1, 2}; have hJd := hJ {0, 2, 3}
  have hQc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w)
      (fun θ => Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := J {0, 1, 2} + J {0, 2, 3} + w) (by omega) θ₀
      (fun j hj => hd j (by have := max_le hJc hJd; omega))).mul (hXc w)
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_ (fun Y => closedVal (net15jCut4 (aHalf θ₀) J I Y)) ?_ (X θ₀) x
    ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t (by omega)
  · intro z Y
    simp only [net15jCut4, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jCut4_Qab_root hθ₀ hr J I hJ hI hT ha hb
      (Z := fun θ => Qab (qE θ) (J {0, 1, 2}) (J {0, 2, 3}) * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)) hQc
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ J {0, 1, 3} := by have := min_le_left (J {0, 1, 3}) (J {1, 2, 3}); omega
    have hib : i ≤ J {1, 2, 3} := by have := min_le_right (J {0, 1, 3}) (J {1, 2, 3}); omega
    exact closedVal_net15jCut4_Qcd_root hθ₀ hr J I hJ hI hT hc hd'
      (Z := fun θ => X θ * (Vop (qE θ) (J {0, 1, 3}) (J {1, 2, 3}) i * Wop (qE θ) (J {0, 1, 3}) (J {1, 2, 3}) i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w))

/-- **Gluing along `4̂` at the root of unity, Schur discharged**: `closedVal_net15jCut4_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_net15jCut4_glue_root_schur {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w) X θ₀) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) * X θ₀ *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
            schurCoef (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) (J {0, 1, 2}) (J {0, 2, 3}) (X θ₀) i *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hr3 : 3 ≤ r := by have := hJ {0, 1, 3}; omega
  exact closedVal_net15jCut4_glue_root hθ₀ hr J I hJ hI hT ha hb hc hd' hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

end Lightlike.TV
