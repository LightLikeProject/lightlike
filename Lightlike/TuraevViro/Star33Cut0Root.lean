import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.Star33GlueSchur
import Lightlike.TuraevViro.Star33Cut4Lower

/-!
# The gluing along `0̂` at the root of unity

The host at `0̂` is `Top0 · sh_P X · Bot0` with `P = 024 + I3 + 014`, the band of its slot in the middle of the
network (the strands of `234` and `024` behind it). The network above the slot is a costate
(`isTLWord_net15jCutTop0`) and the one below it a state (`isTLWord_net15jCutBot0`), both with continuous entries in the
angle. So the projector pairs of the lower legs `(124, 234)` and of the upper legs `(123, 134)` fuse in place at the
root of unity (`closedVal_net15jCut0_Qab_root`, `closedVal_net15jCut0_Qcd_root`, by `closedVal_mid_band_Qab_root`),
and the gluing along `0̂` holds at the root with Schur discharged (`closedVal_net15jCut0_glue_root`,
`closedVal_net15jCut0_glue_root_schur`).

The gluing theorems hold for any family of words `X` in the slot, taken in the host's own leg order `(124, 234)` →
`(123, 134)`. The instance `closedVal_net15jCut0_glue_root_cut1RH` inserts the mirrored cut word of `1̂` of a second
colouring, whose legs `(024, 234)` → `(023, 034)` are those of the host leg by leg for the tetrahedron `1345` of `01345`
against `12345` (checked numerically). A cut word of another slot (a cross-slot pair) may need the two legs of each pair
exchanged before it is inserted.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section words

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The network above the slot of `0̂` is a costate** on `P + (123 + 134) + (234 + 024)` strands. -/
theorem isTLWord_sh_Vop_triad (q : kˣ) {p x y c m : ℕ} (ht : IsTriad x y c) (h : p + c ≤ m) :
    IsTLWord q m (m + (x + y - c)) (sh p (Vop q x y ((x + y - c) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := triad_arms ht
  exact (isTLWord_sh_Vop q h1 h2 (by rw [h3]; exact h)).cast_counts rfl (by rw [h4])

theorem isTLWord_sh_Wop_triad (q : kˣ) {p x y c m : ℕ} (ht : IsTriad x y c) (h : p + (x + y) ≤ m + (x + y - c)) :
    IsTLWord q (m + (x + y - c)) m (sh p (Wop q x y ((x + y - c) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := triad_arms ht
  exact (isTLWord_sh_Wop q h1 h2 (by rw [h4]; exact h)).cast_counts (by rw [h4]) rfl

theorem isTLWord_net15jCutTop0 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCutTop0 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, -, h3t, h1b, -, -⟩ := hT
  have e4t : I 4 ≤ J {0, 1, 2} + J {0, 2, 3} := h4t.1
  have e2t : I 2 ≤ J {0, 1, 3} + J {0, 3, 4} := h2t.1
  have e4b : I 4 ≤ J {0, 1, 3} + J {1, 2, 3} := h4b.1
  have e2b : I 2 ≤ J {0, 1, 4} + J {1, 3, 4} := h2b.1
  have e1t : I 1 ≤ J {0, 3, 4} + J {0, 2, 3} := h1t.1
  have e3t : I 3 ≤ J {0, 2, 4} + J {0, 1, 2} := h3t.1
  have e1b : I 1 ≤ J {2, 3, 4} + J {0, 2, 4} := h1b.1
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set j := J {2, 3, 4}
  set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15jCutTop0
  simp only [bandCross]
  have g14 := (isTLWord_sh_Wop_triad (k := k) q (p := h + I3 + c + (E + F)) (m := h + I3 + c + E + F + I1) h1b
    (by omega)).cast_counts (n' := h + I3 + c + (E + F) + (j + h)) (by omega) rfl
  have g13 := (isTLWord_sh_Vop_triad (k := k) q (p := h) (m := h + I3 + c + E + F + I1) h3t (by omega)).cast_counts
    (m' := A + E + F + I1 + c + 2 * h) rfl (by omega)
  have g12 := (isTLWord_sh_Vop_triad (k := k) q (p := 2 * h + A + c + E + F) (m := A + E + F + I1 + c + 2 * h) h1t
    (by omega)).cast_counts (m' := A + D + E + F + G + c + 2 * h) rfl (by omega)
  have g11 : IsTLWord q (A + D + E + F + G + c + 2 * h) (A + D + E + F + G + c) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + c) (by omega) h).cast_counts (by omega) rfl
  have g10 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c) E F) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have g9 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c + F) E D) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have g8 : IsTLWord q (A + D + E + F + G + c) (A + 2 * B + D + E + F + G + c) (nestCup q (A + c + F + D) B) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c) (by omega) B).cast_counts rfl (by omega)
  have g7 := (isTLWord_sh_Wop_triad (k := k) q (p := A) (m := A + 2 * B + D + E + G + I2) h2b (by omega)).cast_counts
    (n' := A + 2 * B + D + E + F + G + c) (by omega) rfl
  have g6 := (isTLWord_sh_Wop_triad (k := k) q (p := A + I2 + D + B) (m := A + B + D + G + I2 + I4) h4b
    (by omega)).cast_counts (n' := A + 2 * B + D + E + G + I2) (by omega) rfl
  have g5 := (isTLWord_sh_Vop_triad (k := k) q (p := A) (m := A + B + D + G + I2 + I4) h2t (by omega)).cast_counts
    (m' := A + 2 * B + 2 * D + G + I4) rfl (by omega)
  have g4 := (isTLWord_sh_Vop_triad (k := k) q (p := A + 2 * B + 2 * D) (m := A + 2 * B + 2 * D + G + I4) h4t
    (by omega)).cast_counts (m' := 2 * A + 2 * B + 2 * D + 2 * G) rfl (by omega)
  have g3 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (2 * A + 2 * B + 2 * G) (nestCap q (A + B) D) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * B + 2 * G) (by omega) D).cast_counts (by omega) rfl
  have g2 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * G) (nestCap q A B) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * G) (by omega) B).cast_counts (by omega) rfl
  have g1 : IsTLWord q (2 * A + 2 * G) (2 * A) (nestCap q (2 * A) G) :=
    (isTLWord_nestCap q (m := 2 * A) (by omega) G).cast_counts (by omega) rfl
  have g0 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) (by omega) A).cast_counts (by omega) rfl
  exact (((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul
    g12).mul g13).mul g14

/-- **The network below the slot of `0̂` is a state** on `P + (124 + 234) + (234 + 024)` strands. -/
theorem isTLWord_net15jCutBot0 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}))
      (net15jCutBot0 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, t10⟩ := hT
  obtain ⟨_, _, _, _⟩ := t10
  set q := a ^ 2
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}; set c := J {0, 1, 4}; set I3 := I 3
  unfold net15jCutBot0
  simp only []
  have k0 : IsTLWord q 0 (2 * h) (nestCup q 0 h) := (isTLWord_nestCup q (m := 0) le_rfl h).cast_counts rfl (by omega)
  have k1 : IsTLWord q (2 * h) (2 * h + 2 * i) (nestCup q h i) := isTLWord_nestCup q (by omega) i
  have k2 : IsTLWord q (2 * h + 2 * i) (2 * h + 2 * i + 2 * j) (nestCup q (h + 2 * i) j) := isTLWord_nestCup q (by omega) j
  have k3 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * h + 2 * i + 2 * j + 2 * c) (nestCup q (h + i) c) :=
    isTLWord_nestCup q (by omega) c
  have w3 : IsTLWord q (2 * h + 2 * i + 2 * j + 2 * c) (h + I3 + c + (i + j) + (j + h))
      (sh h (Wop q i c ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := h) (x := i) (y := c) (f := (i + c - I3) / 2) (m := h + I3 + c + (i + j) + (j + h))
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((w3.mul k3).mul k2).mul k1).mul k0

end words

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCutTop0 (w : ℕ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => (net15jCutTop0 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, -, h3t, h1b, -, -⟩ := hT
  have e4t : I 4 ≤ J {0, 1, 2} + J {0, 2, 3} := h4t.1
  have e2t : I 2 ≤ J {0, 1, 3} + J {0, 3, 4} := h2t.1
  have e4b : I 4 ≤ J {0, 1, 3} + J {1, 2, 3} := h4b.1
  have e2b : I 2 ≤ J {0, 1, 4} + J {1, 3, 4} := h2b.1
  have e1t : I 1 ≤ J {0, 3, 4} + J {0, 2, 3} := h1t.1
  have e3t : I 3 ≤ J {0, 2, 4} + J {0, 1, 2} := h3t.1
  have e1b : I 1 ≤ J {2, 3, 4} + J {0, 2, 4} := h1b.1
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set j := J {2, 3, 4}
  set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have g14 := (entryCont_sh_Wop_triad (p := h + I3 + c + (E + F)) (m := h + I3 + c + E + F + I1 + w) θ₀ h1b
    (by omega) (hJ _) (hJ _) (hI _) hd).cast_counts (n' := h + I3 + c + (E + F) + (j + h) + w) (by omega) rfl
  have g13 := (entryCont_sh_Vop_triad (p := h) (m := h + I3 + c + E + F + I1 + w) θ₀ h3t (by omega) (hJ _) (hJ _)
    (hI _) hd).cast_counts (m' := A + E + F + I1 + c + 2 * h + w) rfl (by omega)
  have g12 := (entryCont_sh_Vop_triad (p := 2 * h + A + c + E + F) (m := A + E + F + I1 + c + 2 * h + w) θ₀ h1t
    (by omega) (hJ _) (hJ _) (hI _) hd).cast_counts (m' := A + D + E + F + G + c + 2 * h + w) rfl (by omega)
  have g11 := (entryCont_nestCap' (l := 0) (m := A + D + E + F + G + c + w) (by omega) θ₀ h).cast_counts
    (n' := A + D + E + F + G + c + 2 * h + w) (by omega) rfl
  have g10 := entryCont_bundleX (N := A + D + E + F + G + c + w) θ₀ (A + c) E F (by omega)
  have g9 := entryCont_bundleX (N := A + D + E + F + G + c + w) θ₀ (A + c + F) E D (by omega)
  have g8 := (entryCont_nestCup (l := A + c + F + D) (c := A + D + E + F + G + c + w) (by omega) θ₀ B).cast_counts
    (m' := A + 2 * B + D + E + F + G + c + w) rfl (by omega)
  have g7 := (entryCont_sh_Wop_triad (p := A) (m := A + 2 * B + D + E + G + I2 + w) θ₀ h2b (by omega) (hJ _) (hJ _)
    (hI _) hd).cast_counts (n' := A + 2 * B + D + E + F + G + c + w) (by omega) rfl
  have g6 := (entryCont_sh_Wop_triad (p := A + I2 + D + B) (m := A + B + D + G + I2 + I4 + w) θ₀ h4b (by omega)
    (hJ _) (hJ _) (hI _) hd).cast_counts (n' := A + 2 * B + D + E + G + I2 + w) (by omega) rfl
  have g5 := (entryCont_sh_Vop_triad (p := A) (m := A + B + D + G + I2 + I4 + w) θ₀ h2t (by omega) (hJ _) (hJ _)
    (hI _) hd).cast_counts (m' := A + 2 * B + 2 * D + G + I4 + w) rfl (by omega)
  have g4 := (entryCont_sh_Vop_triad (p := A + 2 * B + 2 * D) (m := A + 2 * B + 2 * D + G + I4 + w) θ₀ h4t
    (by omega) (hJ _) (hJ _) (hI _) hd).cast_counts (m' := 2 * A + 2 * B + 2 * D + 2 * G + w) rfl (by omega)
  have g3 := (entryCont_nestCap' (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts
    (n' := 2 * A + 2 * B + 2 * D + 2 * G + w) (by omega) rfl
  have g2 := (entryCont_nestCap' (l := A) (m := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts
    (n' := 2 * A + 2 * B + 2 * G + w) (by omega) rfl
  have g1 := (entryCont_nestCap' (l := 2 * A) (m := 2 * A + w) (by omega) θ₀ G).cast_counts
    (n' := 2 * A + 2 * G + w) (by omega) rfl
  have g0 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ A).cast_counts (n' := 2 * A + w) (by omega) rfl
  refine ((((((((((((((g0.mul g1).mul g2).mul g3).mul g4).mul g5).mul g6).mul g7).mul g8).mul g9).mul g10).mul g11).mul
    g12).mul g13).mul g14).congr fun θ => ?_
  simp only [net15jCutTop0, bandCross, aHalf_sq]
  rfl

theorem entryCont_net15jCutBot0 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => (net15jCutBot0 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, t10⟩ := hT
  obtain ⟨_, _, _, _⟩ := t10
  have := hJ {1, 2, 4}; have := hJ {0, 1, 4}; have := hI 3
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}; set c := J {0, 1, 4}; set I3 := I 3
  have k0 := entryCont_nestCup (l := 0) (c := w) (Nat.zero_le _) θ₀ h
  have k1 := entryCont_nestCup (l := h) (c := w + 2 * h) (by omega) θ₀ i
  have k2 := entryCont_nestCup (l := h + 2 * i) (c := w + 2 * h + 2 * i) (by omega) θ₀ j
  have k3 := entryCont_nestCup (l := h + i) (c := w + 2 * h + 2 * i + 2 * j) (by omega) θ₀ c
  have w3 := (entryCont_sh_Wop (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := h + I3 + c + (i + j) + (j + h) + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (n' := w + 2 * h + 2 * i + 2 * j + 2 * c) (by omega) rfl
  refine ((((w3.mul k3).mul k2).mul k1).mul k0).congr fun θ => ?_
  simp only [net15jCutBot0, aHalf_sq]
  rfl

end cont

/-- **The projector pair of the lower legs of `0̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut0_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {2, 3, 4})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (Z θ))
    (hZc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) Z θ₀) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Z θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ * closedVal (net15jCut0 (aHalf θ₀) J I
          (Z θ₀ * (Vop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i * Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i))) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 2, 4} + I 3 + J {0, 1, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCutTop0 (aHalf θ) J I * sh P (Z θ)) := fun θ => by
    have h1 := isTLWord_net15jCutTop0 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact h1.mul ((((hZ θ).sh P).widen (J {2, 3, 4} + J {0, 2, 4})).cast_counts (by omega) (by omega))
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}))
      (net15jCutBot0 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot0 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (P + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => net15jCutTop0 (aHalf θ) J I * sh P (Z θ)) θ₀ := fun w =>
    (entryCont_net15jCutTop0 J I θ₀ w hd hJ' hI' hT).mul (((hZc (J {2, 3, 4} + J {0, 2, 4} + w)).sh P).cast_counts (by omega) (by omega))
  have hBc : ∀ w, EntryCont w (P + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => (net15jCutBot0 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutBot0 J I θ₀ hd hJ' hI' hT w
  have key := closedVal_mid_band_Qab_root hθ₀ hr ha hb (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut0, sh_mul, mul_assoc]
  exact key

/-- **The projector pair of the upper legs of `0̂` fuses in place at the root of unity.** -/
theorem closedVal_net15jCut0_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (hc : 1 ≤ J {1, 2, 3}) (hd' : 1 ≤ J {1, 3, 4})
    {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (Z θ))
    (hZc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) Z θ₀) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) * Z θ₀)) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 3} + J {1, 3, 4} - i ≤ r - 2),
        (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) i)⁻¹ * closedVal (net15jCut0 (aHalf θ₀) J I
          ((Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) i * Wop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) i) * Z θ₀)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  set P := J {0, 2, 4} + I 3 + J {0, 1, 4} with hP
  have hTw : ∀ θ, IsTLWord (qE θ) (P + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCutTop0 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutTop0 (k := ℂ) (aHalf θ) J I hT
    rwa [aHalf_sq] at h1
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (P + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}))
      (sh P (Z θ) * net15jCutBot0 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutBot0 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1
    exact ((((hZ θ).sh P).widen (J {2, 3, 4} + J {0, 2, 4})).cast_counts (by omega) (by omega)).mul h1
  have hTc : ∀ w, EntryCont (P + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => (net15jCutTop0 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    entryCont_net15jCutTop0 J I θ₀ w hd hJ' hI' hT
  have hBc : ∀ w, EntryCont w (P + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w)
      (fun θ => sh P (Z θ) * net15jCutBot0 (aHalf θ) J I) θ₀ := fun w =>
    (((hZc (J {2, 3, 4} + J {0, 2, 4} + w)).sh P).cast_counts (by omega) (by omega)).mul
      (entryCont_net15jCutBot0 J I θ₀ hd hJ' hI' hT w)
  have key := closedVal_mid_band_Qab_root hθ₀ hr hc hd' (hJ _) (hJ _) hTw hBw hTc hBc
  simp only [sh_mul, mul_assoc] at key
  simp only [net15jCut0, sh_mul, mul_assoc]
  exact key

/-- **Gluing along the tetrahedron `0̂` by the 4-band cut at the root of unity**: for a continuous family of words `X`
from the lower legs `(013, 123)` to the upper legs `(012, 023)` and the Schur hypothesis at `θ₀` on the channels within
the level, the network with `Q(012, 023) X Q(013, 123)` in its dumbbell of `0̂` is the sum over the common channels of
`κ_j⁻¹ κ_i⁻¹ x_i` times the network with `V_j W_i` there. -/
theorem closedVal_net15jCut0_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {2, 3, 4}) (hc : 1 ≤ J {1, 2, 3})
    (hd' : 1 ≤ J {1, 3, 4}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
        (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter (fun j => J {1, 2, 3} + J {1, 3, 4} - j ≤ r - 2),
      Wop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j * X θ₀ * Vop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i =
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          x i • jwAt (qE θ₀) 0 (J {1, 2, 4} + J {2, 3, 4} - 2 * i) else 0) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) * X θ₀ *
      Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
          (fun j => J {1, 2, 3} + J {1, 3, 4} - j ≤ r - 2),
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ * x i *
            closedVal (net15jCut0 (aHalf θ₀) J I (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j *
              Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJa := hJ {1, 2, 4}; have hJb := hJ {2, 3, 4}; have hJc := hJ {1, 2, 3}; have hJd := hJ {1, 3, 4}
  have hQc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w)
      (fun θ => Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ) θ₀ := fun w =>
    (entryCont_Qab (N := J {1, 2, 3} + J {1, 3, 4} + w) (by omega) θ₀
      (fun j hj => hd j (by have := max_le hJc hJd; omega))).mul (hXc w)
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_ (fun Y => closedVal (net15jCut0 (aHalf θ₀) J I Y)) ?_ (X θ₀) x
    ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hd t (by omega)
  · intro z Y
    simp only [net15jCut0, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jCut0_Qab_root hθ₀ hr J I hJ hI hT ha hb
      (Z := fun θ => Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ)) hQc
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ J {1, 2, 4} := by have := min_le_left (J {1, 2, 4}) (J {2, 3, 4}); omega
    have hib : i ≤ J {2, 3, 4} := by have := min_le_right (J {1, 2, 4}) (J {2, 3, 4}); omega
    exact closedVal_net15jCut0_Qcd_root hθ₀ hr J I hJ hI hT hc hd'
      (Z := fun θ => X θ * (Vop (qE θ) (J {1, 2, 4}) (J {2, 3, 4}) i * Wop (qE θ) (J {1, 2, 4}) (J {2, 3, 4}) i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hd w))

/-- **Gluing along `0̂` at the root of unity, Schur discharged**: `closedVal_net15jCut0_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_net15jCut0_glue_root_schur {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {2, 3, 4}) (hc : 1 ≤ J {1, 2, 3})
    (hd' : 1 ≤ J {1, 3, 4}) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) X θ₀) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) * X θ₀ *
      Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
          (fun j => J {1, 2, 3} + J {1, 3, 4} - j ≤ r - 2),
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (X θ₀) i *
            closedVal (net15jCut0 (aHalf θ₀) J I (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j *
              Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)) else 0 := by
  have hr3 : 3 ≤ r := by have := hJ {1, 2, 4}; omega
  exact closedVal_net15jCut0_glue_root hθ₀ hr J I hJ hI hT ha hb hc hd' hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

/-- **Gluing along the tetrahedron `0̂` at the root of unity, against the mirrored cut word of `1̂`** of a second
colouring `(J', I')` (crossings kept) whose lower and upper legs have the strand counts of the host's slot: the gluing
of `01345` and `12345` along `1345`. -/
theorem closedVal_net15jCut0_glue_root_cut1RH {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {2, 3, 4}) (hc : 1 ≤ J {1, 2, 3})
    (hd' : 1 ≤ J {1, 3, 4}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (hn : J' {0, 2, 4} + J' {2, 3, 4} = J {1, 2, 4} + J {2, 3, 4})
    (hm : J' {0, 3, 4} + J' {0, 2, 3} = J {1, 2, 3} + J {1, 3, 4}) :
    closedVal (net15jCut0 (aHalf θ₀) J I (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) *
      net15jCut1RH (aHalf θ₀) J' I' * Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
          (fun i => J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
          (fun j => J {1, 2, 3} + J {1, 3, 4} - j ≤ r - 2),
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (net15jCut1RH (aHalf θ₀) J' I') i *
            closedVal (net15jCut0 (aHalf θ₀) J I (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j *
              Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i)) else 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ'' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hI'' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  exact closedVal_net15jCut0_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd'
    (X := fun θ => net15jCut1RH (aHalf θ) J' I')
    (fun θ => by
      have h1 := isTLWord_net15jCut1RH (k := ℂ) (aHalf θ) J' I' hT'
      rw [aHalf_sq] at h1
      exact h1.cast_counts hn hm)
    (fun w => (entryCont_net15jCut1RH J' I' θ₀ w hd hJ'' hI'' hT').cast_counts (by rw [hn]) (by rw [hm]))


end Lightlike.TV
