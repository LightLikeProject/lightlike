import Mathlib
import Lightlike.TuraevViro.Star33Opening
import Lightlike.TuraevViro.CraneYetterArcWord

/-!
# The 15j network opened at the band of `3̂` is a Temperley–Lieb element

The opened network `net15jOpen3` is a word of the model from the `I 3` strands of the band to themselves
(`isTLWord_net15jOpen3`), so it lies in the Temperley–Lieb subalgebra on those strands (`net15jOpen3_mem`). Hence
the opening identity holds with the triads and the nonvanishing quantum integers only
(`closedVal_net15j_eq_mtr_open3_of_triads`). A word stays a word with strands added on the right
(`IsTLWord.widen`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A word with `t` more strands on the right. -/
theorem IsTLWord.widen {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (h : IsTLWord q n m X) (t : ℕ) :
    IsTLWord q (n + t) (m + t) X := by
  induction h with
  | one => exact IsTLWord.one _
  | csub _ hZ ih => exact IsTLWord.csub ih (tlSub_mono (e := modelE q) (by omega) hZ)
  | cup j _ hj ih => exact (IsTLWord.cup j ih (by omega)).cast_counts rfl (by omega)
  | cap j _ hj ih => exact IsTLWord.cap j (ih.cast_counts rfl (by omega)) (by omega)

end Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section open3

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The top of the rotated network: the cap of `024`, the part of the network above that arc, and the top vertices
of `1̂`, `0̂`, `3̂` with the bottom vertices of `1̂`, `0̂`. -/
lemma net15jRotTop_eq :
    (net15jRotTop a J I : Module.End k (ModelSpace k)) =
      nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (net15jUpper a J I) *
      (sh (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
          (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) *
        sh (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
          (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
        sh 0 (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
        sh (I 3 + J {0, 1, 4} + I 0) (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
        sh (I 3 + J {0, 1, 4}) (Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2))) := by
  simp only [net15jRotTop, net15jUpper, sh_mul, sh_sh, sh_nestCap, sh_nestCup, bandCross, sh_bundleX_add, mul_assoc]
  simp only [two_mul, zero_add, add_assoc, add_comm, add_left_comm]

/-- **The 15j network opened at the band of `3̂` is a word** from the `I 3` strands of the band to themselves. -/
theorem isTLWord_net15jOpen3 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (I 3) (I 3) (net15jOpen3 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t4t, t2t, t4b, t2b, t1t, t0t, t3t, t1b, t0b, t3b⟩ := hT
  have hU := ((isTLWord_net15jUpper (k := k) a J I t2b t2t t4b t4t).sh (J {0, 2, 4})).widen (J {0, 2, 4} + I 3)
  obtain ⟨_, _, _⟩ := t1t.arms; obtain ⟨_, _, _⟩ := t0t.arms; obtain ⟨_, _, _⟩ := t3t.arms
  obtain ⟨_, _, _⟩ := t1b.arms; obtain ⟨_, _, _⟩ := t0b.arms; obtain ⟨_, _, _⟩ := t3b.arms
  clear t4t t2t t4b t2b t1t t0t t3t t1b t0b t3b
  rw [net15jOpen3, net15jRotTop_eq]
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set D := J {0, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I3 := I 3
  unfold net15jRotBase
  simp only []
  -- the bend of the band and the base, translated by `2 I3`
  have u0 : IsTLWord q I3 (3 * I3) (nestCup q I3 I3) := (isTLWord_nestCup q (le_refl I3) I3).cast_counts rfl (by omega)
  have k1 : IsTLWord q (3 * I3) (3 * I3 + 2 * i) (nestCup q (2 * I3) i) := isTLWord_nestCup q (by omega) i
  have k2 : IsTLWord q (3 * I3 + 2 * i) (3 * I3 + 2 * i + 2 * j) (nestCup q (2 * I3 + 2 * i) j) :=
    isTLWord_nestCup q (by omega) j
  have k3 : IsTLWord q (3 * I3 + 2 * i + 2 * j) (3 * I3 + 2 * i + 2 * j + 2 * c) (nestCup q (2 * I3 + i) c) :=
    isTLWord_nestCup q (by omega) c
  have k4 : IsTLWord q (3 * I3 + 2 * i + 2 * j + 2 * c) (3 * I3 + 2 * i + 2 * j + 2 * c + 2 * h)
      (nestCup q (2 * I3 + 2 * i + 2 * j + 2 * c) h) := isTLWord_nestCup q (by omega) h
  have w3 : IsTLWord q (3 * I3 + 2 * i + 2 * j + 2 * c + 2 * h) (4 * I3 + i + c + 2 * j + 2 * h)
      (sh (2 * I3) (Wop q i c ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := 2 * I3) (x := i) (y := c) (f := (i + c - I3) / 2) (m := 4 * I3 + i + c + 2 * j + 2 * h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have c0 : IsTLWord q (4 * I3 + i + c + 2 * j + 2 * h) (2 * I3 + i + c + 2 * j + 2 * h) (nestCap q I3 I3) :=
    (isTLWord_nestCap q (m := 2 * I3 + i + c + 2 * j + 2 * h) (by omega) I3).cast_counts (by omega) rfl
  -- the top, with the bent band on the right
  have w0 : IsTLWord q (2 * I3 + i + c + 2 * j + 2 * h) (2 * I3 + c + I0 + j + 2 * h)
      (sh (I3 + c) (Wop q i j ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + c) (x := i) (y := j) (f := (i + j - I0) / 2) (m := 2 * I3 + c + I0 + j + 2 * h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w1 : IsTLWord q (2 * I3 + c + I0 + j + 2 * h) (2 * I3 + c + I0 + I1 + h)
      (sh (I3 + c + I0) (Wop q j h ((j + h - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + c + I0) (x := j) (y := h) (f := (j + h - I1) / 2) (m := 2 * I3 + c + I0 + I1 + h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have v3 : IsTLWord q (2 * I3 + c + I0 + I1 + h) (I3 + c + I0 + I1 + 2 * h + A)
      (sh 0 (Vop q h A ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := 0) (x := h) (y := A) (f := (h + A - I3) / 2) (m := 2 * I3 + c + I0 + I1 + h)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v0 : IsTLWord q (I3 + c + I0 + I1 + 2 * h + A) (I3 + c + I1 + 2 * h + A + E + F)
      (sh (h + A + c) (Vop q E F ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
      (m := I3 + c + I0 + I1 + 2 * h + A) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v1 : IsTLWord q (I3 + c + I1 + 2 * h + A + E + F) (I3 + c + 2 * h + A + E + F + D + G)
      (sh (h + A + c + E + F) (Vop q D G ((D + G - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A + c + E + F) (x := D) (y := G) (f := (D + G - I1) / 2)
      (m := I3 + c + I1 + 2 * h + A + E + F) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have up : IsTLWord q (I3 + c + 2 * h + A + E + F + D + G) (2 * h + I3) (sh h (net15jUpper a J I)) :=
    hU.cast_counts (by omega) (by omega)
  have c1 : IsTLWord q (2 * h + I3) I3 (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := I3) (by omega) h).cast_counts (by omega) rfl
  have mid := (((v1.mul v0).mul v3).mul w1).mul w0
  have base := (((w3.mul k4).mul k3).mul k2).mul k1
  exact ((((c1.mul up).mul mid).mul c0).mul base).mul u0

/-- **The 15j network opened at the band of `3̂` is a Temperley–Lieb element of `I 3` strands.** -/
theorem net15jOpen3_mem (hT : Net15jAdmissible J I) :
    net15jOpen3 a J I ∈ CSub (k := k) (a ^ 2) (I 3 - 1) :=
  (isTLWord_net15jOpen3 a J I hT).mem_CSub

/-- **The opening identity of the 15j network at the band of `3̂`**, with the triads and the nonvanishing quantum
integers as the only hypotheses. -/
theorem closedVal_net15j_eq_mtr_open3_of_triads (hT : Net15jAdmissible J I)
    (hd024 : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hd3 : ∀ j, j < I 3 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    closedVal (net15j a J I : Module.End k (ModelSpace k)) =
      mtr (a ^ 2) (I 3) (jwAt (a ^ 2) 0 (I 3) * net15jOpen3 a J I * jwAt (a ^ 2) 0 (I 3)) := by
  obtain ⟨t4t, t2t, t4b, t2b, t1t, t0t, t3t, t1b, t0b, t3b⟩ := hT
  exact closedVal_net15j_eq_mtr_open3 a J I ⟨t4t, t2t, t4b, t2b, t1t, t0t, t3t, t1b, t0b, t3b⟩ hd024 hd3
    (net15jArc_mem a J I t3b t0b t1b t3t t0t t1t t2b t2t t4b t4t)
    (net15jOpen3_mem a J I ⟨t4t, t2t, t4b, t2b, t1t, t0t, t3t, t1b, t0b, t3b⟩)

end open3

end Lightlike.TV
