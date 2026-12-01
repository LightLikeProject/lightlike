import Mathlib
import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TemperleyLieb.Rotation
import Lightlike.TuraevViro.CraneYetterNet15jMove

/-!
# The 15j network opened at the band of `3̂`

The rotated 15j network `net15jRot` is the Markov trace of the network opened at the band of `3̂`, `net15jOpen3`,
between two Jones–Wenzl projectors (`closedVal_net15jRot_eq_mtr`). The opened network bends the band by a cap and a
cup around the base of the network (the cups and the bottom vertex of `3̂`). Its Markov closure adds a second cap and
cup on the right, so the band makes two zigzags around that base. That base creates its strands at the left end
(`isCreation_net15jRotBase`). The closing cap passes through the top of the network (`nestCap_mul_net15jRotTop`), and the
two zigzags undo each other by the rotation lemma `rotInv_rot`.

The operators that pass a translated operator to their left (`pass_cup`, `pass_cap`, `pass_Vop`, `pass_Wop`,
`pass_bundleX`) give the creation property of a word.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

theorem pass_cup (q : kˣ) {l i s : ℕ} (h : l ≤ s) (Y Z : Module.End k (ModelSpace k)) :
    nestCup q l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup q l i * Z) :=
  push_aux (nestCup_comm_sh q h Y i) Z

theorem pass_cap (q : kˣ) {l i s : ℕ} (h : l + 2 * i ≤ s) (Y Z : Module.End k (ModelSpace k)) :
    nestCap q l i * (sh s Y * Z) = sh (s - 2 * i) Y * (nestCap q l i * Z) := by
  have h1 := nestCap_comm_sh q (s := s - 2 * i) (l := l) (by omega) Y i
  rw [show s - 2 * i + 2 * i = s by omega] at h1
  exact push_aux h1 Z

theorem pass_Vop (q : kˣ) {p x y f s : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ s)
    (Y Z : Module.End k (ModelSpace k)) :
    sh p (Vop q x y f) * (sh s Y * Z) = sh (s + 2 * f) Y * (sh p (Vop q x y f) * Z) := by
  have h1 := sh_Vop_comm_sh q p hfx hfy (sh (s - p - (x + y - 2 * f)) Y)
  rw [sh_sh, sh_sh, show p + (x + y - 2 * f) + (s - p - (x + y - 2 * f)) = s by omega,
    show p + (x + y) + (s - p - (x + y - 2 * f)) = s + 2 * f by omega] at h1
  exact push_aux h1 Z

theorem pass_Wop (q : kˣ) {p x y f s : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ s)
    (Y Z : Module.End k (ModelSpace k)) :
    sh p (Wop q x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop q x y f) * Z) := by
  have h1 := sh_Wop_comm_sh q p hfx hfy (sh (s - p - (x + y)) Y)
  rw [sh_sh, sh_sh, show p + (x + y) + (s - p - (x + y)) = s by omega,
    show p + (x + y - 2 * f) + (s - p - (x + y)) = s - 2 * f by omega] at h1
  exact push_aux h1 Z

theorem pass_bundleX (a : kˣ) {s₀ m n s : ℕ} (h : s₀ + m + n ≤ s) (Y Z : Module.End k (ModelSpace k)) :
    bundleX (a : k) (eA a) s₀ m n * (sh s Y * Z) = sh s Y * (bundleX (a : k) (eA a) s₀ m n * Z) :=
  push_aux (bundleX_comm_sh a s₀ m n h Y) Z

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

section opening

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The base of the rotated network, translated, is the translate of the base. -/
lemma net15jRotBase_eq_sh (s : ℕ) :
    (net15jRotBase a J I s : Module.End k (ModelSpace k)) = sh s (net15jRotBase a J I 0) := by
  simp only [net15jRotBase, sh_mul, sh_sh, sh_nestCup, zero_add, add_zero]
  simp only [add_assoc, add_comm, add_left_comm]

/-- The width of the base of the rotated network. -/
def rotBaseWidth : ℕ := I 3 + (J {1, 2, 4} + J {0, 1, 4} + 2 * J {2, 3, 4} + 2 * J {0, 2, 4})

/-- **The base of the rotated network creates its strands at the left end.** -/
theorem isCreation_net15jRotBase (hT : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    IsCreation (rotBaseWidth J I) (net15jRotBase a J I 0 : Module.End k (ModelSpace k)) := by
  intro Y
  obtain ⟨h1, h2, h3, h4⟩ := hT
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [net15jRotBase, rotBaseWidth, mul_assoc]
  simp (disch := omega) only [pass_cup, pass_Wop]
  simp only [mul_one]
  congr 2
  omega

/-- The arms of a vertex of a triad: `2 e + c = x + y`, `e ≤ x`, `e ≤ y` for `e = (x + y - c) / 2`. -/
lemma IsTriad.arms {x y c : ℕ} (h : IsTriad x y c) :
    2 * ((x + y - c) / 2) + c = x + y ∧ (x + y - c) / 2 ≤ x ∧ (x + y - c) / 2 ≤ y := by
  obtain ⟨h1, h2, h3, h4⟩ := h; omega

/-- The triads of the ten vertices of the 15j network (each a pair of faces and the tetrahedron they fuse into). -/
def Net15jAdmissible : Prop :=
  IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧
  IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1) ∧ IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧
  IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧ IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧
  IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧ IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)

/-- **The top of the rotated network annihilates its strands**: an operator on the strands after them passes. -/
theorem net15jRotTop_mul_sh (hT : Net15jAdmissible J I) (Y : Module.End k (ModelSpace k)) :
    net15jRotTop a J I * sh (rotBaseWidth J I) Y = Y * net15jRotTop a J I := by
  obtain ⟨T4, T2, T4', T2', T1, T0, T3, T1', T0', T3'⟩ := hT
  obtain ⟨_, _, _⟩ := T4.arms; obtain ⟨_, _, _⟩ := T2.arms; obtain ⟨_, _, _⟩ := T4'.arms
  obtain ⟨_, _, _⟩ := T2'.arms; obtain ⟨_, _, _⟩ := T1.arms; obtain ⟨_, _, _⟩ := T0.arms
  obtain ⟨_, _, _⟩ := T3.arms; obtain ⟨_, _, _⟩ := T1'.arms; obtain ⟨_, _, _⟩ := T0'.arms
  obtain ⟨_, _, _⟩ := T3'.arms
  clear T4 T2 T4' T2' T1 T0 T3 T1' T0' T3'
  have pU : ∀ {l i s : ℕ} (s' : ℕ), l ≤ s → s' = s + 2 * i → ∀ Z : Module.End k (ModelSpace k),
      nestCup (a ^ 2) l i * (sh s Y * Z) = sh s' Y * (nestCup (a ^ 2) l i * Z) :=
    fun s' h e Z => e ▸ pass_cup _ h Y Z
  have pC : ∀ {l i s : ℕ} (s' : ℕ), l + 2 * i ≤ s → s' + 2 * i = s → ∀ Z : Module.End k (ModelSpace k),
      nestCap (a ^ 2) l i * (sh s Y * Z) = sh s' Y * (nestCap (a ^ 2) l i * Z) :=
    fun {l i s} s' h e Z => by rw [pass_cap _ h Y Z, show s - 2 * i = s' by omega]
  have pV : ∀ {p x y f s : ℕ} (s' : ℕ), f ≤ x → f ≤ y → p + (x + y - 2 * f) ≤ s → s' = s + 2 * f →
      ∀ Z : Module.End k (ModelSpace k),
      sh p (Vop (a ^ 2) x y f) * (sh s Y * Z) = sh s' Y * (sh p (Vop (a ^ 2) x y f) * Z) :=
    fun s' hx hy h e Z => e ▸ pass_Vop _ hx hy h Y Z
  have pW : ∀ {p x y f s : ℕ} (s' : ℕ), f ≤ x → f ≤ y → p + (x + y) ≤ s → s' + 2 * f = s →
      ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop (a ^ 2) x y f) * (sh s Y * Z) = sh s' Y * (sh p (Wop (a ^ 2) x y f) * Z) :=
    fun {p x y f s} s' hx hy h e Z => by rw [pass_Wop _ hx hy h Y Z, show s - 2 * f = s' by omega]
  have pX : ∀ {s₀ m n s : ℕ}, s₀ + m + n ≤ s → ∀ Z : Module.End k (ModelSpace k),
      bundleX (a : k) (eA a) s₀ m n * (sh s Y * Z) = sh s Y * (bundleX (a : k) (eA a) s₀ m n * Z) :=
    fun h Z => pass_bundleX a h Y Z
  rw [← mul_one (sh (rotBaseWidth J I) Y)]
  simp only [net15jRotTop, rotBaseWidth, bandCross, mul_assoc]
  simp (disch := omega) only [pW (I 3 + J {0, 1, 4} + I 0 + J {2, 3, 4} + 2 * J {0, 2, 4})]
  simp (disch := omega) only [pW (I 3 + J {0, 1, 4} + I 0 + I 1 + J {0, 2, 4})]
  simp (disch := omega) only [pV (J {0, 1, 4} + I 0 + I 1 + 2 * J {0, 2, 4} + J {0, 1, 2})]
  simp (disch := omega) only [pV (J {0, 1, 4} + I 1 + 2 * J {0, 2, 4} + J {0, 1, 2} + J {1, 2, 3} + J {1, 3, 4})]
  simp (disch := omega) only [pV (J {0, 1, 4} + 2 * J {0, 2, 4} + J {0, 1, 2} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3})]
  simp (disch := omega) only [pX]
  simp (disch := omega) only [pU (J {0, 1, 4} + 2 * J {0, 2, 4} + J {0, 1, 2} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + 2 * J {0, 1, 3})]
  simp (disch := omega) only [pW (2 * J {0, 2, 4} + J {0, 1, 2} + J {1, 2, 3} + J {0, 3, 4} + J {0, 2, 3} + 2 * J {0, 1, 3} + I 2)]
  simp (disch := omega) only [pW (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 3, 4} + J {0, 2, 3} + J {0, 1, 3} + I 2 + I 4)]
  simp (disch := omega) only [pV (2 * J {0, 2, 4} + J {0, 1, 2} + 2 * J {0, 3, 4} + J {0, 2, 3} + 2 * J {0, 1, 3} + I 4)]
  simp (disch := omega) only [pV (2 * J {0, 2, 4} + 2 * J {0, 1, 2} + 2 * J {0, 3, 4} + 2 * J {0, 2, 3} + 2 * J {0, 1, 3})]
  simp (disch := omega) only [pC (2 * J {0, 2, 4} + 2 * J {0, 1, 2} + 2 * J {0, 2, 3} + 2 * J {0, 1, 3})]
  simp (disch := omega) only [pC (2 * J {0, 2, 4} + 2 * J {0, 1, 2} + 2 * J {0, 2, 3})]
  simp (disch := omega) only [pC (2 * J {0, 2, 4} + 2 * J {0, 1, 2})]
  simp (disch := omega) only [pC (2 * J {0, 2, 4})]
  simp (disch := omega) only [pC 0]
  rw [sh_zero_left, mul_one]

/-- The projector of the band of `3̂` passes the top of the rotated network into its top vertex of `3̂`. -/
theorem net15jRotTop_mul_jwAt (hT : Net15jAdmissible J I) (hd : ∀ j, j < I 3 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    net15jRotTop a J I * jwAt (a ^ 2) 0 (I 3) = (net15jRotTop a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨-, -, -, -, -, -, T3, -, -, -⟩ := hT
  obtain ⟨e3, -, -⟩ := T3.arms
  have idem := jwAt_idem (k := k) (a ^ 2) (le_refl (I 3)) hd
  have pJ : ∀ {s : ℕ} (Y Z : Module.End k (ModelSpace k)), I 3 ≤ s →
      sh s Y * (jwAt (a ^ 2) 0 (I 3) * Z) = jwAt (a ^ 2) 0 (I 3) * (sh s Y * Z) :=
    fun Y Z h => push_aux (jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Y).symm Z
  have pA : ∀ Z : Module.End k (ModelSpace k),
      sh 0 (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
        (jwAt (a ^ 2) 0 (I 3) * Z) =
      sh 0 (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) * Z := by
    intro Z
    rw [sh_zero_left, Vop, show J {0, 2, 4} + J {0, 1, 2} - 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) = I 3 by
      omega]
    have idem' : ∀ X : Module.End k (ModelSpace k),
        X * jwAt (a ^ 2) 0 (I 3) * jwAt (a ^ 2) 0 (I 3) = X * jwAt (a ^ 2) 0 (I 3) := fun X => by
      rw [mul_assoc, idem]
    simp only [← mul_assoc, idem']
  conv_lhs => rw [← mul_one (jwAt (a ^ 2) 0 (I 3))]
  conv_rhs => rw [← mul_one (net15jRotTop a J I)]
  simp only [net15jRotTop, mul_assoc]
  simp (disch := omega) only [pJ, pA]

/-- **(i-b) The rotated 15j network is the Markov trace of the network opened at the band of `3̂`**, between two
projectors, given that the opened network is a Temperley–Lieb element of `I 3` strands. -/
theorem closedVal_net15jRot_eq_mtr (hT : Net15jAdmissible J I)
    (hd : ∀ j, j < I 3 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hO : net15jOpen3 a J I ∈ CSub (k := k) (a ^ 2) (I 3 - 1)) :
    closedVal (net15jRot a J I : Module.End k (ModelSpace k)) =
      mtr (a ^ 2) (I 3) (jwAt (a ^ 2) 0 (I 3) * net15jOpen3 a J I * jwAt (a ^ 2) 0 (I 3)) := by
  have hB := isCreation_net15jRotBase (k := k) a J I hT.2.2.2.2.2.2.2.2.2
  have hOp : net15jOpen3 a J I * jwAt (a ^ 2) 0 (I 3) = (net15jOpen3 a J I : Module.End k (ModelSpace k)) := by
    have c1 := jwAt_mul_nestCup (k := k) (a ^ 2) (le_refl (I 3)) (I 3)
    have c2 := jwAt_mul_nestCap (k := k) (a ^ 2) (le_refl (I 3)) (I 3)
    have c3 := jwAt_comm_sh (k := k) (a ^ 2) (u := 0) (n := I 3) (s := 2 * I 3) (by omega)
      (net15jRotBase a J I 0)
    rw [net15jOpen3, net15jRotBase_eq_sh, mul_assoc, ← c1, ← mul_assoc, mul_assoc _ (sh _ _), ← c3,
      ← mul_assoc, mul_assoc (net15jRotTop a J I), ← c2, ← mul_assoc, net15jRotTop_mul_jwAt a J I hT hd]
  rcases Nat.eq_zero_or_pos (I 3) with h0 | hpos
  · have e0 : (jwAt (a ^ 2) 0 0 : Module.End k (ModelSpace k)) = 1 := rfl
    simp only [mtr, mul_one, one_mul, net15jOpen3, net15jRot, h0, nestCap, nestCup, mul_zero, e0]
  have hp : (jwAt (a ^ 2) 0 (I 3) : Module.End k (ModelSpace k)) ∈ CSub (a ^ 2) (I 3 - 1) := by
    simpa using jwAt_mem (k := k) (a ^ 2) 0 (I 3)
  rw [mul_assoc, hOp, mtr_mul_comm (a ^ 2) hpos hp hO, hOp, mtr]
  have hcap := net15jRotTop_mul_sh (k := k) a J I hT (nestCap (a ^ 2) 0 (I 3))
  rw [sh_nestCap, zero_add] at hcap
  have hcap' : ∀ Z : Module.End k (ModelSpace k), nestCap (a ^ 2) 0 (I 3) * (net15jRotTop a J I * Z) =
      net15jRotTop a J I * (nestCap (a ^ 2) (rotBaseWidth J I) (I 3) * Z) := fun Z => push_aux hcap.symm Z
  have hrot := rotInv_rot (a ^ 2) hB (I 3) (by simp [rotBaseWidth])
  simp only [rotInv, rot, sh_mul, sh_sh, sh_nestCap, sh_nestCup, zero_add, mul_assoc] at hrot
  rw [← two_mul] at hrot
  rw [net15jOpen3, net15jRotBase_eq_sh a J I (2 * I 3)]
  simp only [mul_assoc]
  rw [hcap', hrot, net15jRot]

/-- **The opening identity of the 15j network at the band of `3̂`**: its closed value is the Markov trace of the
opened network between two projectors. Hypotheses: the triads; nonvanishing quantum integers below `f024` and `I 3`;
the two band operators are Temperley–Lieb elements. -/
theorem closedVal_net15j_eq_mtr_open3 (hT : Net15jAdmissible J I)
    (hd024 : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hd3 : ∀ j, j < I 3 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hArc : net15jArc a J I ∈ CSub (k := k) (a ^ 2) (J {0, 2, 4} - 1))
    (hO : net15jOpen3 a J I ∈ CSub (k := k) (a ^ 2) (I 3 - 1)) :
    closedVal (net15j a J I : Module.End k (ModelSpace k)) =
      mtr (a ^ 2) (I 3) (jwAt (a ^ 2) 0 (I 3) * net15jOpen3 a J I * jwAt (a ^ 2) 0 (I 3)) := by
  rw [closedVal_net15j_eq_rot a J I hd024 hArc, closedVal_net15jRot_eq_mtr a J I hT hd3 hO]

end opening

end Lightlike.TV
