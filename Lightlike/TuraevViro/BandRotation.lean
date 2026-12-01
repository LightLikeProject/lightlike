import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TemperleyLieb.Rotation
import Lightlike.TemperleyLieb.VertexBend
import Lightlike.TemperleyLieb.WordMembership

/-!
# Moving the first band of a closed word to the right end

A closed word `T · B` (the state `B` creates the strands of a slice, the costate `T` closes them) keeps its closed
value when the first band of the slice, of `A` strands, is taken over the point at infinity to the right end: the
state becomes the rotation `rot q A B` of the creation operator, and the costate becomes
`nestCap q 0 A · sh_A T · nestCup q 0 A` (`closedVal_rot_band`).

The proof writes the moved word as the Markov trace of an operator `O` on the band (`bandOpen`), the same operator
as the left closure of `O` is the original word by two snake identities, and the left closure of a band whose
projector the operator absorbs is its Markov trace (`closedVal_left_eq_mtr`). The operator is a Temperley–Lieb element
because it is a word (`IsTLWord.mem_CSub`), and it absorbs the projector on the band when the costate does, by the
slide of the projector through the rainbow of cups (`jwAt_mul_nestCup_slide`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- A word from no strands is a creation operator. -/
theorem _root_.Lightlike.TemperleyLieb.IsTLWord.isCreation {q : kˣ} {m : ℕ} {B : Module.End k (ModelSpace k)} (hB : IsTLWord q 0 m B) :
    IsCreation m B := by
  intro Y
  induction hB with
  | one => rw [sh_zero_left, one_mul, mul_one]
  | @csub m X Z _ hZ ih => rw [mul_assoc, ih, ← mul_assoc, CSub_comm_sh_pred q hZ, mul_assoc]
  | @cup m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, cupOp_comm_sh q hj, mul_assoc]
  | @cap m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, capOp_comm_sh q hj, mul_assoc]

/-- A word acts on its strands only: it carries an operator translated beyond them. -/
theorem _root_.Lightlike.TemperleyLieb.IsTLWord.add_right {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) (p : ℕ) :
    IsTLWord q (n + p) (m + p) X := by
  induction hX with
  | one => exact IsTLWord.one _
  | @csub m X Z _ hZ ih => exact ih.csub (tlSub_mono (by omega) hZ)
  | @cup m X j _ hj ih => rw [show m + 2 + p = m + p + 2 by ring]; exact ih.cup j (by omega)
  | @cap m X j _ hj ih =>
    exact (show IsTLWord q (n + p) (m + p + 2) _ by rwa [show m + p + 2 = m + 2 + p by ring]).cap j (by omega)

/-- The band of `A` strands opened: the costate on the right of a cup, the state on the right of a cap. -/
noncomputable def bandOpen (q : kˣ) (A : ℕ) (T B : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  sh A T * nestCup q 0 A * nestCap q 0 A * sh A B

theorem isTLWord_bandOpen {q : kˣ} {A s : ℕ} {B T : Module.End k (ModelSpace k)} (hB : IsTLWord q 0 (A + s) B)
    (hT : IsTLWord q (A + s) 0 T) : IsTLWord q A A (bandOpen q A T B) := by
  have h1 : IsTLWord q A (A + s + A) (sh A B) := by simpa using hB.sh A
  have h2 := isTLWord_nestCap (k := k) q (l := 0) (m := s) (by omega) A
  rw [show s + 2 * A = A + s + A by ring] at h2
  have h3 : IsTLWord q s (s + 2 * A) (nestCup q 0 A) := isTLWord_nestCup q (by omega) A
  have h4 := hT.sh A
  rw [show A + s + A = s + 2 * A by ring, zero_add] at h4
  exact ((h4.mul h3).mul h2).mul h1

/-- The left closure of the opened band is the original word (two snakes). -/
theorem left_closure_bandOpen (q : kˣ) (A : ℕ) (T B : Module.End k (ModelSpace k)) :
    nestCap q 0 A * sh A (bandOpen q A T B) * nestCup q 0 A = T * B := by
  have hB : sh (2 * A) B * nestCup q 0 A = nestCup q 0 A * B := by
    have := nestCup_comm_sh (k := k) q (le_refl 0) B A
    rw [sh_zero_left, zero_add] at this; exact this.symm
  have hT : nestCap q 0 A * sh (2 * A) T = T * nestCap q 0 A := by
    have := nestCap_comm_sh (k := k) q (le_refl 0) T A
    rwa [sh_zero_left, zero_add] at this
  have s1 : nestCap q A A * nestCup q 0 A = (1 : Module.End k (ModelSpace k)) := by
    have := nestCap_shift_mul_nestCup (k := k) q 0 A; rwa [zero_add] at this
  have s2 : nestCap q 0 A * nestCup q A A = (1 : Module.End k (ModelSpace k)) := by
    have := nestCap_mul_nestCup_shift (k := k) q 0 A; rwa [zero_add] at this
  unfold bandOpen
  rw [sh_mul, sh_mul, sh_mul, sh_sh, sh_sh, sh_nestCup, sh_nestCap, zero_add, ← two_mul]
  calc nestCap q 0 A * (sh (2 * A) T * nestCup q A A * nestCap q A A * sh (2 * A) B) * nestCup q 0 A
      = (nestCap q 0 A * sh (2 * A) T) * nestCup q A A * nestCap q A A * (sh (2 * A) B * nestCup q 0 A) := by
        simp only [mul_assoc]
    _ = T * (nestCap q 0 A * nestCup q A A) * (nestCap q A A * nestCup q 0 A) * B := by
        rw [hT, hB]; simp only [mul_assoc]
    _ = T * B := by rw [s1, s2, mul_one, mul_one]

/-- **The first band of a closed word taken to the right end**: for a state word `B` and a costate word `T` on the
slice of `A + s` strands, `T` absorbing the projector on the first band,
`closedVal (N*(0, A) sh_A T N(0, A) · rot A B) = closedVal (T B)`. -/
theorem closedVal_rot_band (q : kˣ) {A s : ℕ} (hd : ∀ j, j < A → chebD (loopVal q) j ≠ 0)
    {B T : Module.End k (ModelSpace k)} (hB : IsTLWord q 0 (A + s) B) (hT : IsTLWord q (A + s) 0 T)
    (hTp : T * jwAt q 0 A = T) :
    closedVal (nestCap q 0 A * sh A T * nestCup q 0 A * rot q A B) = closedVal (T * B) := by
  have hO : bandOpen q A T B ∈ CSub q (A - 1) := (isTLWord_bandOpen hB hT).mem_CSub
  have hp : jwAt q 0 A * bandOpen q A T B = bandOpen q A T B := by
    have hmem : (jwAt q 0 A : Module.End k (ModelSpace k)) ∈ CSub q (A - 1) := by
      simpa using jwAt_mem (k := k) q 0 A
    have hc : jwAt q 0 A * sh A T = sh A T * jwAt q 0 A := CSub_comm_sh_pred q hmem T
    have hs := jwAt_mul_nestCup_slide (k := k) q (l := 0) (i := A) (m := A) le_rfl hd
    rw [zero_add, Nat.sub_self] at hs
    have hTA : sh A T * jwAt q A A = sh A T := by
      rw [show (jwAt q A A : Module.End k (ModelSpace k)) = sh A (jwAt q 0 A) by rw [sh_jwAt, zero_add], ← sh_mul,
        hTp]
    unfold bandOpen
    simp only [mul_assoc]
    rw [← mul_assoc (jwAt q 0 A), hc, mul_assoc, ← mul_assoc (jwAt q 0 A), ← hs, ← mul_assoc (sh A T),
      ← mul_assoc (sh A T), hTA]
    simp only [mul_assoc]
  have key := Lightlike.TV.closedVal_left_eq_mtr (k := k) q hd hO hp
  rw [left_closure_bandOpen] at key
  rw [key, mtr, rot, bandOpen]
  simp only [mul_assoc]

end Lightlike.TV
