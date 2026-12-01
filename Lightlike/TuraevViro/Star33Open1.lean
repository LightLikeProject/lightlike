import Mathlib
import Lightlike.TuraevViro.Star33CutWords

/-!
# The 15j network opened at the band of `1̂`

The 15j network is the Markov trace of the network opened at the band of `1̂`, `net15jOpen1`, between two projectors
(`closedVal_net15j_eq_mtr_open1`). The band of `1̂` is the rightmost band after its bottom vertex, so no rotation over
infinity enters. The left closure of the opened network (`closedVal_left_eq_mtr'`) straightens:
* the closing cap passes the top of the network and cancels the cup of the bend by a snake identity;
* the cap of the bend and the closing cup cancel by a second snake, once the cup has passed the base of the network,
  which creates its strands at the left end (`isCreation_net15jBot1`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- `closedVal_left_eq_mtr` with the projector absorbed on the right. -/
theorem closedVal_left_eq_mtr' (q : kˣ) {n : ℕ} (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0)
    {O : Module.End k (ModelSpace k)} (hO : O ∈ CSub q (n - 1)) (hp : O * jwAt q 0 n = O) :
    closedVal (nestCap q 0 n * sh n O * nestCup q 0 n) = mtr q n O := by
  obtain ⟨ε, h1, -⟩ := proj_absorb q hd hO
  rw [hp] at h1
  rw [h1, sh_smul, sh_jwAt, zero_add, mul_smul_comm, smul_mul_assoc, closedVal_smul, closedVal_ltr_jwAt q hd,
    mtr_smul, mtr_jwAt q hd]

section open1

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The number of strands below the top of the network at `1̂`. -/
def bot1Width : ℕ := I 0 + I 1 + I 3 + J {0, 1, 4} + J {0, 2, 4}

/-- **The base of the network at `1̂` creates its strands at the left end.** -/
theorem isCreation_net15jBot1 (hT : Net15jAdmissible J I) :
    IsCreation (bot1Width J I) (net15jBot1 a J I : Module.End k (ModelSpace k)) := by
  intro Y
  obtain ⟨-, -, -, -, -, -, -, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms; obtain ⟨_, _, _⟩ := t10.arms
  clear t8 t9 t10
  have pU : ∀ {l i s : ℕ}, l ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCup (a ^ 2) l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup (a ^ 2) l i * Z) :=
    fun h Z => pass_cup _ h Y Z
  have pW : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop (a ^ 2) x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop (a ^ 2) x y f) * Z) :=
    fun hx hy h Z => pass_Wop _ hx hy h Y Z
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [net15jBot1, bot1Width, mul_assoc]
  simp (disch := omega) only [pU, pW]
  simp only [mul_one]
  congr 2
  omega

/-- The projector of the band of `1̂` passes the top of the network into its top vertex of `1̂`. -/
theorem net15jTop1_mul_jwAt (hT : Net15jAdmissible J I) (hd : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    net15jTop1 a J I * jwAt (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (I 1) =
      (net15jTop1 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨-, -, -, -, t5, t6, t7, -, -, -⟩ := hT
  obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  clear t5 t6 t7
  set Y : Module.End k (ModelSpace k) := jwAt (a ^ 2) 0 (I 1) with hY
  have idem := jwAt_idem (k := k) (a ^ 2) (le_refl (I 1)) hd
  have e : (jwAt (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (I 1) : Module.End k (ModelSpace k)) =
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) Y := by rw [hY, sh_jwAt, zero_add]
  have pV : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y - 2 * f) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Vop (a ^ 2) x y f) * (sh s Y * Z) = sh (s + 2 * f) Y * (sh p (Vop (a ^ 2) x y f) * Z) :=
    fun hx hy h Z => pass_Vop _ hx hy h Y Z
  have pA : ∀ {s : ℕ} (Z : Module.End k (ModelSpace k)),
      s = 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} →
      sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
          (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) * (sh s Y * Z) =
        sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
          (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) * Z := by
    intro s Z hs
    subst hs
    have hV : Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) * Y =
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) :
          Module.End k (ModelSpace k)) := by
      rw [Vop, show J {0, 3, 4} + J {0, 2, 3} - 2 * ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) = I 1 by omega, hY,
        mul_assoc, idem]
    rw [← mul_assoc, ← sh_mul, hV]
  rw [e]
  conv_lhs => rw [← mul_one (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) Y)]
  conv_rhs => rw [← mul_one (net15jTop1 a J I)]
  simp only [net15jTop1, mul_assoc]
  simp (disch := omega) only [pV, pA]

/-- **The opening identity of the 15j network at the band of `1̂`**: its closed value is the Markov trace of the
network opened at that band, between two projectors. Hypotheses: the triads and nonvanishing quantum integers below
`I 1`. -/
theorem closedVal_net15j_eq_mtr_open1 (hT : Net15jAdmissible J I)
    (hd : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    closedVal (net15j a J I : Module.End k (ModelSpace k)) =
      mtr (a ^ 2) (I 1) (jwAt (a ^ 2) 0 (I 1) * net15jOpen1 a J I * jwAt (a ^ 2) 0 (I 1)) := by
  have hB := isCreation_net15jBot1 (k := k) a J I hT
  have hO := net15jOpen1_mem (k := k) a J I hT
  have hTp := net15jTop1_mul_jwAt (k := k) a J I hT hd
  have idem := jwAt_idem (k := k) (a ^ 2) (le_refl (I 1)) hd
  set n := I 1 with hn
  set w := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 with hw
  have hwB : bot1Width J I = w + n := by simp only [bot1Width, hw, hn]; ring
  rw [hwB] at hB
  set T := (net15jTop1 a J I : Module.End k (ModelSpace k))
  set B := (net15jBot1 a J I : Module.End k (ModelSpace k))
  set p := (jwAt (a ^ 2) 0 n : Module.End k (ModelSpace k)) with hp
  have hOdef : (net15jOpen1 a J I : Module.End k (ModelSpace k)) =
      sh n T * nestCap (a ^ 2) (n + w) n * sh n B * nestCup (a ^ 2) 0 n := rfl
  -- the projector on the input is absorbed
  have hOp : net15jOpen1 a J I * p = (net15jOpen1 a J I : Module.End k (ModelSpace k)) := by
    have c1 : nestCup (a ^ 2) 0 n * p = jwAt (a ^ 2) (2 * n) n * nestCup (a ^ 2) 0 n := by
      have := nestCup_comm_sh (k := k) (a ^ 2) (le_refl 0) p n
      rwa [sh_zero_left, hp, sh_jwAt, zero_add, zero_add] at this
    have c2 : sh n B * jwAt (a ^ 2) (2 * n) n = jwAt (a ^ 2) (2 * n + (w + n)) n * sh n B := by
      have := congrArg (sh n) (hB (jwAt (a ^ 2) n n))
      rwa [sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_jwAt, show n + n = 2 * n by ring,
        show n + (w + n) + n = 2 * n + (w + n) by ring] at this
    have c3 : nestCap (a ^ 2) (n + w) n * jwAt (a ^ 2) (2 * n + (w + n)) n =
        jwAt (a ^ 2) (w + n) n * nestCap (a ^ 2) (n + w) n := by
      have := nestCap_comm_sh (k := k) (a ^ 2) (s := w + n) (l := n + w) (by omega) p n
      rwa [hp, sh_jwAt, sh_jwAt, zero_add, zero_add, show w + n + 2 * n = 2 * n + (w + n) by ring] at this
    have c4 : sh n T * jwAt (a ^ 2) (w + n) n = sh n T := by
      rw [show (jwAt (a ^ 2) (w + n) n : Module.End k (ModelSpace k)) = sh n (jwAt (a ^ 2) w n) by
        rw [sh_jwAt], ← sh_mul, hTp]
    rw [hOdef]; simp only [mul_assoc]
    rw [c1, ← mul_assoc (sh n B), c2, mul_assoc, ← mul_assoc (nestCap _ _ _), c3, mul_assoc,
      ← mul_assoc (sh n T), c4]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have e0 : p = 1 := by rw [hp, h0]; rfl
    rw [e0, mul_one, one_mul, hOdef, net15j_eq_top1_bot1]
    simp only [mtr, h0, nestCap, nestCup, sh_zero_left, mul_one, one_mul]
    rfl
  rw [mul_assoc, hOp, mtr_mul_comm (a ^ 2) hpos (by simpa [hp] using jwAt_mem (k := k) (a ^ 2) 0 n) hO, hOp,
    ← closedVal_left_eq_mtr' (a ^ 2) hd hO hOp, hOdef]
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, zero_add, mul_assoc]
  have k1 : ∀ Z : Module.End k (ModelSpace k), nestCap (a ^ 2) 0 n * (sh (n + n) T * Z) = T * (nestCap (a ^ 2) 0 n * Z) :=
    fun Z => by
      have := nestCap_comm_sh (k := k) (a ^ 2) (s := 0) (le_refl 0) T n
      rw [sh_zero_left, zero_add] at this
      rw [← two_mul]; exact push_aux this Z
  have k2 : ∀ Z : Module.End k (ModelSpace k), nestCap (a ^ 2) 0 n * (nestCap (a ^ 2) (n + w + n) n * Z) =
      nestCap (a ^ 2) w n * (nestCap (a ^ 2) 0 n * Z) := fun Z => by
    have := nestCap_comm_sh (k := k) (a ^ 2) (s := w) (Nat.zero_le w) (nestCap (a ^ 2) 0 n) n
    rw [sh_nestCap, sh_nestCap, zero_add, zero_add, show w + 2 * n = n + w + n by ring] at this
    exact push_aux this Z
  have k3 : ∀ Z : Module.End k (ModelSpace k), nestCap (a ^ 2) 0 n * (sh (n + n) B * Z) = B * (nestCap (a ^ 2) 0 n * Z) :=
    fun Z => by
      have := nestCap_comm_sh (k := k) (a ^ 2) (s := 0) (le_refl 0) B n
      rw [sh_zero_left, zero_add] at this
      rw [← two_mul]; exact push_aux this Z
  have k5 : B * nestCup (a ^ 2) 0 n = nestCup (a ^ 2) (w + n) n * B := by
    rw [hB, sh_nestCup, zero_add]
  rw [k1, k2, k3, snake_right (a ^ 2) (show n = 0 + n by ring), k5, snake_right (a ^ 2) rfl, net15j_eq_top1_bot1]

end open1

end Lightlike.TV
