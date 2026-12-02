import Mathlib
import Lightlike.TuraevViro.LadderCoefTL
import Lightlike.TuraevViro.CraneYetterNet15jOutOfLevel

/-!
# The 15j network at the root of unity is the Crane–Yetter closed form

The channels of `net15j₅` fused at the level pair `(012, I 1)` (`closedVal_net15j₅_root`) are indexed by `i`, the
summands of the rotated ladder sum `rotSum` by the channel colour `x = 012 + I1 - 2i` (`sum_channels_eq_sum_colours`).
A channel whose ladder triads are within the level is the bubble coefficient times the summand (`net15j₅Channel_root_tl`);
a summand vanishes when a ladder triad is not admissible within the level (`rotTerm_eq_zero_of_not`).
-/

open Complex Finset Filter Topology Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {r : ℕ}

/-- The summand of the rotated ladder sum at the channel colour `x`. -/
noncomputable def rotTerm (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) : ℂ :=
  (tlDelta r x : ℂ) * Rbr r (J {0, 1, 2}) (I 1) x *
    ((tlTet r (I 1) x (J {2, 3, 4}) (I 3) (J {0, 2, 4}) (J {0, 1, 2}) : ℂ) / (tlTheta r (J {2, 3, 4}) (I 3) x : ℂ) *
      ((tlTet r (J {2, 3, 4}) x (I 0) (J {0, 1, 4}) (J {1, 2, 4}) (I 3) : ℂ) /
        (tlTheta r (I 0) (J {0, 1, 4}) x : ℂ)) *
      ((tlTet r (J {0, 1, 4}) x (I 2) (J {1, 2, 3}) (J {1, 3, 4}) (I 0) : ℂ) /
        (tlTheta r (I 2) (J {1, 2, 3}) x : ℂ)) *
      ((tlTet r (J {1, 2, 3}) x (I 4) (J {0, 3, 4}) (J {0, 1, 3}) (I 2) : ℂ) /
        (tlTheta r (I 4) (J {0, 3, 4}) x : ℂ)) *
      ((tlTet r (J {0, 3, 4}) x (I 1) (J {0, 1, 2}) (J {0, 2, 3}) (I 4) : ℂ) /
        (tlTheta r (I 1) (J {0, 1, 2}) x : ℂ)))

theorem rotSum_eq (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    rotSum r J I = ∑ x ∈ range (2 * (r - 2) + 1), if qAdm r (J {0, 1, 2}) (I 1) x then rotTerm r J I x else 0 :=
  rfl

/-- **The channels of a pair are its admissible colours within the level.** -/
theorem sum_channels_eq_sum_colours (a b : ℕ) (F : ℕ → ℂ) :
    ∑ i ∈ (range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2), F (a + b - 2 * i) =
      ∑ x ∈ range (2 * (r - 2) + 1), if qAdm r a b x then F x else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun i => a + b - 2 * i) (fun x => (a + b - x) / 2) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    have := min_le_left a b; have := min_le_right a b
    refine ⟨by omega, ?_⟩
    unfold qAdm Tri
    refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    obtain ⟨-, h⟩ := hx
    unfold qAdm Tri at h
    refine ⟨by rw [Nat.lt_succ_iff, le_min_iff]; omega, by omega⟩
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    have := min_le_left a b; have := min_le_right a b
    omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    obtain ⟨-, h⟩ := hx
    unfold qAdm Tri at h
    omega

/-- **A summand vanishes when a triad of a rail pair with the channel is not admissible within the level.** -/
theorem rotTerm_eq_zero_of_not (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {x : ℕ}
    (h : ¬ qAdm r (J {2, 3, 4}) (I 3) x ∨ ¬ qAdm r (I 0) (J {0, 1, 4}) x ∨ ¬ qAdm r (I 2) (J {1, 2, 3}) x ∨
      ¬ qAdm r (I 4) (J {0, 3, 4}) x) : rotTerm r J I x = 0 := by
  unfold rotTerm
  rcases h with h | h | h | h <;> simp [tlTheta_eq_zero_of_not h]

/-- **A channel within the level of every ladder triad at `q = e^{-iπ/r}`**: divided by its bubble coefficient it is the
summand of the rotated ladder sum. -/
theorem net15j₅Channel_div_kapRec (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2)
    (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (p0 : 1 ≤ I 1) (p1 : 1 ≤ J {0, 2, 4}) (p2 : 1 ≤ J {2, 3, 4}) (p3 : 1 ≤ J {1, 2, 4}) (p4 : 1 ≤ J {0, 1, 4})
    (p5 : 1 ≤ J {1, 3, 4}) (p6 : 1 ≤ J {1, 2, 3}) (p7 : 1 ≤ J {0, 1, 3}) (p8 : 1 ≤ J {0, 3, 4})
    (p9 : 1 ≤ J {0, 2, 3})
    {i : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i))
    (l2 : qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i))
    (l4 : qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)) :
    (kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i)⁻¹ * net15j₅Channel J I i (-(Real.pi / r)) =
      rotTerm r J I (J {0, 1, 2} + I 1 - 2 * i) := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have u0 := l0; have u1 := l1; have u2 := l2; have u3 := l3; have u4 := l4
  unfold qAdm Tri at u0 u1 u2 u3 u4
  have hκ : kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i ≠ 0 := by
    rw [kapRec_root hθ₀ hr hiA hi1 l0]
    exact div_ne_zero (thetaKL_root_ne' hθ₀ hr l0) (deltaKL_root_ne hθ₀ hr (by omega))
  rw [net15j₅Channel_root_tl hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
    (d₀ := (J {2, 3, 4} + I 3 - (J {0, 1, 2} + I 1 - 2 * i)) / 2) (d₁ := (I 0 + J {0, 1, 4} - (J {0, 1, 2} + I 1 - 2 * i)) / 2)
    (d₂ := (I 2 + J {1, 2, 3} - (J {0, 1, 2} + I 1 - 2 * i)) / 2) (d₃ := (I 4 + J {0, 3, 4} - (J {0, 1, 2} + I 1 - 2 * i)) / 2) hi1 hiA
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    l0 (qAdm_swap12 l1) (qAdm_swap12 l2) l3 (qAdm_swap12 l4), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rfl

/-- **The 15j network fused at `(012, I 1)` at `q = e^{-iπ/r}` is the rotated ladder sum**, given that the channels
with a ladder triad not admissible within the level vanish (`hzero`). -/
theorem closedVal_net15j₅_eq_rotSum_of (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (pA : 1 ≤ J {0, 1, 2}) (p0 : 1 ≤ I 1) (p1 : 1 ≤ J {0, 2, 4}) (p2 : 1 ≤ J {2, 3, 4}) (p3 : 1 ≤ J {1, 2, 4})
    (p4 : 1 ≤ J {0, 1, 4}) (p5 : 1 ≤ J {1, 3, 4}) (p6 : 1 ≤ J {1, 2, 3}) (p7 : 1 ≤ J {0, 1, 3})
    (p8 : 1 ≤ J {0, 3, 4}) (p9 : 1 ≤ J {0, 2, 3})
    (hzero : ∀ i, i ≤ J {0, 1, 2} → i ≤ I 1 → qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) →
      (¬ qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) ∨
        ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)) →
      net15j₅Channel J I i (-(Real.pi / r)) = 0) :
    closedVal (net15j₅ (aHalf (-(Real.pi / r))) J I : Module.End ℂ (ModelSpace ℂ)) = rotSum r J I := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  rw [closedVal_net15j₅_root hθ₀ hr J I hJ hI pA p0 (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t) (tr q2b)
    (tr q2t) (tr q4b) (tr q4t), rotSum_eq, ← sum_channels_eq_sum_colours]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_filter, mem_range] at hi
  have hiA : i ≤ J {0, 1, 2} := by have := min_le_left (J {0, 1, 2}) (I 1); omega
  have hi1 : i ≤ I 1 := by have := min_le_right (J {0, 1, 2}) (I 1); omega
  have l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) := by
    have := hJ {0, 1, 2}; have := hI 1
    unfold qAdm Tri; refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  change (kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i)⁻¹ * net15j₅Channel J I i (-(Real.pi / r)) = _
  by_cases hin : qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∧ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) ∧
      qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∧ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)
  · obtain ⟨l1, l2, l3, l4⟩ := hin
    exact net15j₅Channel_div_kapRec hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t p0 p1 p2 p3 p4 p5 p6
      p7 p8 p9 hi1 hiA l0 l1 l2 l3 l4
  · have hout : ¬ qAdm r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) ∨
        ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨ ¬ qAdm r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) := by tauto
    rw [hzero i hiA hi1 l0 hout, mul_zero, rotTerm_eq_zero_of_not J I hout]

/-- **The 15j network of the reversed colouring at `q = e^{-iπ/r}` is the Crane–Yetter vertex**:
`closedVal (net15j (qHalf r)⁻¹ (rev J) (rev I)) = cyVertexLoc r J I`, given the vanishing of the out-of-level
channels of the reversed colouring (`hzero`). -/
theorem closedVal_net15j_rev_root_of (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I)
    (hJ : ∀ s, revJ J s ≤ r - 2) (hI : ∀ m, revI I m ≤ r - 2)
    (q3b : qAdm r (revJ J {1, 2, 4}) (revJ J {0, 1, 4}) (revI I 3)) (q0b : qAdm r (revJ J {1, 2, 4}) (revJ J {2, 3, 4}) (revI I 0))
    (q1b : qAdm r (revJ J {2, 3, 4}) (revJ J {0, 2, 4}) (revI I 1)) (q3t : qAdm r (revJ J {0, 2, 4}) (revJ J {0, 1, 2}) (revI I 3))
    (q0t : qAdm r (revJ J {1, 2, 3}) (revJ J {1, 3, 4}) (revI I 0)) (q1t : qAdm r (revJ J {0, 3, 4}) (revJ J {0, 2, 3}) (revI I 1))
    (q2b : qAdm r (revJ J {0, 1, 4}) (revJ J {1, 3, 4}) (revI I 2)) (q2t : qAdm r (revJ J {0, 1, 3}) (revJ J {0, 3, 4}) (revI I 2))
    (q4b : qAdm r (revJ J {0, 1, 3}) (revJ J {1, 2, 3}) (revI I 4)) (q4t : qAdm r (revJ J {0, 1, 2}) (revJ J {0, 2, 3}) (revI I 4))
    (pA : 1 ≤ revJ J {0, 1, 2}) (p0 : 1 ≤ revI I 1) (p1 : 1 ≤ revJ J {0, 2, 4}) (p2 : 1 ≤ revJ J {2, 3, 4}) (p3 : 1 ≤ revJ J {1, 2, 4})
    (p4 : 1 ≤ revJ J {0, 1, 4}) (p5 : 1 ≤ revJ J {1, 3, 4}) (p6 : 1 ≤ revJ J {1, 2, 3}) (p7 : 1 ≤ revJ J {0, 1, 3})
    (p8 : 1 ≤ revJ J {0, 3, 4}) (p9 : 1 ≤ revJ J {0, 2, 3})
    (hzero : ∀ i, i ≤ revJ J {0, 1, 2} → i ≤ revI I 1 → qAdm r (revJ J {0, 1, 2}) (revI I 1) (revJ J {0, 1, 2} + revI I 1 - 2 * i) →
      (¬ qAdm r (revJ J {2, 3, 4}) (revI I 3) (revJ J {0, 1, 2} + revI I 1 - 2 * i) ∨ ¬ qAdm r (revI I 0) (revJ J {0, 1, 4}) (revJ J {0, 1, 2} + revI I 1 - 2 * i) ∨
        ¬ qAdm r (revI I 2) (revJ J {1, 2, 3}) (revJ J {0, 1, 2} + revI I 1 - 2 * i) ∨ ¬ qAdm r (revI I 4) (revJ J {0, 3, 4}) (revJ J {0, 1, 2} + revI I 1 - 2 * i)) →
      net15j₅Channel (revJ J) (revI I) i (-(Real.pi / r)) = 0) :
    closedVal (net15j (aHalf (-(Real.pi / r))) (revJ J) (revI I) : Module.End ℂ (ModelSpace ℂ)) = cyVertexLoc r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  rw [closedVal_net15j_root_twist (revJ J) (revI I) (Or.inr rfl) hr hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
    (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t),
    closedVal_net15j₅_eq_rotSum_of hr (revJ J) (revI I) hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t pA p0 p1 p2 p3
      p4 p5 p6 p7 p8 p9 hzero,
    rotSum_rev hr, ← cyPrefactor_eq_net15jTwist_rev r J I hT, cyVertexLoc_eq_cyPrefactor_mul_cySum]

/-- **The 15j network fused at `(012, I 1)` at `q = e^{-iπ/r}` is the rotated ladder sum.** -/
theorem closedVal_net15j₅_eq_rotSum (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (pA : 1 ≤ J {0, 1, 2}) (p0 : 1 ≤ I 1) (p1 : 1 ≤ J {0, 2, 4}) (p2 : 1 ≤ J {2, 3, 4}) (p3 : 1 ≤ J {1, 2, 4})
    (p4 : 1 ≤ J {0, 1, 4}) (p5 : 1 ≤ J {1, 3, 4}) (p6 : 1 ≤ J {1, 2, 3}) (p7 : 1 ≤ J {0, 1, 3})
    (p8 : 1 ≤ J {0, 3, 4}) (p9 : 1 ≤ J {0, 2, 3}) :
    closedVal (net15j₅ (aHalf (-(Real.pi / r))) J I : Module.End ℂ (ModelSpace ℂ)) = rotSum r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  refine closedVal_net15j₅_eq_rotSum_of hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t pA p0 p1 p2 p3 p4 p5
    p6 p7 p8 p9 fun i hiA hi1 l0 hout => ?_
  have hx : J {0, 1, 2} + I 1 - i ≤ r - 2 := by unfold qAdm Tri at l0; omega
  have hout' : ¬ qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) ∨
      ¬ qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i) := by
    simpa only [qAdm_comm12 r (I 3), qAdm_comm12 r (J {0, 1, 4}), qAdm_comm12 r (J {0, 3, 4})] using hout
  exact closedVal_net15j₅_root_term_eq_zero (Or.inr rfl) hr J I hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
    (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t) hiA hi1 hx hout'

/-- **The 15j network of the reversed colouring at `q = e^{-iπ/r}` is the Crane–Yetter vertex**:
`closedVal (net15j (qHalf r)⁻¹ (rev J) (rev I)) = cyVertexLoc r J I`, for a colouring within the level whose reversed
colouring has the colours of the rungs and rails at least `1`. -/
theorem closedVal_net15j_rev_root (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I)
    (hJ : ∀ s, revJ J s ≤ r - 2) (hI : ∀ m, revI I m ≤ r - 2)
    (q3b : qAdm r (revJ J {1, 2, 4}) (revJ J {0, 1, 4}) (revI I 3)) (q0b : qAdm r (revJ J {1, 2, 4}) (revJ J {2, 3, 4}) (revI I 0))
    (q1b : qAdm r (revJ J {2, 3, 4}) (revJ J {0, 2, 4}) (revI I 1)) (q3t : qAdm r (revJ J {0, 2, 4}) (revJ J {0, 1, 2}) (revI I 3))
    (q0t : qAdm r (revJ J {1, 2, 3}) (revJ J {1, 3, 4}) (revI I 0)) (q1t : qAdm r (revJ J {0, 3, 4}) (revJ J {0, 2, 3}) (revI I 1))
    (q2b : qAdm r (revJ J {0, 1, 4}) (revJ J {1, 3, 4}) (revI I 2)) (q2t : qAdm r (revJ J {0, 1, 3}) (revJ J {0, 3, 4}) (revI I 2))
    (q4b : qAdm r (revJ J {0, 1, 3}) (revJ J {1, 2, 3}) (revI I 4)) (q4t : qAdm r (revJ J {0, 1, 2}) (revJ J {0, 2, 3}) (revI I 4))
    (pA : 1 ≤ revJ J {0, 1, 2}) (p0 : 1 ≤ revI I 1) (p1 : 1 ≤ revJ J {0, 2, 4}) (p2 : 1 ≤ revJ J {2, 3, 4}) (p3 : 1 ≤ revJ J {1, 2, 4})
    (p4 : 1 ≤ revJ J {0, 1, 4}) (p5 : 1 ≤ revJ J {1, 3, 4}) (p6 : 1 ≤ revJ J {1, 2, 3}) (p7 : 1 ≤ revJ J {0, 1, 3})
    (p8 : 1 ≤ revJ J {0, 3, 4}) (p9 : 1 ≤ revJ J {0, 2, 3}) :
    closedVal (net15j (aHalf (-(Real.pi / r))) (revJ J) (revI I) : Module.End ℂ (ModelSpace ℂ)) = cyVertexLoc r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  rw [closedVal_net15j_root_twist (revJ J) (revI I) (Or.inr rfl) hr hJ hI (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
    (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t),
    closedVal_net15j₅_eq_rotSum hr (revJ J) (revI I) hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t pA p0 p1 p2 p3
      p4 p5 p6 p7 p8 p9,
    rotSum_rev hr, ← cyPrefactor_eq_net15jTwist_rev r J I hT, cyVertexLoc_eq_cyPrefactor_mul_cySum]

end Lightlike.TV
