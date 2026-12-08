import Lightlike.TuraevViro.CraneYetterLadderRev
import Lightlike.TuraevViro.CraneYetterVertexZero
import Lightlike.TuraevViro.Star33AfterCYVertex

/-!
# The Crane–Yetter vertex is invariant under the reversal of its five local vertices

The closed form `cyVertexLoc` of the vertex of an ordered 4-simplex takes the same value on the reversed colouring
(`revJ`, `revI`: the local vertices `0 ↔ 4`, `1 ↔ 3`), with no complex conjugation: `cyVertexLoc_rev`. The reversal
is an even permutation of the five vertices, so no change of orientation is expected, and none occurs.

The closed form is a prefactor times the ladder sum `cySum`. The ladder sum of the reversed colouring is the rotated
ladder sum `rotSum` of the colouring (`rotSum_rev`, used at the reversed colouring). At each channel, the five
tetrahedral nets of the rotated ladder are the five nets of the ladder with their six edges permuted (two symmetries of
the quantum 6j symbol composed from `tlTet_perm_cedafb` and `tlTet_perm_beadfc`: `tlTet_perm_aebcfd` and
`tlTet_perm_decbfa`), and the theta nets agree up to the order of their first two arguments. The two ladders have
different gates `qAdm (012) (I 1) x` and `qAdm (234) (I 3) x`; where one holds and the other fails, a tetrahedral net
of the other ladder vanishes. The braiding eigenvalues of the two ladders differ by the quotient of the two prefactors
(`cyPrefactor_rev_mul_Rbr`): the exponents of the sign and of the phase are compared as integers, after the parity of
`c (c + 2)`, which is the parity of `c`, is recorded for each colour `c` and the parities of the ten triads are used.

## Main results

* `cyVertexLoc_rev`: `cyVertexLoc r (revJ J) (revI I) = cyVertexLoc r J I`.
* `cyPrefactor_rev_mul_rotSum`: the prefactor of the reversed colouring times the rotated ladder sum is the prefactor
  times the ladder sum, for an admissible colouring.
* `cyPrefactor_rev_mul_Rbr`: the prefactors and the braiding eigenvalues of the two ladders at a channel.
* `tlTet_perm_aebcfd`, `tlTet_perm_decbfa`: two further symmetries of the tetrahedral net.

## Implementation notes

The integer divisions by `2` in the exponents of the prefactors are handled by `omega` on the colours as variables
(`rev_sign_arith`, `rev_exp_arith`), never on the values of the colouring at finsets.
-/

open Finset

namespace Lightlike.TV

/-- **A symmetry of the tetrahedral net**: `Tet[A B E; C D F] = Tet[A E B; C F D]` (the same four triads). -/
theorem tlTet_perm_aebcfd {r : ℕ} (hr : 2 ≤ r) (A B E C D F : ℕ) :
    tlTet r A B E C D F = tlTet r A E B C F D :=
  (tlTet_perm_cedafb hr A B E C D F).trans ((tlTet_perm_cedafb hr C E D A F B).trans
    ((tlTet_perm_beadfc hr A D F C B E).trans ((tlTet_perm_cedafb hr D F A B E C).trans
      (tlTet_perm_beadfc hr B A E D C F))))

/-- **A symmetry of the tetrahedral net**: `Tet[A B E; C D F] = Tet[D E C; B F A]` (the same four triads). -/
theorem tlTet_perm_decbfa {r : ℕ} (hr : 2 ≤ r) (A B E C D F : ℕ) :
    tlTet r A B E C D F = tlTet r D E C B F A :=
  (tlTet_perm_cedafb hr A B E C D F).trans ((tlTet_perm_cedafb hr C E D A F B).trans
    ((tlTet_perm_beadfc hr A D F C B E).trans ((tlTet_perm_cedafb hr D F A B E C).trans
      (tlTet_perm_cedafb hr B A E D C F))))

/-- The tetrahedral net vanishes unless its triad `(B, C, E)` is admissible within the level. -/
lemma tlTet_eq_zero_of_BCE {r A B E C D F : ℕ} (h : ¬ qAdm r B C E) : tlTet r A B E C D F = 0 := by
  unfold tlTet; exact ite_eq_right_iff.mpr fun h' => absurd h'.2.1 h

/-- Reversing twice is the identity on the colours of the triangles. -/
lemma revJ_revJ (J : Finset (Fin 5) → ℕ) : revJ (revJ J) = J := by
  funext F
  unfold revJ
  congr 1
  ext i
  simp

/-- Reversing twice is the identity on the colours of the tetrahedra. -/
lemma revI_revI (I : Fin 5 → ℕ) : revI (revI I) = I := by
  funext k
  simp [revI]

/-- **The sign exponent of the prefactor of the reversed colouring**, in the colours of the colouring. -/
lemma cyPrefactorSign_rev (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    cyPrefactorSign (revJ J) (revI I) =
      (((J {1, 2, 3} : ℕ) + J {0, 1, 3} - I 4 : ℤ) + ((J {0, 1, 4} : ℕ) + J {1, 2, 4} - I 3 : ℤ) +
        ((J {0, 1, 2} : ℕ) + J {0, 2, 4} - I 3 : ℤ) + ((J {1, 3, 4} : ℕ) + J {0, 1, 4} - I 2 : ℤ) +
        ((J {0, 2, 4} : ℕ) + J {2, 3, 4} - I 1 : ℤ) + ((J {2, 3, 4} : ℕ) + J {1, 2, 4} - I 0 : ℤ)) / 2 := by
  simp only [cyPrefactorSign, revJ_012, revJ_013, revJ_023, revJ_024, revJ_034, revJ_123, revJ_134, revJ_234,
    revI_0, revI_1, revI_2, revI_3, revI_4]

/-- **The `A`-exponent of the prefactor of the reversed colouring**, in the colours of the colouring. -/
lemma cyPrefactorExp_rev (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    cyPrefactorExp (revJ J) (revI I) =
      (-((I 0 * (I 0 + 2) : ℕ) : ℤ) + ((I 1 * (I 1 + 2) : ℕ) : ℤ) - ((I 2 * (I 2 + 2) : ℕ) : ℤ) -
        ((I 4 * (I 4 + 2) : ℕ) : ℤ) + ((J {1, 3, 4} * (J {1, 3, 4} + 2) : ℕ) : ℤ) +
        ((J {1, 2, 3} * (J {1, 2, 3} + 2) : ℕ) : ℤ) + ((J {0, 1, 3} * (J {0, 1, 3} + 2) : ℕ) : ℤ) +
        ((J {0, 1, 2} * (J {0, 1, 2} + 2) : ℕ) : ℤ)) / 2 := by
  simp only [cyPrefactorExp, revJ_013, revJ_123, revJ_134, revJ_234, revI_0, revI_2, revI_3, revI_4]

/-- `c (c + 2)` and `c` have the same parity. -/
lemma mul_add_two_mod_two (c : ℕ) : (((c * (c + 2) : ℕ) : ℤ)) % 2 = (c : ℤ) % 2 := by
  have h : (c * (c + 2)) % 2 = c % 2 := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [Nat.mul_mod, h]
  omega

/-- **The signs of the two prefactors agree** modulo `2`, after the signs of the braiding eigenvalues. -/
lemma rev_sign_arith (j012 j013 j014 j023 j024 j034 j123 j124 j134 j234 i0 i1 i2 i3 i4 x : ℕ)
    (t1 : (j124 + j014 + i3) % 2 = 0) (t2 : (j124 + j234 + i0) % 2 = 0) (t3 : (j234 + j024 + i1) % 2 = 0)
    (t4 : (j024 + j012 + i3) % 2 = 0) (t5 : (j123 + j134 + i0) % 2 = 0) (t6 : (j034 + j023 + i1) % 2 = 0)
    (t7 : (j014 + j134 + i2) % 2 = 0) (t8 : (j013 + j034 + i2) % 2 = 0) (t9 : (j013 + j123 + i4) % 2 = 0)
    (t10 : (j012 + j023 + i4) % 2 = 0) (h1 : (j012 + i1 + x) % 2 = 0) (h0 : (j234 + i3 + x) % 2 = 0)
    (l1 : x ≤ j012 + i1) (l0 : x ≤ j234 + i3) :
    ((((j123 + j013 - i4 : ℤ) + (j014 + j124 - i3 : ℤ) + (j012 + j024 - i3 : ℤ) + (j134 + j014 - i2 : ℤ) +
        (j024 + j234 - i1 : ℤ) + (j234 + j124 - i0 : ℤ)) / 2 + (((j012 + i1 - x) / 2 : ℕ) : ℤ)) -
      (((j123 + j134 - i0 : ℤ) + (j034 + j023 - i1 : ℤ) + (j234 + j024 - i1 : ℤ) + (j013 + j034 - i2 : ℤ) +
        (j024 + j012 - i3 : ℤ) + (j012 + j023 - i4 : ℤ)) / 2 + (((j234 + i3 - x) / 2 : ℕ) : ℤ))) % 2 = 0 := by
  omega

/-- **The phases of the two prefactors agree**, after the phases of the braiding eigenvalues, for any function `p`
with the parity of `c (c + 2)` (which is the parity of `c`). -/
lemma rev_exp_arith (p : ℕ → ℤ) (hp : ∀ c, p c % 2 = (c : ℤ) % 2)
    (j012 j013 j123 j134 j234 i0 i1 i2 i3 i4 j014 j023 j024 j034 j124 : ℕ)
    (t1 : (j124 + j014 + i3) % 2 = 0) (t2 : (j124 + j234 + i0) % 2 = 0) (t3 : (j234 + j024 + i1) % 2 = 0)
    (t4 : (j024 + j012 + i3) % 2 = 0) (t5 : (j123 + j134 + i0) % 2 = 0) (t6 : (j034 + j023 + i1) % 2 = 0)
    (t7 : (j014 + j134 + i2) % 2 = 0) (t8 : (j013 + j034 + i2) % 2 = 0) (t9 : (j013 + j123 + i4) % 2 = 0)
    (t10 : (j012 + j023 + i4) % 2 = 0) :
    2 * ((-p i0 + p i1 - p i2 - p i4 + p j134 + p j123 + p j013 + p j012) / 2) - p j012 - p i1 =
      2 * ((-p i4 + p i3 - p i2 - p i0 + p j013 + p j123 + p j134 + p j234) / 2) - p j234 - p i3 := by
  have := hp i0; have := hp i1; have := hp i2; have := hp i3; have := hp i4
  have := hp j012; have := hp j013; have := hp j123; have := hp j134; have := hp j234
  omega

/-- A product of signs `(-1)^S' (-1)^m = (-1)^S (-1)^n` when `S' + m` and `S + n` have the same parity. -/
lemma neg_one_zpow_mul_pow_eq (S S' : ℤ) (m n : ℕ) (h : (S' + m - (S + n)) % 2 = 0) :
    (-1 : ℂ) ^ S' * (-1 : ℂ) ^ m = (-1 : ℂ) ^ S * (-1 : ℂ) ^ n := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, S' + m = S + n + 2 * k := ⟨(S' + m - (S + n)) / 2, by omega⟩
  have e : ∀ (T : ℤ) (q : ℕ), (-1 : ℂ) ^ T * (-1 : ℂ) ^ q = (-1 : ℂ) ^ (T + q) := by
    intro T q
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  rw [e, e, hk, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

/-- **The prefactors and the braiding eigenvalues of the two ladders**: at a channel `x` of both pairs
`(012, I 1)` and `(234, I 3)`, the prefactor of the reversed colouring times the braiding eigenvalue of the first pair
is the prefactor of the colouring times the braiding eigenvalue of the second. -/
theorem cyPrefactor_rev_mul_Rbr {r : ℕ} {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (hq : Net15jQAdm r J I) {x : ℕ}
    (h1 : qAdm r (J {0, 1, 2}) (I 1) x) (h0 : qAdm r (J {2, 3, 4}) (I 3) x) :
    cyPrefactor r (revJ J) (revI I) * Rbr r (J {0, 1, 2}) (I 1) x =
      cyPrefactor r J I * Rbr r (J {2, 3, 4}) (I 3) x := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := hq
  unfold qAdm Lightlike.Pentagon.Tri at q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t h1 h0
  have hsign := neg_one_zpow_mul_pow_eq (cyPrefactorSign J I) (cyPrefactorSign (revJ J) (revI I))
    ((J {0, 1, 2} + I 1 - x) / 2) ((J {2, 3, 4} + I 3 - x) / 2) (by
      rw [cyPrefactorSign_rev]
      simp only [cyPrefactorSign]
      exact rev_sign_arith (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 2, 3}) (J {0, 2, 4}) (J {0, 3, 4})
        (J {1, 2, 3}) (J {1, 2, 4}) (J {1, 3, 4}) (J {2, 3, 4}) (I 0) (I 1) (I 2) (I 3) (I 4) x
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  have hc : 2 * cyPrefactorExp (revJ J) (revI I) - ((J {0, 1, 2} * (J {0, 1, 2} + 2) : ℕ) : ℤ) -
        ((I 1 * (I 1 + 2) : ℕ) : ℤ) =
      2 * cyPrefactorExp J I - ((J {2, 3, 4} * (J {2, 3, 4} + 2) : ℕ) : ℤ) - ((I 3 * (I 3 + 2) : ℕ) : ℤ) := by
    rw [cyPrefactorExp_rev]
    simp only [cyPrefactorExp]
    exact rev_exp_arith (fun c => ((c * (c + 2) : ℕ) : ℤ)) mul_add_two_mod_two (J {0, 1, 2}) (J {0, 1, 3})
      (J {1, 2, 3}) (J {1, 3, 4}) (J {2, 3, 4}) (I 0) (I 1) (I 2) (I 3) (I 4) (J {0, 1, 4}) (J {0, 2, 3})
      (J {0, 2, 4}) (J {0, 3, 4}) (J {1, 2, 4}) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcC := congrArg (fun z : ℤ => (z : ℂ)) hc
  push_cast at hcC
  have key : ∀ (a a2 b b2 Q Q2 X X2 : ℂ), a * b = a2 * b2 → Q * X = Q2 * X2 →
      a * Q * (b * X) = a2 * Q2 * (b2 * X2) := by
    intro a a2 b b2 Q Q2 X X2 e1 e2
    calc a * Q * (b * X) = (a * b) * (Q * X) := by ring
      _ = (a2 * b2) * (Q2 * X2) := by rw [e1, e2]
      _ = a2 * Q2 * (b2 * X2) := by ring
  unfold cyPrefactor Rbr
  refine key _ _ _ _ _ _ _ _ hsign ?_
  unfold qHalf
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (Complex.I * ↑Real.pi / (4 * ↑r)) * hcC

/-- **The prefactor of the reversed colouring times the rotated ladder sum is the closed form of the colouring**, for
an admissible colouring: the rotated ladder sum and the ladder sum have the same channels, and at each channel the five
tetrahedral nets and the five theta nets of one are those of the other with their edges permuted. -/
theorem cyPrefactor_rev_mul_rotSum {r : ℕ} (hr : 2 ≤ r) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (hq : Net15jQAdm r J I) :
    cyPrefactor r (revJ J) (revI I) * rotSum r J I = cyPrefactor r J I * cySum r J I := by
  unfold rotSum cySum
  simp only [Fin.prod_univ_five, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceCastSucc,
    Matrix.cons_val]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ (P' P R1 R2 D F F' : ℂ), P' * R1 = P * R2 → F = F' →
      P' * (D * R1 * F) = P * (D * R2 * F') := by
    intro P' P R1 R2 D F F' h hF
    rw [← hF]
    linear_combination (D * F) * h
  by_cases h1 : qAdm r (J {0, 1, 2}) (I 1) x <;> by_cases h0 : qAdm r (J {2, 3, 4}) (I 3) x
  · simp only [h1, h0, ↓reduceIte]
    refine e _ _ _ _ _ _ _ (cyPrefactor_rev_mul_Rbr hq h1 h0) ?_
    rw [tlTet_perm_aebcfd hr (J {2, 3, 4}) (I 0) x (J {0, 1, 4}) (I 3) (J {1, 2, 4}),
      tlTet_perm_decbfa hr (I 0) (J {1, 2, 3}) x (I 2) (J {0, 1, 4}) (J {1, 3, 4}),
      tlTet_perm_aebcfd hr (J {1, 2, 3}) (I 4) x (J {0, 3, 4}) (I 2) (J {0, 1, 3}),
      tlTet_perm_decbfa hr (I 4) (J {0, 1, 2}) x (I 1) (J {0, 3, 4}) (J {0, 2, 3}),
      tlTet_perm_decbfa hr (J {0, 1, 2}) (I 3) x (J {2, 3, 4}) (I 1) (J {0, 2, 4}),
      tlTheta_swap12 r (J {1, 2, 3}) (I 2) x, tlTheta_swap12 r (J {0, 1, 2}) (I 1) x,
      tlTheta_swap12 r (I 3) (J {2, 3, 4}) x]
    ring
  · have hz : tlTet r (I 1) x (J {2, 3, 4}) (I 3) (J {0, 2, 4}) (J {0, 1, 2}) = 0 :=
      tlTet_eq_zero_of_BCE fun h => h0 (by unfold qAdm Lightlike.Pentagon.Tri at h ⊢; omega)
    simp [h1, h0, hz]
  · have hz : tlTet r (I 4) (J {0, 1, 2}) x (I 1) (J {0, 3, 4}) (J {0, 2, 3}) = 0 :=
      tlTet_eq_zero_of_BCE h1
    simp [h1, h0, hz]
  · simp [h1, h0]

/-- **The Crane–Yetter vertex is invariant under the reversal of the five local vertices**: for every colouring,
`cyVertexLoc r (revJ J) (revI I) = cyVertexLoc r J I`, with no complex conjugation. -/
theorem cyVertexLoc_rev {r : ℕ} (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    cyVertexLoc r (revJ J) (revI I) = cyVertexLoc r J I := by
  by_cases hq : Net15jQAdm r J I
  · rw [cyVertexLoc_eq_cyPrefactor_mul_cySum, cyVertexLoc_eq_cyPrefactor_mul_cySum]
    have h := rotSum_rev hr (revJ J) (revI I)
    rw [revJ_revJ, revI_revI] at h
    rw [← h]
    exact cyPrefactor_rev_mul_rotSum hr hq
  · rw [cyVertexLoc_eq_zero_of_not_qAdm hq, cyVertexLoc_eq_zero_of_not_qAdm]
    intro h
    apply hq
    have := net15jQAdm_rev h
    rwa [revJ_revJ, revI_revI] at this

end Lightlike.TV
