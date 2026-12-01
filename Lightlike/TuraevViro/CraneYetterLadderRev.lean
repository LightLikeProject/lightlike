import Lightlike.TuraevViro.CraneYetterVertex
import Lightlike.TuraevViro.CraneYetterPrefactorTwist

/-!
# The two ladder sums of the Crane–Yetter vertex under the reversal

The closed form `cyVertexLoc` is its prefactor times the ladder sum `cySum` over the channels of the pair `(234, I 3)`
(`cyVertexLoc_eq_cyPrefactor_mul_cySum`). The ladder of the rotated network, fused at the pair `(012, I 1)`, gives the
sum `rotSum`, with the five rungs in the order of the rotated ladder. On the reversed colouring (`revJ`, `revI`) the
rotated sum is the sum of the closed form, channel by channel (`rotSum_rev`): the reversed rotated ladder is the ladder
of the closed form read backwards, with the two rails exchanged. Each tetrahedral net is the same tetrahedron with its
six edges permuted (`tlTet_perm_cedafb`, `tlTet_perm_beadfc`, from the symmetries of the quantum 6j symbol), and the
theta nets are the same five rail pairs with the channel.
-/

open Finset

namespace Lightlike.TV

/-- **A symmetry of the tetrahedral net**: `Tet[A B E; C D F] = Tet[C E D; A F B]` (the same four triads). -/
theorem tlTet_perm_cedafb {r : ℕ} (hr : 2 ≤ r) (A B E C D F : ℕ) :
    tlTet r A B E C D F = tlTet r C E D A F B := by
  rw [tlTet_eq_qSixJ_mul hr, tlTet_eq_qSixJ_mul hr, qSixJ_flip12 r A E D C F B, qSixJ_swap23 r A D E C B F,
    tlTheta_swap23 r C D F, tlTheta_swap12 r A E D, tlTheta_swap23 r A D E, tlTheta_swap23 r C B E,
    tlTheta_swap12 r B C E, tlTheta_swap23 r A B F]
  ring

/-- **A symmetry of the tetrahedral net**: `Tet[A B E; C D F] = Tet[B E A; D F C]` (the same four triads). -/
theorem tlTet_perm_beadfc {r : ℕ} (hr : 2 ≤ r) (A B E C D F : ℕ) :
    tlTet r A B E C D F = tlTet r B E A D F C := by
  rw [tlTet_eq_qSixJ_mul hr, tlTet_eq_qSixJ_mul hr, qSixJ_flip12 r D E A B F C, qSixJ_swap23 r D A E B C F,
    qSixJ_swap12 r A D E C B F, tlTheta_swap23 r B A F, tlTheta_swap12 r A B F, tlTheta_swap12 r D E A,
    tlTheta_swap23 r D A E, tlTheta_swap12 r A D E, tlTheta_swap23 r B C E, tlTheta_swap23 r D C F,
    tlTheta_swap12 r C D F]
  ring

/-- **The ladder sum of the closed form**: the sum over the channels `x` of the pair `(234, I 3)` in `cyVertexLoc`. -/
noncomputable def cySum (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℂ :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let a : Fin 6 → ℕ := ![j 2 3 4, I 0, j 1 2 3, I 4, j 0 1 2, I 3]
  let b : Fin 6 → ℕ := ![I 3, j 0 1 4, I 2, j 0 3 4, I 1, j 2 3 4]
  let c : Fin 5 → ℕ := ![j 1 2 4, j 1 3 4, j 0 1 3, j 0 2 3, j 0 2 4]
  ∑ x ∈ range (2 * (r - 2) + 1),
    if qAdm r (a 0) (b 0) x then
      (tlDelta r x : ℂ) * Rbr r (a 0) (b 0) x *
        ∏ t : Fin 5, ((tlTet r (a t.castSucc) (a t.succ) x (b t.succ) (b t.castSucc) (c t) : ℝ) : ℂ) /
          (tlTheta r (a t.succ) (b t.succ) x : ℂ)
    else 0

/-- The closed form of the vertex is its prefactor times its ladder sum. -/
theorem cyVertexLoc_eq_cyPrefactor_mul_cySum (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    cyVertexLoc r J I = cyPrefactor r J I * cySum r J I := rfl

/-- **The ladder sum of the rotated network**, fused at the pair `(012, I 1)`: the five rungs in the order of the
rotated ladder, each a tetrahedral net over the theta net of the next rail pair with the channel `x`. -/
noncomputable def rotSum (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℂ :=
  ∑ x ∈ range (2 * (r - 2) + 1),
    if qAdm r (J {0, 1, 2}) (I 1) x then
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
    else 0

/-- **The rotated ladder sum of the reversed colouring is the ladder sum of the closed form**, channel by channel. -/
theorem rotSum_rev {r : ℕ} (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    rotSum r (revJ J) (revI I) = cySum r J I := by
  unfold rotSum cySum
  simp only [revJ_012, revJ_013, revJ_014, revJ_023, revJ_024, revJ_034, revJ_123, revJ_124, revJ_134, revJ_234,
    revI_0, revI_1, revI_2, revI_3, revI_4, Fin.prod_univ_five, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.reduceSucc, Fin.reduceCastSucc, Matrix.cons_val]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← tlTet_perm_cedafb hr (J {2, 3, 4}) (I 0) x (J {0, 1, 4}) (I 3) (J {1, 2, 4}),
      ← tlTet_perm_beadfc hr (I 0) (J {1, 2, 3}) x (I 2) (J {0, 1, 4}) (J {1, 3, 4}),
      ← tlTet_perm_cedafb hr (J {1, 2, 3}) (I 4) x (J {0, 3, 4}) (I 2) (J {0, 1, 3}),
      ← tlTet_perm_beadfc hr (I 4) (J {0, 1, 2}) x (I 1) (J {0, 3, 4}) (J {0, 2, 3}),
      ← tlTet_perm_beadfc hr (J {0, 1, 2}) (I 3) x (J {2, 3, 4}) (I 1) (J {0, 2, 4}),
      tlTheta_swap12 r (J {1, 2, 3}) (I 2) x]
    ring
  · rfl

end Lightlike.TV
