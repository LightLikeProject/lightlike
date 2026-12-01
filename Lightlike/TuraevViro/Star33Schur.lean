import Lightlike.TuraevViro.Star33CutWords
import Lightlike.TemperleyLieb.WordProjector

/-!
# Schur off the diagonal, and the Schur hypothesis of the cut gluing

A word `X` from `a + b` to `c + d` strands between the vertex `V_i(a, b)` and the dual vertex `W_j(c, d)` of two
different channels vanishes (`Wop_mul_word_mul_Vop_ne`): `W_j X V_i` is a word between the projectors on its two
channels, and the wider one kills it (`IsTLWord.mul_jwAt_eq_zero`, `IsTLWord.jwAt_mul_eq_zero`). With the diagonal
(`Wop_mul_word_mul_Vop`) this is the Schur hypothesis `hS` of `closedVal_cut_of_fusion` for any word and any sets of
channels whose projectors are defined (`schur_hS`), with the coefficient `schurCoef`; for the cut words of the 15j
network it follows from their membership (`schur_hS_net15jCut3R`, `schur_hS_net15jCut1R`, `schur_hS_net15jCut1RH`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Schur off the diagonal**: a word between the vertex `V_i(a, b)` and the dual vertex `W_j(c, d)` of two different
channels vanishes. -/
theorem Wop_mul_word_mul_Vop_ne (q : kˣ) (hδ : loopVal q ≠ 0) {a b c d i j : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hjc : j ≤ c) (hjd : j ≤ d) (hne : a + b - 2 * i ≠ c + d - 2 * j) {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord q (a + b) (c + d) X)
    (hd : ∀ t, t < max (a + b - 2 * i) (c + d - 2 * j) → chebD (loopVal q) t ≠ 0) :
    Wop q c d j * X * Vop q a b i = 0 := by
  have hV : IsTLWord q (a + b - 2 * i) (a + b) (Vop q a b i) := by
    have := isTLWord_sh_Vop q (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i) hia hib (by omega)
    rw [sh_zero_left] at this; exact this.cast_counts rfl (by omega)
  have hW : IsTLWord q (c + d) (c + d - 2 * j) (Wop q c d j) := by
    have := isTLWord_sh_Wop q (p := 0) (x := c) (y := d) (f := j) (m := c + d - 2 * j) hjc hjd (by omega)
    rw [sh_zero_left] at this; exact this.cast_counts (by omega) rfl
  have hY := (hW.mul hX).mul hV
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hd' : ∀ t, t < c + d - 2 * j → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
    have hp : jwAt q 0 (c + d - 2 * j) * (Wop q c d j * X * Vop q a b i) = Wop q c d j * X * Vop q a b i := by
      rw [Wop]; simp only [← mul_assoc, jwAt_idem (k := k) q le_rfl hd']
    rw [← hp]; exact hY.jwAt_mul_eq_zero hδ hd' h
  · have hd' : ∀ t, t < a + b - 2 * i → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
    have hp : Wop q c d j * X * Vop q a b i * jwAt q 0 (a + b - 2 * i) = Wop q c d j * X * Vop q a b i := by
      rw [Vop]; simp only [mul_assoc, jwAt_idem (k := k) q le_rfl hd']
    rw [← hp]; exact hY.mul_jwAt_eq_zero hδ hd' h

/-- The Schur coefficient of the channel `i`: the Markov trace of `W_j X V_i` over `Δ_e`, `j` the channel of `(c, d)`
with the same `e = a + b - 2i`. -/
noncomputable def schurCoef (q : kˣ) (a b c d : ℕ) (X : Module.End k (ModelSpace k)) (i : ℕ) : k :=
  mtr q (a + b - 2 * i) (Wop q c d ((c + d - (a + b - 2 * i)) / 2) * X * Vop q a b i) /
    chebD (loopVal q) (a + b - 2 * i)

/-- **The Schur hypothesis of the cut gluing** (`hS` of `closedVal_cut_of_fusion`) for a word `X` and channel sets
whose projectors are defined. -/
theorem schur_hS (q : kˣ) (hδ : loopVal q ≠ 0) (a b c d : ℕ) (Pab Pcd : Finset ℕ)
    (hPab : ∀ i ∈ Pab, i ≤ a ∧ i ≤ b) (hPcd : ∀ j ∈ Pcd, j ≤ c ∧ j ≤ d)
    (hdab : ∀ i ∈ Pab, ∀ t, t ≤ a + b - 2 * i → chebD (loopVal q) t ≠ 0)
    (hdcd : ∀ j ∈ Pcd, ∀ t, t ≤ c + d - 2 * j → chebD (loopVal q) t ≠ 0)
    {X : Module.End k (ModelSpace k)} (hX : IsTLWord q (a + b) (c + d) X) :
    ∀ i ∈ Pab, ∀ j ∈ Pcd, Wop q c d j * X * Vop q a b i =
      if a + b - 2 * i = c + d - 2 * j then schurCoef q a b c d X i • jwAt q 0 (a + b - 2 * i) else 0 := by
  intro i hi j hj
  obtain ⟨hia, hib⟩ := hPab i hi
  obtain ⟨hjc, hjd⟩ := hPcd j hj
  split_ifs with h
  · have hjj : (c + d - (a + b - 2 * i)) / 2 = j := by omega
    rw [Wop_mul_word_mul_Vop q hia hib hjc hjd rfl h.symm hX (fun t ht => hdab i hi t ht.le) (hdab i hi _ le_rfl),
      schurCoef, hjj]
  · refine Wop_mul_word_mul_Vop_ne q hδ hia hib hjc hjd h hX fun t ht => ?_
    rcases le_total (a + b - 2 * i) (c + d - 2 * j) with hle | hle
    · exact hdcd j hj t (by omega)
    · exact hdab i hi t (by omega)

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The Schur hypothesis of the gluing at `3̂` (`closedVal_net15jCut3_glue`) for the cut word `net15jCut3R`. -/
theorem schur_hS_net15jCut3R (hT : Net15jAdmissible J I) (hδ : loopVal (a ^ 2) ≠ 0) (Pab Pcd : Finset ℕ)
    (hPab : ∀ i ∈ Pab, i ≤ J {1, 2, 4} ∧ i ≤ J {0, 1, 4}) (hPcd : ∀ j ∈ Pcd, j ≤ J {0, 2, 4} ∧ j ≤ J {0, 1, 2})
    (hdab : ∀ i ∈ Pab, ∀ t, t ≤ J {1, 2, 4} + J {0, 1, 4} - 2 * i → chebD (loopVal (a ^ 2)) t ≠ 0)
    (hdcd : ∀ j ∈ Pcd, ∀ t, t ≤ J {0, 2, 4} + J {0, 1, 2} - 2 * j → chebD (loopVal (a ^ 2)) t ≠ 0) :
    ∀ i ∈ Pab, ∀ j ∈ Pcd,
      Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) j * net15jCut3R a J I * Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) i =
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
          schurCoef (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2}) (net15jCut3R a J I) i •
            jwAt (a ^ 2) 0 (J {1, 2, 4} + J {0, 1, 4} - 2 * i) else 0 :=
  schur_hS _ hδ _ _ _ _ Pab Pcd hPab hPcd hdab hdcd
    ((isTLWord_net15jCut3R a J I hT).cast_counts (Nat.add_comm _ _) (Nat.add_comm _ _))

/-- The Schur hypothesis of the gluing at `1̂` (`closedVal_net15jCut1_glue`) for the cut word `net15jCut1R`. -/
theorem schur_hS_net15jCut1R (hT : Net15jAdmissible J I) (hδ : loopVal (a ^ 2) ≠ 0) (Pab Pcd : Finset ℕ)
    (hPab : ∀ i ∈ Pab, i ≤ J {2, 3, 4} ∧ i ≤ J {0, 2, 4}) (hPcd : ∀ j ∈ Pcd, j ≤ J {0, 3, 4} ∧ j ≤ J {0, 2, 3})
    (hdab : ∀ i ∈ Pab, ∀ t, t ≤ J {2, 3, 4} + J {0, 2, 4} - 2 * i → chebD (loopVal (a ^ 2)) t ≠ 0)
    (hdcd : ∀ j ∈ Pcd, ∀ t, t ≤ J {0, 3, 4} + J {0, 2, 3} - 2 * j → chebD (loopVal (a ^ 2)) t ≠ 0) :
    ∀ i ∈ Pab, ∀ j ∈ Pcd,
      Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * net15jCut1R a J I * Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i =
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (net15jCut1R a J I) i •
            jwAt (a ^ 2) 0 (J {2, 3, 4} + J {0, 2, 4} - 2 * i) else 0 :=
  schur_hS _ hδ _ _ _ _ Pab Pcd hPab hPcd hdab hdcd
    ((isTLWord_net15jCut1R a J I hT).cast_counts (Nat.add_comm _ _) rfl)

/-- The Schur hypothesis for the mirrored cut word `net15jCut1RH`, from the legs `(024, 234)` to `(023, 034)`. -/
theorem schur_hS_net15jCut1RH (hT : Net15jAdmissible J I) (hδ : loopVal (a ^ 2) ≠ 0) (Pab Pcd : Finset ℕ)
    (hPab : ∀ i ∈ Pab, i ≤ J {0, 2, 4} ∧ i ≤ J {2, 3, 4}) (hPcd : ∀ j ∈ Pcd, j ≤ J {0, 2, 3} ∧ j ≤ J {0, 3, 4})
    (hdab : ∀ i ∈ Pab, ∀ t, t ≤ J {0, 2, 4} + J {2, 3, 4} - 2 * i → chebD (loopVal (a ^ 2)) t ≠ 0)
    (hdcd : ∀ j ∈ Pcd, ∀ t, t ≤ J {0, 2, 3} + J {0, 3, 4} - 2 * j → chebD (loopVal (a ^ 2)) t ≠ 0) :
    ∀ i ∈ Pab, ∀ j ∈ Pcd,
      Wop (a ^ 2) (J {0, 2, 3}) (J {0, 3, 4}) j * net15jCut1RH a J I * Vop (a ^ 2) (J {0, 2, 4}) (J {2, 3, 4}) i =
        if J {0, 2, 4} + J {2, 3, 4} - 2 * i = J {0, 2, 3} + J {0, 3, 4} - 2 * j then
          schurCoef (a ^ 2) (J {0, 2, 4}) (J {2, 3, 4}) (J {0, 2, 3}) (J {0, 3, 4}) (net15jCut1RH a J I) i •
            jwAt (a ^ 2) 0 (J {0, 2, 4} + J {2, 3, 4} - 2 * i) else 0 :=
  schur_hS _ hδ _ _ _ _ Pab Pcd hPab hPcd hdab hdcd
    ((isTLWord_net15jCut1RH a J I hT).cast_counts rfl (Nat.add_comm _ _))

end Lightlike.TV
