import Lightlike.TuraevViro.Reflect.QDougallAll
import Lightlike.TuraevViro.Reflect.SixJOrth

/-!
# The full q-orthogonality of the 6j symbol

For every level `r ≥ 2` and all colours,
`Σ_x [x+1] [q+1] {B A x; E F q} {B A x; E F q'} = δ_{q q'}` when `q` is admissible with `A, E` and
with `B, F`, and `0` otherwise: the q-analogue of the classical `sixJSym_orth_all`. The diagonal
`q = q'` is `qOrthogonality_proved`; the off-diagonal `q ≠ q'` comes from the orthogonality of the
q-Racah sums for different sixth colours (`sixj_offdiag`), after the normalisation of the 6j symbol
is taken out of the sum.

## Main results

* `qSixJ_orth_offdiag`: for two different admissible sixth colours the sum vanishes.
* `qSixJ_orth_all`: the full orthogonality relation, with no hypothesis beyond `2 ≤ r`.

## References

* `koekoek-swarttouw-1996`, the q-Racah polynomials; `turaev-1994`, Chapter VI (6j symbols).
-/

set_option maxHeartbeats 400000

namespace Lightlike.TV.Refl

open Lightlike.TV Finset

/-- Restricting a sum of products of two columns over the third colour to a progression that covers
the admissible third colours. -/
lemma sum_reindex_mul {r : ℕ} (hr : 2 ≤ r) (B A E F q q' xL n : ℕ)
    (hadm : ∀ k ≤ n, qAdm r B A (xL + 2 * k) ∧ qAdm r E F (xL + 2 * k))
    (hcov : ∀ x, qAdm r B A x ∧ qAdm r E F x → ∃ k ≤ n, x = xL + 2 * k) :
    ∑ x ∈ range (r - 1), qnum r (x + 1) * (qSixJ r B A x E F q * qSixJ r B A x E F q') =
      ∑ k ∈ range (n + 1), qnum r (xL + 2 * k + 1) *
        (qSixJ r B A (xL + 2 * k) E F q * qSixJ r B A (xL + 2 * k) E F q') := by
  have hinj : Set.InjOn (fun k => xL + 2 * k) (range (n + 1) : Set ℕ) := fun a _ b _ h => by
    simp only at h; omega
  rw [← Finset.sum_image (f := fun x => qnum r (x + 1) *
    (qSixJ r B A x E F q * qSixJ r B A x E F q')) hinj]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have := (hadm k (by simpa [Nat.lt_succ_iff] using hk)).1
    unfold qAdm Lightlike.Pentagon.Tri at this
    simp only [Finset.mem_range]; omega
  · intro x _ hx
    by_contra hne
    have h0 : qSixJ r B A x E F q ≠ 0 := by
      intro h; exact hne (by rw [h]; simp)
    obtain ⟨h1, -, -, h4⟩ := qSixJ_ok h0
    obtain ⟨k, hk, rfl⟩ := hcov x ⟨h1, h4⟩
    exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)

/-- One product term, in the variables of the recurrence. -/
lemma term_eq_mul {r : ℕ} (B A E F q q' x : ℕ) (h1 : qAdm r B A x) (h4 : qAdm r E F x)
    (h2 : qAdm r B F q) (h3 : qAdm r E A q) (h2' : qAdm r B F q') (h3' : qAdm r E A q') :
    qnum r (x + 1) * (qSixJ r B A x E F q * qSixJ r B A x E F q') =
      (qDelta r B F q * qDelta r E A q * qDelta r B F q' * qDelta r E A q') *
        (jOmega r B A E F x * Sj r B A E F q (x : ℤ) * Sj r B A E F q' (x : ℤ)) := by
  have hs : ∀ p, qAdm r B F p → qAdm r E A p → qSixJ r B A x E F p =
      qDelta r B A x * qDelta r B F p * qDelta r E A p * qDelta r E F x * Sj r B A E F p (x : ℤ) := by
    intro p hp1 hp2
    unfold qSixJ
    simp only [h1, h4, hp1, hp2, and_self, ite_true]
    rw [qRacahSum_eq_Sj]
  rw [hs q h2 h3, hs q' h2' h3']; unfold jOmega; ring

/-- **Off-diagonal q-orthogonality of the 6j symbol.** For two different sixth colours `q ≠ q'`,
each admissible with `B, F` and with `E, A`, the weighted sum over the third colour of the product
of the two columns vanishes, at every level `r ≥ 2`. -/
theorem qSixJ_orth_offdiag {r : ℕ} (hr : 2 ≤ r) (B A E F q q' : ℕ) (hq1 : qAdm r B F q)
    (hq2 : qAdm r E A q) (hq1' : qAdm r B F q') (hq2' : qAdm r E A q') (hne : q ≠ q') :
    ∑ x ∈ range (r - 1), qnum r (x + 1) * (qSixJ r B A x E F q * qSixJ r B A x E F q') = 0 := by
  have hqf := hq1; have hqe := hq2
  unfold qAdm Lightlike.Pentagon.Tri at hq1 hq2
  have hparX : (B + A + E + F) % 2 = 0 := by omega
  have iffX := adm_pair_iff hr hparX
  obtain ⟨xLpar, xHpar, -, hloX0, hhiX0⟩ :=
    pair_facts (r := r) (a := B) (b := A) (c := E) (d := F) hparX (by omega) (by omega)
  have hxle : aLo B A E F ≤ aHi r B A E F := by
    have h1 := (aLo_spec B A E F).2.2.2.2
    have h2 := (aHi_spec r B A E F).2.2.2.2
    omega
  obtain ⟨sL1, sL2, sL3, sL4, -⟩ := aLo_spec B A E F
  obtain ⟨sH1, sH2, sH3, sH4, -⟩ := aHi_spec r B A E F
  have hadmX : ∀ k ≤ (aHi r B A E F - aLo B A E F) / 2,
      qAdm r B A (aLo B A E F + 2 * k) ∧ qAdm r E F (aLo B A E F + 2 * k) := by
    intro k hk
    rw [iffX]
    omega
  have hxn : aLo B A E F + 2 * ((aHi r B A E F - aLo B A E F) / 2) = aHi r B A E F := by omega
  have hcov : ∀ x, qAdm r B A x ∧ qAdm r E F x →
      ∃ k ≤ (aHi r B A E F - aLo B A E F) / 2, x = aLo B A E F + 2 * k := by
    intro x hx
    have := (iffX x).1 hx
    exact ⟨(x - aLo B A E F) / 2, by omega, by omega⟩
  rw [sum_reindex_mul hr B A E F q q' _ _ hadmX hcov]
  have hterm : ∀ k ∈ range ((aHi r B A E F - aLo B A E F) / 2 + 1),
      qnum r (aLo B A E F + 2 * k + 1) *
        (qSixJ r B A (aLo B A E F + 2 * k) E F q * qSixJ r B A (aLo B A E F + 2 * k) E F q') =
      (qDelta r B F q * qDelta r E A q * qDelta r B F q' * qDelta r E A q') *
        (jOmega r B A E F (aLo B A E F + 2 * k) *
          Sj r B A E F q ((aLo B A E F + 2 * k : ℕ) : ℤ) *
          Sj r B A E F q' ((aLo B A E F + 2 * k : ℕ) : ℤ)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ha := hadmX k (by omega)
    exact term_eq_mul B A E F q q' _ ha.1 ha.2 hqf hqe hq1' hq2'
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sixj_offdiag hr B A E F (aLo B A E F) ((aHi r B A E F - aLo B A E F) / 2) hadmX hloX0
      (by rw [hxn]; exact hhiX0) hqf hqe hq1' hq2' (qAdm_lt hr hqf) (qAdm_lt hr hq1') hne,
    mul_zero]

/-- A column of the 6j matrix whose sixth colour is not admissible with `B, F` and `E, A` is zero. -/
lemma qSixJ_col_zero {r B A E F q : ℕ} (h : ¬ (qAdm r B F q ∧ qAdm r E A q)) (x : ℕ) :
    qSixJ r B A x E F q = 0 := by
  by_contra hne
  obtain ⟨-, h2, h3, -⟩ := qSixJ_ok hne
  exact h ⟨h2, h3⟩

/-- **The q-orthogonality of the 6j symbol**, diagonal and off-diagonal, at every level `r ≥ 2`:
`Σ_x [x+1] [q+1] {B A x; E F q} {B A x; E F q'}` is `1` when `q = q'` and `q` is admissible with
`A, E` and with `B, F`, and `0` otherwise. The q-analogue of `sixJSym_orth_all`; no hypothesis
beyond `2 ≤ r`. -/
theorem qSixJ_orth_all {r : ℕ} (hr : 2 ≤ r) (B A E F q q' : ℕ) :
    ∑ x ∈ range (r - 1), qnum r (x + 1) * qnum r (q + 1) *
        (qSixJ r B A x E F q * qSixJ r B A x E F q') =
      if q = q' ∧ qAdm r A E q ∧ qAdm r B q F then 1 else 0 := by
  have hfac : ∑ x ∈ range (r - 1), qnum r (x + 1) * qnum r (q + 1) *
        (qSixJ r B A x E F q * qSixJ r B A x E F q') =
      qnum r (q + 1) * ∑ x ∈ range (r - 1), qnum r (x + 1) *
        (qSixJ r B A x E F q * qSixJ r B A x E F q') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfac]
  by_cases hqq : q = q'
  · subst hqq
    have hd : ∑ x ∈ range (r - 1), qnum r (x + 1) * qSixJ r B A x E F q ^ 2 =
        if qAdm r A E q ∧ qAdm r B q F then 1 / qnum r (q + 1) else 0 :=
      qOrthogonality_proved hr B A E F q
    have hsq : ∑ x ∈ range (r - 1), qnum r (x + 1) *
        (qSixJ r B A x E F q * qSixJ r B A x E F q) =
        ∑ x ∈ range (r - 1), qnum r (x + 1) * qSixJ r B A x E F q ^ 2 :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hsq, hd]
    by_cases hok : qAdm r A E q ∧ qAdm r B q F
    · have hpos : 0 < qnum r (q + 1) :=
        qnum_pos hr (Nat.succ_pos q) (qAdm_lt hr (qAdm_swap23 hok.2))
      simp only [hok, and_self, ite_true]
      field_simp
    · simp only [hok, and_false, ite_false, mul_zero]
  · simp only [hqq, false_and, ite_false]
    by_cases hc : (qAdm r B F q ∧ qAdm r E A q) ∧ (qAdm r B F q' ∧ qAdm r E A q')
    · rw [qSixJ_orth_offdiag hr B A E F q q' hc.1.1 hc.1.2 hc.2.1 hc.2.2 hqq, mul_zero]
    · rw [not_and_or] at hc
      have hz : ∀ x ∈ range (r - 1), qnum r (x + 1) *
          (qSixJ r B A x E F q * qSixJ r B A x E F q') = 0 := by
        intro x _
        rcases hc with h | h
        · rw [qSixJ_col_zero h x]; ring
        · rw [qSixJ_col_zero h x]; ring
      rw [Finset.sum_eq_zero hz, mul_zero]

end Lightlike.TV.Refl
