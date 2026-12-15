import Lightlike.Gauge.BRST.Koszul

/-!
# The Koszul differential squares to zero

The two ways of contracting `e_{S ∪ {i, j}}` with `Φ_i` and `Φ_j` carry opposite signs:
`ε(i, S) ε(j, S ∪ {i}) = -ε(j, S) ε(i, S ∪ {j})` for `i ≠ j` outside `S`, so the terms of `d² c` cancel in pairs.
-/

namespace Lightlike.Gauge.BRST

variable {X : Type*} {k : ℕ}

theorem koszulSign_insert_of_lt {S : Finset (Fin k)} {i j : Fin k} (hi : i ∉ S) (h : i < j) :
    koszulSign (insert i S) j = -koszulSign S j := by
  unfold koszulSign
  rw [Finset.filter_insert]
  simp only [h, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_filter.1 hm).1), pow_succ]
  ring

theorem koszulSign_insert_of_gt {S : Finset (Fin k)} {i j : Fin k} (h : j < i) :
    koszulSign (insert i S) j = koszulSign S j := by
  unfold koszulSign
  rw [Finset.filter_insert]
  simp only [not_lt.2 h.le, ↓reduceIte]

/-- **The sign rule**: the two orders of contraction carry opposite signs. -/
theorem koszulSign_swap {S : Finset (Fin k)} {i j : Fin k} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    koszulSign S i * koszulSign (insert i S) j = -(koszulSign S j * koszulSign (insert j S) i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [koszulSign_insert_of_lt hi h, koszulSign_insert_of_gt h]; ring
  · rw [koszulSign_insert_of_gt h, koszulSign_insert_of_lt hj h]; ring

/-- **`d² = 0`.** -/
theorem koszulD_koszulD (Φ : X → Fin k → ℝ) (c : Finset (Fin k) → X → ℝ) : koszulD Φ (koszulD Φ c) = 0 := by
  funext S x
  simp only [koszulD, Pi.zero_apply, Finset.mul_sum]
  set T : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else
    koszulSign S i * koszulSign (insert i S) j * Φ x i * Φ x j * c (insert j (insert i S)) x with hT
  have hcompl : ∀ i ∈ Sᶜ, (insert i S)ᶜ = Sᶜ.erase i := fun i _ => by
    ext j; simp [Finset.mem_erase]
  have h1 : ∑ i ∈ Sᶜ, ∑ j ∈ (insert i S)ᶜ, koszulSign S i * Φ x i *
      (koszulSign (insert i S) j * Φ x j * c (insert j (insert i S)) x) = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcompl i hi, ← Finset.sum_erase_add _ _ hi]
    simp only [hT, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]; ring
  have hanti : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, T i j = -T j i := by
    intro i hi j hj
    simp only [hT]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      rw [Finset.insert_comm j i S]
      have := koszulSign_swap (Finset.mem_compl.1 hi) (Finset.mem_compl.1 hj) hij
      linear_combination (Φ x i * Φ x j * c (insert i (insert j S)) x) * this
  rw [h1]
  have h2 : ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j = -∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => hanti i hi j hj
  linarith

end Lightlike.Gauge.BRST
