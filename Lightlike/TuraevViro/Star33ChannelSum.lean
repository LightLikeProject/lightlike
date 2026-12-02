import Lightlike.TuraevViro.QNumber

/-!
# The channel sum of a gluing

A gluing at a root of unity is a double sum over the channels `i` of the lower legs `(a, b)` and `j` of the upper legs
`(c, d)` within the level, of terms that vanish unless the two channels carry the same colour `a + b - 2i = c + d - 2j`.
Such a sum is the sum over the colours `e` below `r - 1` admissible within the level with both leg pairs, of the term at
the channels of `e` (`sum_glue_channels`).
-/

namespace Lightlike.TV

open Finset

/-- **The double channel sum of a gluing is a sum over the common colours.** -/
theorem sum_glue_channels {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 2 ≤ r) (a b c d : ℕ) (F : ℕ → ℕ → M) :
    (∑ i ∈ (range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
      ∑ j ∈ (range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
        if a + b - 2 * i = c + d - 2 * j then F i j else 0) =
      ∑ e ∈ range (r - 1), if qAdm r a b e ∧ qAdm r c d e then F ((a + b - e) / 2) ((c + d - e) / 2) else 0 := by
  rw [← sum_product', ← sum_filter, ← sum_filter]
  refine sum_nbij' (fun p => a + b - 2 * p.1) (fun e => ((a + b - e) / 2, (c + d - e) / 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, he⟩ := hp
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    unfold qAdm Lightlike.Pentagon.Tri
    omega
  · intro e he
    simp only [coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at he ⊢
    obtain ⟨he, ⟨⟨h1, h2, h3, h4⟩, h5⟩, ⟨h6, h7, h8, h9⟩, h10⟩ := he
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> (try rw [Nat.lt_succ_iff, le_min_iff]) <;> omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, he⟩ := hp
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    ext <;> simp only <;> omega
  · intro e he
    simp only [coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at he
    obtain ⟨he, ⟨⟨h1, h2, h3, h4⟩, h5⟩, _⟩ := he
    simp only
    omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, he⟩ := hp
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    congr 1 <;> omega

end Lightlike.TV
