import Mathlib

/-!
# Sorting an infinite family with finite sublevel sets

Let `λ : ι → ℝ` be a family on an infinite index type whose sublevel sets `{i | λ i ≤ c}` are all finite. Then `ι`
can be enumerated by `ℕ` in increasing order of `λ`: there is a bijection `e : ℕ ≃ ι` with `λ ∘ e` monotone and
tending to `∞` (`Lightlike.exists_sorted_enum`). Use: the eigenvalues of the Laplacian, counted with multiplicity,
form a sequence `λ₀ ≤ λ₁ ≤ … → ∞`.

The proof orders `ι` lexicographically by `(λ i, enc i)`, with `enc : ι ↪ ℕ` an injection, which exists because
`ι` is a countable union of finite sublevel sets. This order is linear and locally finite, with a least element and
no greatest one, so it is isomorphic to `ℕ` (`orderIsoNatOfLinearSuccPredArch`).
-/

open Set Filter

namespace Lightlike

/-- **An infinite family with finite sublevel sets can be sorted**: there is `e : ℕ ≃ ι` with `λ ∘ e` monotone and
`λ (e k) → ∞`. -/
theorem exists_sorted_enum {ι : Type*} [Infinite ι] (lam : ι → ℝ) (hfin : ∀ c : ℝ, {i | lam i ≤ c}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (lam ∘ e) ∧ Tendsto (lam ∘ e) atTop atTop := by
  have hcount : Countable ι := by
    have h : (univ : Set ι) = ⋃ k : ℕ, {i | lam i ≤ k} := by
      ext i; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact exists_nat_ge (lam i)
    exact Set.countable_univ_iff.1 (h ▸ countable_iUnion fun k => (hfin k).countable)
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  let key : ι → ℝ ×ₗ ℕ := fun i => toLex (lam i, enc i)
  have hkey : Function.Injective key := fun a b h => henc (by
    have := congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) h
    simpa [key] using this)
  let _ : LinearOrder ι := LinearOrder.lift' key hkey
  have hle : ∀ a b : ι, a ≤ b → lam a ≤ lam b := fun a b h => by
    have h' : key a ≤ key b := h
    rcases Prod.Lex.toLex_le_toLex.1 h' with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hlt : ∀ a b : ι, lam a < lam b → a < b := fun a b h => by
    have h' : key a < key b := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
    exact h'
  let _ : LocallyFiniteOrder ι := LocallyFiniteOrder.ofFiniteIcc fun a b =>
    (hfin (lam b)).subset fun i hi => hle _ _ hi.2
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  set S := (hfin (lam i₀)).toFinset with hS
  have hi₀ : i₀ ∈ S := by rw [hS, Finite.mem_toFinset, mem_ofPred_eq]
  set m := S.min' ⟨i₀, hi₀⟩ with hm
  let _ : OrderBot ι :=
    { bot := m
      bot_le := fun j => by
        by_cases hj : j ∈ S
        · exact S.min'_le j hj
        · rw [hS, Finite.mem_toFinset, mem_ofPred_eq, not_le] at hj
          have hmS : m ∈ S := S.min'_mem _
          rw [hS, Finite.mem_toFinset, mem_ofPred_eq] at hmS
          exact (hlt _ _ (lt_of_le_of_lt hmS hj)).le }
  have _ : NoMaxOrder ι := ⟨fun a => by
    by_contra h
    push Not at h
    exact Set.infinite_univ ((hfin (lam a)).subset fun j _ => hle _ _ (h j))⟩
  let _ : SuccOrder ι := LinearLocallyFiniteOrder.succOrder ι
  let _ : PredOrder ι := LinearLocallyFiniteOrder.predOrder ι
  let o : ι ≃o ℕ := orderIsoNatOfLinearSuccPredArch
  refine ⟨o.symm.toEquiv, fun a b hab => hle _ _ (o.symm.monotone hab), ?_⟩
  rw [tendsto_atTop]
  intro c
  have hf := ((hfin c).preimage o.symm.injective.injOn).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at hf
  filter_upwards [hf] with k hk
  simp only [mem_preimage, mem_ofPred_eq, not_le] at hk
  exact hk.le

end Lightlike
