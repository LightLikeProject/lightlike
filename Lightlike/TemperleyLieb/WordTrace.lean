import Lightlike.TemperleyLieb.WeightedTrace
import Lightlike.TemperleyLieb.WordMembership
import Lightlike.TemperleyLieb.Rank

/-!
# The Markov trace is cyclic for words between different numbers of strands

A word of the model from `n` strands to `m` strands maps the window `n` into the window `m` (`IsTLWord.preserves`)
and intertwines the weights of the sequences (`IsTLWord.wtInt`); the cap does (`WtInt.of_capOp`), as the cup does.
So the Markov trace is cyclic across the two numbers of strands: `tr_n (U L) = tr_m (L U)` for words `L : n → m` and
`U : m → n` (`mtr_mul_comm_word`).
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- The cap at a position `i ≤ m` takes the window `m + 2` to the window `m` and intertwines the weights. -/
lemma WtInt.of_capOp (q : kˣ) {m i : ℕ} (hi : i ≤ m) : WtInt q m (m + 2) (capOp q i) := by
  classical
  intro τ _ σ
  simp only [capOp_single, capBasis, one_smul, Finsupp.single_apply]
  by_cases h : removeTwo τ i = σ
  · subst h
    simp only [↓reduceIte]
    have e := seqWt_insertTwo q hi (removeTwo τ i) (τ i) (τ (i + 1))
    rw [insertTwo_removeTwo] at e
    rw [e]
    have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
    rcases τ i <;> rcases τ (i + 1) <;> simp only [capWeight, Bool.false_eq_true, ↓reduceIte] <;>
      first
        | linear_combination (seqWt q m (removeTwo τ i) * ((q⁻¹ : kˣ) : k)) * hq
        | linear_combination (-seqWt q m (removeTwo τ i)) * hq
        | ring
  · simp only [h, ↓reduceIte]; ring

/-- An element of the subalgebra on `m` strands preserves the window `m`. -/
lemma preserves_of_mem_pred (q : kˣ) {m : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (m - 1)) :
    ∀ v ∈ Win k m, Z v ∈ Win k m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : CSub q (0 - 1) = (⊥ : Subalgebra k (Module.End k (ModelSpace k))) := by
      simp [CSub, tlSub]
    rw [hbot, Algebra.mem_bot] at hZ
    obtain ⟨c, rfl⟩ := hZ
    intro v hv
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ c hv
  · exact preserves_of_mem q (N := m) (m := m - 1) (by omega) hZ

/-- **A word maps the window of its source into the window of its target.** -/
theorem IsTLWord.preserves {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    ∀ v ∈ Win k n, X v ∈ Win k m := by
  induction hX with
  | one => intro v hv; simpa using hv
  | csub _ hZ ih => intro v hv; exact preserves_of_mem_pred q hZ _ (ih v hv)
  | cup j _ hj ih => intro v hv; exact cupOp_preserves q hj _ (ih v hv)
  | @cap m' X j _ hj ih =>
    intro v hv
    simpa using capOp_preserves q (n := m' + 2) (m := j) (by omega) _ (ih v hv)

/-- **A word intertwines the weights** of its source and target windows. -/
theorem IsTLWord.wtInt {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    WtInt q m n X := by
  have hw : ∀ {n m : ℕ} {X : Module.End k (ModelSpace k)}, IsTLWord q n m X →
      ∀ τ ∈ tailZero n, X (single τ 1) ∈ Win k m :=
    fun hX τ hτ => hX.preserves _ (single_mem_Win hτ 1)
  induction hX with
  | one => exact WtInt.of_mem q (Subalgebra.one_mem _)
  | csub hX hZ ih => exact (WtInt.of_mem q hZ).mul q ih (hw hX)
  | cup j hX hj ih => exact (WtInt.of_cupOp q hj).mul q ih (hw hX)
  | cap j hX hj ih => exact (WtInt.of_capOp q hj).mul q ih (hw hX)

/-- **Cyclicity of the Markov trace across numbers of strands**: for words `L : n → m` and `U : m → n`,
`tr_n (U L) = tr_m (L U)`. -/
theorem mtr_mul_comm_word (q : kˣ) {n m : ℕ} {U L : Module.End k (ModelSpace k)} (hU : IsTLWord q m n U)
    (hL : IsTLWord q n m L) : mtr q n (U * L) = mtr q m (L * U) := by
  rw [mtr_eq_wtr q n _ (hU.mul hL).mem_CSub, mtr_eq_wtr q m _ (hL.mul hU).mem_CSub]
  exact wtr_mul_swap q hU.wtInt (fun τ hτ => hU.preserves _ (single_mem_Win hτ 1))
    (fun σ hσ => hL.preserves _ (single_mem_Win hσ 1))

end Lightlike.TemperleyLieb
