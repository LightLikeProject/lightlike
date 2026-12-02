import Lightlike.TemperleyLieb.QuantumSymmetry
import Lightlike.TuraevViro.Star33Isotopy

/-!
# Sphericality of the closed value for every Temperley–Lieb element

For every element `Z` of the Temperley–Lieb algebra on `n ≥ 1` strands, the closure on the left equals the closure on
the right (the Markov trace): `closedVal (nestCap 0 n * sh n Z * nestCup 0 n) = mtr n Z`
(`closedVal_left_eq_mtr_of_mem`). An arc may be taken over the point at infinity whatever operator it closes, with no
Jones–Wenzl projector (`closedVal_left_eq_mtr` needs one).

The proof: the mirror (`reflectOp`) carries the left closure to the right closure of the mirrored element, whose
weighted trace has the weights of the left closure (`-q⁻¹` for a bit `1`, `-q` for a bit `0`); the two weighted traces
agree on Temperley–Lieb elements because `K - K⁻¹ = (q - q⁻¹)(E F - F E)` for the action of `U_q(sl₂)`, which commutes
with them (`wtr_eq_sum_seqWtL`).
-/

open Finsupp Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] (q : kˣ)

/-- The mirror conjugates `e_j` to `e_{n-2-j}`. -/
lemma reflectOp_conj_modelE {n j : ℕ} (hj : j + 2 ≤ n) :
    reflectOp k n * modelE q j * reflectOp k n = modelE q (n - 2 - j) := by
  have h := modelE_reflect (k := k) q j (n - 2 - j)
  rw [show j + (n - 2 - j) + 2 = n by omega] at h
  rw [← h, mul_assoc, reflectOp_mul_self, mul_one]

/-- **The mirror of a Temperley–Lieb element**, and the mirror of its translate past `n` strands. -/
lemma reflect_mem_and_sh {n : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) :
    reflectOp k n * Z * reflectOp k n ∈ CSub q (n - 1) ∧
      reflectOp k (2 * n) * sh n Z * reflectOp k (2 * n) = reflectOp k n * Z * reflectOp k n := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [reflectOp_conj_modelE q (by omega)]
      exact Algebra.subset_adjoin ⟨n - 2 - j, by omega, rfl⟩
    · rw [reflectOp_conj_modelE q (by omega), sh_modelE, reflectOp_conj_modelE q (by omega)]
      congr 1; omega
  | algebraMap r =>
    have e : ∀ N, reflectOp k N * algebraMap k (Module.End k (ModelSpace k)) r * reflectOp k N =
        algebraMap k (Module.End k (ModelSpace k)) r := fun N => by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, reflectOp_mul_self]
    refine ⟨by rw [e]; exact Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [e, Algebra.algebraMap_eq_smul_one, sh_smul, sh_one, ← Algebra.algebraMap_eq_smul_one, e]
  | add x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [mul_add, add_mul]; exact Subalgebra.add_mem _ hx.1 hy.1
    · rw [sh_add, mul_add, add_mul, hx.2, hy.2, mul_add, add_mul]
  | mul x y _ _ hx hy =>
    have ex : ∀ (N : ℕ) (A B : Module.End k (ModelSpace k)), reflectOp k N * (A * B) * reflectOp k N =
        (reflectOp k N * A * reflectOp k N) * (reflectOp k N * B * reflectOp k N) := fun N A B => by
      simp only [mul_assoc]; rw [← mul_assoc (reflectOp k N) (reflectOp k N), reflectOp_mul_self, one_mul]
    refine ⟨by rw [ex]; exact Subalgebra.mul_mem _ hx.1 hy.1, ?_⟩
    rw [sh_mul, ex, hx.2, hy.2, ex]

/-- The left closure is the Markov trace of the mirror. -/
lemma closedVal_left_eq_mtr_reflect {n : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) :
    closedVal (nestCap q 0 n * sh n Z * nestCup q 0 n) = mtr q n (reflectOp k n * Z * reflectOp k n) := by
  have h1 := reflect_nestCap (k := k) q (le_refl 0) n
  have h2 := reflect_nestCup (k := k) q (le_refl 0) n
  simp only [Nat.sub_self, reflectOp_zero, one_mul, mul_one, show 0 + 2 * n = 2 * n by ring] at h1 h2
  rw [mtr, ← (reflect_mem_and_sh q hZ).2]
  calc closedVal (nestCap q 0 n * sh n Z * nestCup q 0 n)
      = closedVal (nestCap q 0 n * reflectOp k (2 * n) * sh n Z * (reflectOp k (2 * n) * nestCup q 0 n)) := by
        rw [← h1, h2]
    _ = _ := by simp only [mul_assoc]

/-- The mirror reverses and flips the bits of the window, so it permutes the window sequences. -/
lemma reflect_mem_tailZero {n : ℕ} {σ : ℕ → Bool} (h : σ ∈ tailZero n) : reflect n σ ∈ tailZero n := fun j hj => by
  simp only [reflect, show ¬ j < n by omega, ite_false]; exact h j hj

/-- The weight of a mirrored sequence is the weight of the left closure. -/
lemma seqWt_reflect (n : ℕ) (ρ : ℕ → Bool) : seqWt q n (reflect n ρ) = seqWtL q n ρ := by
  rw [seqWt, seqWtL, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  simp only [reflect, show n - 1 - t < n by omega, ite_true, show n - 1 - (n - 1 - t) = t by omega]
  cases ρ t <;> simp

/-- The mirror on coefficients. -/
lemma reflectOp_apply (N : ℕ) (v : ModelSpace k) (σ : ℕ → Bool) : reflectOp k N v σ = v (reflect N σ) := by
  have h := Finsupp.mapDomain_apply_of_injective (Function.LeftInverse.injective (reflect_reflect N)) v (reflect N σ)
  rw [reflect_reflect] at h
  exact h

/-- The coefficient of a mirrored operator. -/
lemma reflect_conj_apply (n : ℕ) (Z : Module.End k (ModelSpace k)) (σ : ℕ → Bool) :
    (reflectOp k n * Z * reflectOp k n) (single σ 1) σ = Z (single (reflect n σ) 1) (reflect n σ) := by
  rw [Module.End.mul_apply, Module.End.mul_apply, reflectOp_single, reflectOp_apply]

/-- **Sphericality**: for every Temperley–Lieb element on `n ≥ 1` strands, the closure on the left is the Markov
trace. -/
theorem closedVal_left_eq_mtr_of_mem {n : ℕ} (hn : 1 ≤ n) {Z : Module.End k (ModelSpace k)}
    (hZ : Z ∈ CSub q (n - 1)) : closedVal (nestCap q 0 n * sh n Z * nestCup q 0 n) = mtr q n Z := by
  classical
  rw [closedVal_left_eq_mtr_reflect q hZ, mtr_eq_wtr q n _ (reflect_mem_and_sh q hZ).1, mtr_eq_wtr q n Z hZ,
    wtr_eq_sum_seqWtL q hn hZ, wtr]
  refine Finset.sum_nbij' (reflect n) (reflect n) (fun σ hσ => mem_winSet.mpr (reflect_mem_tailZero
    (mem_winSet.mp hσ))) (fun σ hσ => mem_winSet.mpr (reflect_mem_tailZero (mem_winSet.mp hσ)))
    (fun σ _ => reflect_reflect n σ) (fun σ _ => reflect_reflect n σ) fun σ _ => ?_
  rw [reflect_conj_apply, ← seqWt_reflect, reflect_reflect]

end Lightlike.TV
