import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.Jones

/-!
# The last Jones–Wenzl projector is negligible

`mtr q m Z` is the Markov trace on `m` strands (the closure by the rainbow of cups and caps, `closedVal`). If `Δ_j ≠ 0`
for `j < m₀` and `Δ_{m₀} = 0` (at `q = e^{iπ/r}`, `m₀ = r - 1`), then `mtr q m (p_{m₀} W) = 0` for every element `W`
of the Temperley–Lieb algebra on `m ≥ m₀` strands (`mtr_jw_mul_eq_zero`): close the strands beyond `p_{m₀}` one at a
time (`cap_mul_cup_mem`, the projector commutes with the far cups and caps), then `p_{m₀} W = c p_{m₀}` (`absorb`) and
the trace of `p_{m₀}` is `Δ_{m₀} = 0` (`closedVal_trace_jw`).
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The Markov trace on `m` strands: closing by the rainbow of `m` cups and caps. -/
noncomputable def mtr (q : kˣ) (m : ℕ) (Z : Module.End k (ModelSpace k)) : k :=
  closedVal (nestCap q 0 m * Z * nestCup q 0 m)

lemma mtr_succ (q : kˣ) (m : ℕ) (Z : Module.End k (ModelSpace k)) :
    mtr q (m + 1) Z = mtr q m (capOp q m * Z * cupOp q m) := by
  simp only [mtr, nestCap, nestCup, zero_add, mul_assoc]

lemma mtr_smul (q : kˣ) (m : ℕ) (c : k) (Z : Module.End k (ModelSpace k)) : mtr q m (c • Z) = c * mtr q m Z := by
  simp only [mtr, mul_smul_comm, smul_mul_assoc, closedVal_smul]

/-- An element of `C n` commutes with the cups and caps at the positions `m ≥ n + 1`. -/
lemma comm_cup_of_mem (q : kˣ) {n m : ℕ} (hm : n + 1 ≤ m) {z : Module.End k (ModelSpace k)} (hz : z ∈ CSub q n) :
    z * cupOp q m = cupOp q m * z ∧ capOp q m * z = z * capOp q m := by
  have hle : CSub q n ≤ Subalgebra.centralizer k {cupOp q m, capOp q m} := by
    unfold CSub tlSub
    refine Algebra.adjoin_le ?_
    rintro x ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rcases hg with rfl | hg
    · exact (e_mul_cup_near q (by omega)).symm
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact cap_mul_e_near q (by omega)
  have h := hle hz
  rw [Subalgebra.mem_centralizer_iff] at h
  exact ⟨(h (cupOp q m) (by simp)).symm, h (capOp q m) (by simp)⟩

/-- **Negligibility of the last Jones–Wenzl projector**: if `Δ_j ≠ 0` for `j < m₀` and `Δ_{m₀} = 0`, then the Markov
trace of `p_{m₀} W` vanishes for every element `W` of the Temperley–Lieb algebra on `m ≥ m₀` strands. -/
theorem mtr_jw_mul_eq_zero (q : kˣ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hd : ∀ j, j < m₀ → chebD (loopVal q) j ≠ 0)
    (h0 : chebD (loopVal q) m₀ = 0) :
    ∀ m, m₀ ≤ m → ∀ W ∈ CSub q (m - 1), mtr q m (jwAt q 0 m₀ * W) = 0 := by
  have hp := jwProps_of_le (isTL_shift (k := k) q 0) m₀ hd m₀ le_rfl
  have hpm : jwAt q 0 m₀ ∈ CSub q (m₀ - 1) := by simpa using jwAt_mem q 0 m₀
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro W hW
    obtain ⟨c, hc, -⟩ := absorb (k := k) (e := fun j => modelE q (j + 0)) (m := m₀ - 1)
      (fun j hj => hp.killL j (by omega)) (fun j hj => hp.killR j (by omega)) W (by simpa using hW)
    have : jwAt q 0 m₀ * W = c • jwAt q 0 m₀ := hc
    rw [this, mtr_smul, mtr, closedVal_trace_jw q m₀ hd m₀ le_rfl, h0, mul_zero]
  | succ m hm ih =>
    intro W hW
    obtain ⟨hcup, hcap⟩ := comm_cup_of_mem q (n := m₀ - 1) (m := m) (by omega) hpm
    have hW0 : W ∈ CSub q m := by simpa using hW
    have hW' : W ∈ CSub q (m + 1) := by
      unfold CSub tlSub at hW0 ⊢
      exact Algebra.adjoin_mono (by rintro x ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩) hW0
    have hred := cap_mul_cup_mem q hW' m m le_rfl le_rfl
    rw [mtr_succ, show capOp q m * (jwAt q 0 m₀ * W) * cupOp q m =
      jwAt q 0 m₀ * (capOp q m * W * cupOp q m) by rw [← mul_assoc, hcap]; simp only [mul_assoc]]
    exact ih _ (by simpa using hred)

end Lightlike.TemperleyLieb
