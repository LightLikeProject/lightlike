import Lightlike.TemperleyLieb.GramVanish
import Lightlike.TemperleyLieb.WordMembership

/-!
# Words between projectors of different widths vanish

A word of the model from `n` strands to `m` strands keeps the parity of the number of strands
(`IsTLWord.parity`). If it lowers the number of strands it kills the Jones–Wenzl projector on its source
(`IsTLWord.mul_jwAt_eq_zero`); if it raises it, the projector on its target kills it (`IsTLWord.jwAt_mul_eq_zero`).
The only case to check is where the word is squeezed to the width of the projector: there it is an element of the
Temperley–Lieb subalgebra, which the projector absorbs as a scalar (`proj_absorb`), next to a cap, resp. a cup, which
the projector kills (`cap_mul_proj_zero`, `proj_mul_cup_zero`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A word keeps the parity of the number of strands. -/
theorem IsTLWord.parity {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    n % 2 = m % 2 := by
  obtain ⟨d, e, M, Z, -, hm, hn, -⟩ := hX.normalForm
  omega

/-- **A word that lowers the number of strands kills the projector on its source.** -/
theorem IsTLWord.mul_jwAt_eq_zero {q : kˣ} (hδ : loopVal q ≠ 0) {n m : ℕ} {Y : Module.End k (ModelSpace k)}
    (hY : IsTLWord q n m Y) (hd : ∀ t, t < n → chebD (loopVal q) t ≠ 0) (hmn : m < n) : Y * jwAt q 0 n = 0 := by
  induction hY with
  | one => omega
  | csub hX hZ ih => rw [mul_assoc, ih hmn, mul_zero]
  | cup j hX hj ih => rw [mul_assoc, ih (by omega), mul_zero]
  | @cap m' X j hX hj ih =>
    by_cases h : m' + 2 < n
    · rw [mul_assoc, ih h, mul_zero]
    · have hp := hX.parity
      obtain rfl : n = m' + 2 := by omega
      obtain ⟨ε, hε, -⟩ := proj_absorb q hd hX.mem_CSub
      rw [mul_assoc, hε, mul_smul_comm, cap_mul_proj_zero q hδ hd le_rfl (by omega), smul_zero]

/-- The from-the-right step behind `IsTLWord.jwAt_mul_eq_zero`: a word `L` into `k` strands that the projector `p_k`
kills whenever it raises the number of strands keeps this property after composing with any word on its right. -/
theorem IsTLWord.jwAt_mul_mul_eq_zero {q : kˣ} (hδ : loopVal q ≠ 0) {k' : ℕ}
    (hd : ∀ t, t < k' → chebD (loopVal q) t ≠ 0) {n m : ℕ} {Y : Module.End k (ModelSpace k)} (hY : IsTLWord q n m Y) :
    ∀ L : Module.End k (ModelSpace k), IsTLWord q m k' L → (m < k' → jwAt q 0 k' * L = 0) →
      n < k' → jwAt q 0 k' * (L * Y) = 0 := by
  induction hY with
  | one => intro L _ hP h; rw [mul_one]; exact hP h
  | @csub m X Z hX hZ ih =>
    intro L hL hP h
    rw [← mul_assoc]
    refine ih (L * Z) (hL.mul (isTLWord_of_mem hZ)) (fun hm => ?_) h
    rw [← mul_assoc, hP hm, zero_mul]
  | @cup m X j hX hj ih =>
    intro L hL hP h
    rw [← mul_assoc]
    refine ih (L * cupOp q j) (hL.mul (isTLWord_cupOp q hj)) (fun hm => ?_) h
    by_cases hm2 : m + 2 < k'
    · rw [← mul_assoc, hP hm2, zero_mul]
    · have hp := hL.parity
      obtain rfl : k' = m + 2 := by omega
      obtain ⟨ε, -, hε⟩ := proj_absorb q hd hL.mem_CSub
      rw [← mul_assoc, hε, smul_mul_assoc, proj_mul_cup_zero q hδ hd le_rfl (by omega), smul_zero]
  | @cap m X j hX hj ih =>
    intro L hL hP h
    rw [← mul_assoc]
    refine ih (L * capOp q j) (hL.mul (isTLWord_capOp q hj)) (fun hm => ?_) h
    rw [← mul_assoc, hP (by omega), zero_mul]

/-- **A word that raises the number of strands is killed by the projector on its target.** -/
theorem IsTLWord.jwAt_mul_eq_zero {q : kˣ} (hδ : loopVal q ≠ 0) {n m : ℕ} {Y : Module.End k (ModelSpace k)}
    (hY : IsTLWord q n m Y) (hd : ∀ t, t < m → chebD (loopVal q) t ≠ 0) (hnm : n < m) : jwAt q 0 m * Y = 0 := by
  have := hY.jwAt_mul_mul_eq_zero hδ hd 1 (IsTLWord.one m) (fun h => absurd h (lt_irrefl m)) hnm
  rwa [one_mul] at this

end Lightlike.TemperleyLieb
