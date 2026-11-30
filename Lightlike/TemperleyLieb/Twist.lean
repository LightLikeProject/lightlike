import Mathlib
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.RecouplingKL

/-!
# The twist eigenvalue of a vertex: one strand

A strand crossing the `m`-block of a vertex `V(m, 1; i)` of the Temperley–Lieb model (`q = a²`) gives the vertex with
its legs exchanged times the twist eigenvalue `λ^{m 1}_c = (-1)^{(m+1-c)/2} a^{(c(c+2) - m(m+2) - 3)/2}`:

* `strandT_Vop_zero`: `c = m + 1`, `λ = a^m` (the crossings next to the projector, `strandT_mul_of_kill`);
* `strandT_Vop_one`: `c = m - 1` (stated for `m + 1`), `λ = -a^{-(m+3)}`: the projector passes the crossing
  (`bundleX_jw_left`), the crossing on the cup is the kink `-a⁻³` (`crossA_cup_self`), the cup leg crossing the block is
  the chain of inverse crossings of the other leg (`strandT_cup_self`, `invChain`), which the projector absorbs as
  `a^{-m}` (`mul_invChain_of_kill`).

A strand crossing the right legs of a nested cup passes under its left legs (`strandT_nestCup_right`, the step of
the induction in the second block).

These are the one-strand cases of the braiding eigenvalue of the Crane–Yetter vertex (checked numerically for all
`a, b ≤ 3` in the model).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A strand crossing next to an element killed by all its generators is `aⁿ`. -/
theorem strandT_mul_of_kill {A : Type*} [Ring A] [Algebra k A] {a : k} {e : ℕ → A} {P : A} (s : ℕ) :
    ∀ n, (∀ j, s ≤ j → j < s + n → e j * P = 0) → strandT a e s n * P = a ^ n • P
  | 0, _ => by simp [strandT]
  | n + 1, h => by
    simp only [strandT]
    rw [mul_assoc, cross_mul_of_kill (h (s + n) (by omega) (by omega)), mul_smul_comm,
      strandT_mul_of_kill s n fun j h1 h2 => h j h1 (by omega), smul_smul, pow_succ, mul_comm]

/-- **The one-strand twist on the full projector**: a strand crossing the `m`-block of the vertex `V(m, 1; 0)`
(the projector on `m + 1` strands) gives `a^m`, the twist eigenvalue `λ^{m 1}_{m+1}`. -/
theorem strandT_Vop_zero (a : kˣ) (m : ℕ) (hd : ∀ j, j < m + 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    strandT (a : k) (eA a) 0 m * Vop (a ^ 2) m 1 0 = (a : k) ^ m • Vop (a ^ 2) 1 m 0 := by
  rw [Vop_zero_eq _ m 1 hd, Vop_zero_eq _ 1 m (fun j hj => hd j (by omega)), add_comm 1 m]
  refine strandT_mul_of_kill 0 m fun j _ hj => ?_
  have hP := jwProps_of_le (isTL_shift (k := k) (a ^ 2) 0) (m + 1) hd (m + 1) le_rfl
  simpa [eA, jwAt] using hP.killL j (by omega)

/-- The model family is a Temperley–Lieb family with the Kauffman-bracket loop value. -/
lemma isTL_eA (a : kˣ) : IsTL (-((a : k) ^ 2 + (a : k)⁻¹ ^ 2)) (eA a) := isTL_model_cross a 0

/-- The inverse crossings `U(n) = σ_n⁻¹ ⋯ σ_1⁻¹`. -/
noncomputable def invChain (a : kˣ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | n + 1 => crossInv (a : k) (eA a) (n + 1) * invChain a n

/-- An inverse crossing commutes with a distant crossing. -/
lemma crossInv_cross_far (a : kˣ) {i j : ℕ} (hij : i + 2 ≤ j) :
    crossInv (a : k) (eA a) j * crossA a i = crossA a i * crossInv (a : k) (eA a) j := by
  have h := isTL_eA a
  unfold crossInv crossA cross
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.comm i j hij]
  match_scalars <;> ring

/-- `T(0, n)` commutes with an inverse crossing beyond it. -/
lemma strandT_crossInv_far (a : kˣ) {j : ℕ} :
    ∀ n, n + 1 ≤ j → strandT (a : k) (eA a) 0 n * crossInv (a : k) (eA a) j =
      crossInv (a : k) (eA a) j * strandT (a : k) (eA a) 0 n
  | 0, _ => by simp [strandT]
  | n + 1, h => by
    simp only [strandT]
    rw [mul_assoc, ← crossInv_cross_far a (show 0 + n + 2 ≤ j by omega), ← mul_assoc,
      strandT_crossInv_far a n (by omega), mul_assoc]

/-- **The cup leg crossing over a block, as inverse crossings of the other leg**: `T(0, n) cup_n = U(n) cup_0`. -/
theorem strandT_cup_self (a : kˣ) :
    ∀ n, strandT (a : k) (eA a) 0 n * cupOp (a ^ 2) n = invChain a n * cupOp (a ^ 2) 0
  | 0 => by simp [strandT, invChain]
  | n + 1 => by
    simp only [strandT, invChain]
    rw [mul_assoc, show 0 + n = n by omega, crossA_cup_succ, ← mul_assoc, strandT_crossInv_far a n le_rfl, mul_assoc,
      strandT_cup_self a n, mul_assoc]

/-- An element killed on the right by the generators `1, …, n` absorbs `U(n)` as `a^{-n}`. -/
theorem mul_invChain_of_kill (a : kˣ) {P : Module.End k (ModelSpace k)} :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → P * eA a j = 0) → P * invChain a n = (a : k)⁻¹ ^ n • P
  | 0, _ => by simp [invChain]
  | n + 1, h => by
    simp only [invChain]
    rw [← mul_assoc, mul_crossInv_of_kill (h (n + 1) (by omega) le_rfl), smul_mul_assoc,
      mul_invChain_of_kill a n fun j h1 h2 => h j h1 (by omega), smul_smul, pow_succ, mul_comm]

/-- **The one-strand twist on a cup**: a strand crossing the `(m+1)`-block of the vertex `V(m+1, 1; 1)` gives
`-a^{-(m+3)}`, the twist eigenvalue `λ^{m+1, 1}_{m}`. -/
theorem strandT_Vop_one (a : kˣ) (m : ℕ) (hd : ∀ j, j < m + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    strandT (a : k) (eA a) 0 (m + 1) * Vop (a ^ 2) (m + 1) 1 1 =
      (-((a : k)⁻¹ ^ (m + 3))) • Vop (a ^ 2) 1 (m + 1) 1 := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  have hTL := isTL_eA a
  -- the projector of the block passes the strand crossing
  have h1 : strandT (a : k) (eA a) 0 (m + 1) * jwAt (a ^ 2) 0 (m + 1) =
      jwAt (a ^ 2) 1 (m + 1) * strandT (a : k) (eA a) 0 (m + 1) := by
    have := bundleX_jw_left ha hTL (loopVal (a ^ 2)) 0 (m + 1) 1
    simpa [bundleX, jwAt, eA] using this
  -- the kink and the cup leg
  have h2 : strandT (a : k) (eA a) 0 (m + 1) * cupOp (a ^ 2) m =
      (-(a : k)⁻¹ ^ 3) • (invChain a m * cupOp (a ^ 2) 0) := by
    simp only [strandT]
    rw [mul_assoc, show 0 + m = m by omega, crossA_cup_self, mul_smul_comm, strandT_cup_self]
  -- the projector on the strands `1, …, m+1` absorbs the inverse crossings
  have h3 : jwAt (a ^ 2) 1 (m + 1) * invChain a m = (a : k)⁻¹ ^ m • jwAt (a ^ 2) 1 (m + 1) := by
    refine mul_invChain_of_kill a m fun j hj1 hjm => ?_
    have hP := jwProps_of_le (isTL_shift (k := k) (a ^ 2) 1) (m + 1) (fun i hi => hd i (by omega)) (m + 1) le_rfl
    have := hP.killR (j - 1) (by omega)
    simpa [eA, jwAt, show j - 1 + 1 = j by omega] using this
  unfold Vop Qab
  simp only [nestCup, mul_one, show m + 1 - 1 = m by omega, show m + 1 + 1 - 2 * 1 = m by omega,
    show 1 + (m + 1) - 2 * 1 = m by omega, Nat.sub_self, Nat.add_zero, zero_add]
  have j1 : ∀ s, (jwAt (a ^ 2) s 1 : Module.End k (ModelSpace k)) = 1 := fun s => rfl
  rw [j1, j1, mul_one, one_mul]
  calc strandT (a : k) (eA a) 0 (m + 1) * (jwAt (a ^ 2) 0 (m + 1) * cupOp (a ^ 2) m * jwAt (a ^ 2) 0 m)
      = jwAt (a ^ 2) 1 (m + 1) * (strandT (a : k) (eA a) 0 (m + 1) * cupOp (a ^ 2) m) * jwAt (a ^ 2) 0 m := by
        rw [← mul_assoc, ← mul_assoc, h1]; simp only [mul_assoc]
    _ = (-((a : k)⁻¹ ^ (m + 3))) • (jwAt (a ^ 2) 1 (m + 1) * cupOp (a ^ 2) 0 * jwAt (a ^ 2) 0 m) := by
        rw [h2, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h3, smul_mul_assoc, smul_mul_assoc, smul_smul]
        congr 1
        ring

/-- The mirror cup-leg slide `σ_{m+1} cup_m = σ_m⁻¹ cup_{m+1}` (both are `a cup_m + a⁻¹ cup_{m+1}`). -/
theorem crossA_succ_cup (a : kˣ) (m : ℕ) :
    crossA a (m + 1) * cupOp (a ^ 2) m = crossInv (a : k) (eA a) m * cupOp (a ^ 2) (m + 1) := by
  have h1 : eA a (m + 1) * cupOp (a ^ 2) m = cupOp (a ^ 2) (m + 1) := e_mul_cup_succ _ m
  have h2 : eA a m * cupOp (a ^ 2) (m + 1) = cupOp (a ^ 2) m := e_mul_cup_pred _ m
  unfold crossA cross crossInv
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, h1, h2,
    add_comm]

/-- An inverse crossing before a cup commutes with it. -/
theorem crossInv_cup_near (a : kˣ) {m l : ℕ} (h : l + 2 ≤ m) :
    crossInv (a : k) (eA a) l * cupOp (a ^ 2) m = cupOp (a ^ 2) m * crossInv (a : k) (eA a) l := by
  unfold crossInv eA
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
    e_mul_cup_near _ h]

/-- The inverse crossings `W(l, i) = σ_{l+i-1}⁻¹ ⋯ σ_l⁻¹` (a strand moving right under `i` strands). -/
noncomputable def invChainR (a : kˣ) (l : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | i + 1 => crossInv (a : k) (eA a) (l + i) * invChainR a l i

/-- `W(l, i)` commutes with a cup beyond it. -/
theorem invChainR_cup_near (a : kˣ) (l : ℕ) {m : ℕ} :
    ∀ i, l + i + 1 ≤ m → invChainR a l i * cupOp (a ^ 2) m = cupOp (a ^ 2) m * invChainR a l i
  | 0, _ => by simp [invChainR]
  | i + 1, h => by
    simp only [invChainR]
    rw [mul_assoc, invChainR_cup_near a l i (by omega), ← mul_assoc, crossInv_cup_near a (by omega), mul_assoc]

/-- `T(s, n + 1) = σ_s T(s + 1, n)`. -/
theorem strandT_succ_left {A : Type*} [Ring A] [Algebra k A] (a : k) (e : ℕ → A) (s n : ℕ) :
    strandT a e s (n + 1) = cross a e s * strandT a e (s + 1) n := by
  rw [add_comm n 1, strandT_add]
  simp [strandT]

/-- **A strand crossing the right legs of a nested cup passes under its left legs**:
`T(l + i, i) N(l, i) = W(l, i) N(l + 1, i)`. -/
theorem strandT_nestCup_right (a : kˣ) (l : ℕ) :
    ∀ i, strandT (a : k) (eA a) (l + i) i * nestCup (a ^ 2) l i = invChainR a l i * nestCup (a ^ 2) (l + 1) i
  | 0 => by simp [strandT, invChainR, nestCup]
  | i + 1 => by
    simp only [nestCup, invChainR]
    rw [strandT_succ_left, show l + (i + 1) + 1 = l + i + 2 by omega, mul_assoc, ← mul_assoc (strandT _ _ _ i),
      strandT_cup_far a le_rfl i, mul_assoc, strandT_nestCup_right a l i, ← mul_assoc, ← mul_assoc,
      show l + (i + 1) = l + i + 1 by omega, crossA_succ_cup]
    simp only [mul_assoc]
    rw [← mul_assoc (cupOp (a ^ 2) (l + i + 1)) (invChainR a l i), ← invChainR_cup_near a l i le_rfl, mul_assoc,
      show l + i + 1 = l + 1 + i by omega]

end Lightlike.TemperleyLieb
