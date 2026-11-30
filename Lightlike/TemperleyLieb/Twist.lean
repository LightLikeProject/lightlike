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
the induction in the second block), and the step itself (`twist_step`): a strand crossing the `m`-block of
`V(b, m; i)` gives `V(b + 1, m; i)` times `a^{m-i} a^{-i}`, the ratio `λ^{m, b+1}/λ^{m, b}` of the twist eigenvalues; by induction (`twist_of_base`) the bundle crossing acts
on every `V(m, i + n; i)` by a scalar once it does on `V(m, i; i)`.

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

/-- `T(t + 2i, n)` beyond a nested cup moves past it. -/
theorem strandT_nestCup_far (a : kˣ) {l t : ℕ} (h : l ≤ t) (n : ℕ) :
    ∀ i, strandT (a : k) (eA a) (t + 2 * i) n * nestCup (a ^ 2) l i = nestCup (a ^ 2) l i * strandT (a : k) (eA a) t n
  | 0 => by simp [nestCup]
  | i + 1 => by
    simp only [nestCup]
    rw [show t + 2 * (i + 1) = t + 2 * i + 2 by ring, ← mul_assoc, strandT_cup_far a (show l + i ≤ t + 2 * i by omega),
      mul_assoc, strandT_nestCup_far a h n i, ← mul_assoc]

/-- An element killed on the right by the generators `l, …, l + i - 1` absorbs `W(l, i)` as `a^{-i}`. -/
theorem mul_invChainR_of_kill (a : kˣ) {P : Module.End k (ModelSpace k)} (l : ℕ) :
    ∀ i, (∀ j, l ≤ j → j < l + i → P * eA a j = 0) → P * invChainR a l i = (a : k)⁻¹ ^ i • P
  | 0, _ => by simp [invChainR]
  | i + 1, h => by
    simp only [invChainR]
    rw [← mul_assoc, mul_crossInv_of_kill (h (l + i) (by omega) (by omega)), smul_mul_assoc,
      mul_invChainR_of_kill a l i fun j h1 h2 => h j h1 (by omega), smul_smul, pow_succ, mul_comm]

/-- **The step of the twist in the second block**: a strand crossing the `m`-block of `V(b, m; i)` (extended by one
strand) gives `V(b + 1, m; i)` times `a^{m-i} a^{-i}`, between the projectors of the new vertex. -/
theorem twist_step (a : kˣ) {b m i : ℕ} (hib : i ≤ b) (him : i ≤ m)
    (hd : ∀ j, j < b + m + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) 0 (b + 1) * jwAt (a ^ 2) (b + 1) m * strandT (a : k) (eA a) b m * Vop (a ^ 2) b m i *
        jwAt (a ^ 2) 0 (b + m - 2 * i + 1) =
      ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) • Vop (a ^ 2) (b + 1) m i := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  have hTL := isTL_eA a
  set c := b + m - 2 * i with hc
  have pJ : ∀ s n, s + n ≤ b + m + 1 →
      JwProps (loopVal (a ^ 2)) (fun j => (modelE (a ^ 2) (j + s) : Module.End k (ModelSpace k))) n :=
    fun s n hsn => jwProps_of_le (isTL_shift (k := k) (a ^ 2) s) n (fun j hj => hd j (by omega)) n le_rfl
  -- the crossing passes the projector of the first block (far) and moves that of the second
  have hT3 : strandT (a : k) (eA a) b m * jwAt (a ^ 2) 0 b = jwAt (a ^ 2) 0 b * strandT (a : k) (eA a) b m := by
    unfold jwAt
    refine jw_intertwine _ _ _ _ b fun j hj => ?_
    simpa [eA] using strandT_e_far_left hTL b (j := j) (by omega) m
  have hT4 : strandT (a : k) (eA a) b m * jwAt (a ^ 2) b m = jwAt (a ^ 2) (b + 1) m * strandT (a : k) (eA a) b m := by
    have := bundleX_jw_left ha hTL (loopVal (a ^ 2)) b m 1
    simpa [bundleX, jwAt, eA] using this
  have h13 : jwAt (a ^ 2) 0 (b + 1) * jwAt (a ^ 2) 0 b = jwAt (a ^ 2) 0 (b + 1) := (pJ 0 (b + 1) (by omega)).absR b (by omega)
  have h22 : jwAt (a ^ 2) (b + 1) m * jwAt (a ^ 2) (b + 1) m = jwAt (a ^ 2) (b + 1) m :=
    (pJ (b + 1) m (by omega)).absR m le_rfl
  have h23 : jwAt (a ^ 2) (b + 1) m * jwAt (a ^ 2) 0 b = jwAt (a ^ 2) 0 b * jwAt (a ^ 2) (b + 1) m :=
    (jwAt_comm_far (a ^ 2) (by omega)).symm
  have h56 : jwAt (a ^ 2) 0 c * jwAt (a ^ 2) 0 (c + 1) = jwAt (a ^ 2) 0 (c + 1) :=
    (pJ 0 (c + 1) (by omega)).absL c (by omega)
  -- the crossing through the nested cup
  have hN : strandT (a : k) (eA a) b m * nestCup (a ^ 2) (b - i) i =
      invChainR a (b - i) i * nestCup (a ^ 2) (b - i + 1) i * strandT (a : k) (eA a) (b - i) (m - i) := by
    obtain ⟨l, rfl⟩ : ∃ l, b = l + i := ⟨b - i, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = i + n := ⟨m - i, by omega⟩
    rw [show l + i - i = l by omega, show i + n - i = n by omega, strandT_add, mul_assoc,
      show l + i + i = l + 2 * i by ring, strandT_nestCup_far a le_rfl n i, ← mul_assoc, strandT_nestCup_right]
  -- the crossings left on the projector of the channel
  have hK : strandT (a : k) (eA a) (b - i) (m - i) * jwAt (a ^ 2) 0 (c + 1) = (a : k) ^ (m - i) • jwAt (a ^ 2) 0 (c + 1) := by
    refine strandT_mul_of_kill (b - i) (m - i) fun j h1 h2 => ?_
    simpa [eA, jwAt] using (pJ 0 (c + 1) (by omega)).killL j (by omega)
  -- the inverse crossings absorbed by the projector of the new first block
  have hW : jwAt (a ^ 2) 0 (b + 1) * invChainR a (b - i) i = (a : k)⁻¹ ^ i • jwAt (a ^ 2) 0 (b + 1) := by
    refine mul_invChainR_of_kill a (b - i) i fun j h1 h2 => ?_
    simpa [eA, jwAt] using (pJ 0 (b + 1) (by omega)).killR j (by omega)
  -- `W` commutes with the projector of the second block
  have hWc : ∀ j, b + 1 ≤ j → invChainR a (b - i) i * eA a j = eA a j * invChainR a (b - i) i := by
    intro j hj
    have key : ∀ n, b - i + n ≤ b → invChainR a (b - i) n * eA a j = eA a j * invChainR a (b - i) n := by
      intro n
      induction n with
      | zero => intro _; simp [invChainR]
      | succ n ih =>
        intro hn
        simp only [invChainR]
        have hc : crossInv (a : k) (eA a) (b - i + n) * eA a j = eA a j * crossInv (a : k) (eA a) (b - i + n) := by
          unfold crossInv
          rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
            hTL.comm _ _ (by omega)]
        rw [mul_assoc, ih (by omega), ← mul_assoc, hc, mul_assoc]
    exact key i (by omega)
  have hW2 : invChainR a (b - i) i * jwAt (a ^ 2) (b + 1) m = jwAt (a ^ 2) (b + 1) m * invChainR a (b - i) i := by
    unfold jwAt
    exact jw_intertwine _ _ _ _ m fun j hj => by simpa [eA] using hWc (j + (b + 1)) (by omega)
  -- right-associated forms
  have r3 : ∀ X, strandT (a : k) (eA a) b m * (jwAt (a ^ 2) 0 b * X) =
      jwAt (a ^ 2) 0 b * (strandT (a : k) (eA a) b m * X) := fun X => by rw [← mul_assoc, hT3, mul_assoc]
  have r4 : ∀ X, strandT (a : k) (eA a) b m * (jwAt (a ^ 2) b m * X) =
      jwAt (a ^ 2) (b + 1) m * (strandT (a : k) (eA a) b m * X) := fun X => by rw [← mul_assoc, hT4, mul_assoc]
  have r23 : ∀ X, jwAt (a ^ 2) (b + 1) m * (jwAt (a ^ 2) 0 b * X) = jwAt (a ^ 2) 0 b * (jwAt (a ^ 2) (b + 1) m * X) :=
    fun X => by rw [← mul_assoc, h23, mul_assoc]
  have r13 : ∀ X, jwAt (a ^ 2) 0 (b + 1) * (jwAt (a ^ 2) 0 b * X) = jwAt (a ^ 2) 0 (b + 1) * X :=
    fun X => by rw [← mul_assoc, h13]
  have r22 : ∀ X, jwAt (a ^ 2) (b + 1) m * (jwAt (a ^ 2) (b + 1) m * X) = jwAt (a ^ 2) (b + 1) m * X :=
    fun X => by rw [← mul_assoc, h22]
  have rN : ∀ X, strandT (a : k) (eA a) b m * (nestCup (a ^ 2) (b - i) i * X) =
      invChainR a (b - i) i * (nestCup (a ^ 2) (b - i + 1) i * (strandT (a : k) (eA a) (b - i) (m - i) * X)) :=
    fun X => by rw [← mul_assoc, hN]; simp only [mul_assoc]
  have rW2 : ∀ X, jwAt (a ^ 2) (b + 1) m * (invChainR a (b - i) i * X) =
      invChainR a (b - i) i * (jwAt (a ^ 2) (b + 1) m * X) := fun X => by rw [← mul_assoc, ← hW2, mul_assoc]
  have rW : ∀ X, jwAt (a ^ 2) 0 (b + 1) * (invChainR a (b - i) i * X) =
      (a : k)⁻¹ ^ i • (jwAt (a ^ 2) 0 (b + 1) * X) := fun X => by rw [← mul_assoc, hW, smul_mul_assoc]
  unfold Vop Qab
  rw [show b + 1 - i = b - i + 1 by omega, show b + 1 + m - 2 * i = c + 1 by omega]
  simp only [mul_assoc]
  rw [r3, r23, r13, r4, r22, rN, h56, hK, rW2, rW]
  simp only [mul_smul_comm, smul_smul]
  congr 1
  ring

/-- A vertex with one more strand in the second block, from the vertex before (the extra strand is not a cup leg). -/
theorem Vop_succ_right (a : kˣ) {m b i : ℕ} (hib : i ≤ b) (him : i ≤ m)
    (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0) :
    Vop (a ^ 2) m (b + 1) i =
      jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m (b + 1) * Vop (a ^ 2) m b i * jwAt (a ^ 2) 0 (m + b - 2 * i + 1) := by
  have pJ : ∀ s n, JwProps (loopVal (a ^ 2)) (fun j => (modelE (a ^ 2) (j + s) : Module.End k (ModelSpace k))) n :=
    fun s n => jwProps_of_le (isTL_shift (k := k) (a ^ 2) s) n (fun j _ => hd j) n le_rfl
  have h11 : jwAt (a ^ 2) 0 m * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m := (pJ 0 m).absR m le_rfl
  have h22 : jwAt (a ^ 2) m (b + 1) * jwAt (a ^ 2) m b = jwAt (a ^ 2) m (b + 1) := (pJ m (b + 1)).absR b (by omega)
  have h21 : jwAt (a ^ 2) m (b + 1) * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m (b + 1) :=
    (jwAt_comm_far (a ^ 2) (by omega)).symm
  have h33 : jwAt (a ^ 2) 0 (m + b - 2 * i) * jwAt (a ^ 2) 0 (m + b - 2 * i + 1) = jwAt (a ^ 2) 0 (m + b - 2 * i + 1) :=
    (pJ 0 _).absL _ (by omega)
  unfold Vop Qab
  rw [show m + (b + 1) - 2 * i = m + b - 2 * i + 1 by omega]
  simp only [mul_assoc]
  rw [← mul_assoc (jwAt (a ^ 2) m (b + 1)) (jwAt (a ^ 2) 0 m), h21, mul_assoc, ← mul_assoc (jwAt (a ^ 2) 0 m)
    (jwAt (a ^ 2) 0 m), h11, ← mul_assoc (jwAt (a ^ 2) m (b + 1)) (jwAt (a ^ 2) m b), h22, h33]

/-- **The twist eigenvalue from its base case**: if the bundle crossing of the `i`-block over the `m`-block acts on
`V(m, i; i)` by `λ₀`, it acts on `V(m, i + n; i)` by `λ₀ (a^{m-i} a^{-i})ⁿ`. -/
theorem twist_of_base (a : kˣ) {m i : ℕ} (him : i ≤ m) (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0) (lam : k)
    (hbase : bundleX (a : k) (eA a) 0 m i * Vop (a ^ 2) m i i = lam • Vop (a ^ 2) i m i) :
    ∀ n, bundleX (a : k) (eA a) 0 m (i + n) * Vop (a ^ 2) m (i + n) i =
      (lam * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ n) • Vop (a ^ 2) (i + n) m i
  | 0 => by simpa using hbase
  | n + 1 => by
    have ha : (a : k) ≠ 0 := a.ne_zero
    have hTL := isTL_eA a
    set b := i + n with hb
    have ih := twist_of_base a him hd lam hbase n
    rw [show i + (n + 1) = b + 1 by omega, Vop_succ_right a (show i ≤ b by omega) him hd]
    have hL : bundleX (a : k) (eA a) 0 m (b + 1) * jwAt (a ^ 2) 0 m =
        jwAt (a ^ 2) (b + 1) m * bundleX (a : k) (eA a) 0 m (b + 1) := by
      have := bundleX_jw_left ha hTL (loopVal (a ^ 2)) 0 m (b + 1)
      simpa [jwAt, eA] using this
    have hR : bundleX (a : k) (eA a) 0 m (b + 1) * jwAt (a ^ 2) m (b + 1) =
        jwAt (a ^ 2) 0 (b + 1) * bundleX (a : k) (eA a) 0 m (b + 1) := by
      have := bundleX_jw_right ha hTL (loopVal (a ^ 2)) 0 m (b + 1)
      simpa [jwAt, eA] using this
    have hc : jwAt (a ^ 2) (b + 1) m * jwAt (a ^ 2) 0 (b + 1) = jwAt (a ^ 2) 0 (b + 1) * jwAt (a ^ 2) (b + 1) m :=
      (jwAt_comm_far (a ^ 2) (by omega)).symm
    have hstep := twist_step a (show i ≤ b by omega) him (fun j _ => hd j)
    have hX : bundleX (a : k) (eA a) 0 m (b + 1) = strandT (a : k) (eA a) b m * bundleX (a : k) (eA a) 0 m b := by
      simp [bundleX]
    calc bundleX (a : k) (eA a) 0 m (b + 1) *
          (jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m (b + 1) * Vop (a ^ 2) m b i * jwAt (a ^ 2) 0 (m + b - 2 * i + 1))
        = jwAt (a ^ 2) 0 (b + 1) * jwAt (a ^ 2) (b + 1) m * strandT (a : k) (eA a) b m *
            (bundleX (a : k) (eA a) 0 m b * Vop (a ^ 2) m b i) * jwAt (a ^ 2) 0 (b + m - 2 * i + 1) := by
          rw [show m + b - 2 * i + 1 = b + m - 2 * i + 1 by omega, ← mul_assoc, ← mul_assoc, ← mul_assoc, hL,
            mul_assoc (jwAt _ _ _), hR, ← mul_assoc, hc, hX]
          simp only [mul_assoc]
      _ = (lam * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ (n + 1)) • Vop (a ^ 2) (b + 1) m i := by
          rw [ih, mul_smul_comm, smul_mul_assoc, hstep, smul_smul]
          congr 1
          ring

end Lightlike.TemperleyLieb
