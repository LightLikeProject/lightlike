import Mathlib
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.RecouplingKL
import Lightlike.TemperleyLieb.ChannelFusion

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
on every `V(m, i + n; i)` by a scalar once it does on `V(m, i; i)`. The base case (`twist_base`, by
`twist_base_step`: the outer cup peeled, the kink and two chains of inverse crossings absorbed by the projectors)
gives **the twist eigenvalue of every vertex** (`twist_Vop`): `(-a^{-(m+2)})^i (a^{m-i} a^{-i})ⁿ` on `V(m, i + n; i)`,
which is `(-1)^i a^{(c(c+2) - m(m+2) - b(b+2))/2}`, `b = i + n`, `c = m + b - 2i`.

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
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    Vop (a ^ 2) m (b + 1) i =
      jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m (b + 1) * Vop (a ^ 2) m b i * jwAt (a ^ 2) 0 (m + b - 2 * i + 1) := by
  have pJ : ∀ s n, s + n ≤ m + b + 1 →
      JwProps (loopVal (a ^ 2)) (fun j => (modelE (a ^ 2) (j + s) : Module.End k (ModelSpace k))) n :=
    fun s n hsn => jwProps_of_le (isTL_shift (k := k) (a ^ 2) s) n (fun j hj => hd j (by omega)) n le_rfl
  have h11 : jwAt (a ^ 2) 0 m * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m := (pJ 0 m (by omega)).absR m le_rfl
  have h22 : jwAt (a ^ 2) m (b + 1) * jwAt (a ^ 2) m b = jwAt (a ^ 2) m (b + 1) := (pJ m (b + 1) (by omega)).absR b (by omega)
  have h21 : jwAt (a ^ 2) m (b + 1) * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m (b + 1) :=
    (jwAt_comm_far (a ^ 2) (by omega)).symm
  have h33 : jwAt (a ^ 2) 0 (m + b - 2 * i) * jwAt (a ^ 2) 0 (m + b - 2 * i + 1) = jwAt (a ^ 2) 0 (m + b - 2 * i + 1) :=
    (pJ 0 _ (by omega)).absL _ (by omega)
  unfold Vop Qab
  rw [show m + (b + 1) - 2 * i = m + b - 2 * i + 1 by omega]
  simp only [mul_assoc]
  rw [← mul_assoc (jwAt (a ^ 2) m (b + 1)) (jwAt (a ^ 2) 0 m), h21, mul_assoc, ← mul_assoc (jwAt (a ^ 2) 0 m)
    (jwAt (a ^ 2) 0 m), h11, ← mul_assoc (jwAt (a ^ 2) m (b + 1)) (jwAt (a ^ 2) m b), h22, h33]

/-- **The twist eigenvalue from its base case**: if the bundle crossing of the `i`-block over the `m`-block acts on
`V(m, i; i)` by `λ₀`, it acts on `V(m, i + n; i)` by `λ₀ (a^{m-i} a^{-i})ⁿ`. -/
theorem twist_of_base (a : kˣ) {m i : ℕ} (him : i ≤ m) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (lam : k)
    (hbase : bundleX (a : k) (eA a) 0 m i * Vop (a ^ 2) m i i = lam • Vop (a ^ 2) i m i) :
    ∀ n, m + i + n + 2 ≤ N → bundleX (a : k) (eA a) 0 m (i + n) * Vop (a ^ 2) m (i + n) i =
      (lam * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ n) • Vop (a ^ 2) (i + n) m i
  | 0, _ => by simpa using hbase
  | n + 1, hN => by
    have ha : (a : k) ≠ 0 := a.ne_zero
    have hTL := isTL_eA a
    set b := i + n with hb
    have ih := twist_of_base a him hd lam hbase n (by omega)
    rw [show i + (n + 1) = b + 1 by omega, Vop_succ_right a (show i ≤ b by omega) him hd (by omega)]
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
    have hstep := twist_step a (show i ≤ b by omega) him (fun j hj => hd j (by omega))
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

/-- A generator before a nested cup commutes with it. -/
theorem e_nestCup_near (q : kˣ) {j l : ℕ} (h : j + 2 ≤ l) :
    ∀ i, (modelE q j : Module.End k (ModelSpace k)) * nestCup q l i = nestCup q l i * modelE q j
  | 0 => by simp [nestCup]
  | i + 1 => by
    simp only [nestCup]
    rw [← mul_assoc, e_mul_cup_near q (show j + 2 ≤ l + i by omega), mul_assoc, e_nestCup_near q h i, mul_assoc]

/-- A nested cup shifts the generators beyond it by `2i`: `N(l, i) e_j = e_{j+2i} N(l, i)` for `l ≤ j`. -/
theorem nestCup_e_far (q : kˣ) {j l : ℕ} (h : l ≤ j) :
    ∀ i, nestCup q l i * (modelE q j : Module.End k (ModelSpace k)) = modelE q (j + 2 * i) * nestCup q l i
  | 0 => by simp [nestCup]
  | i + 1 => by
    simp only [nestCup]
    rw [mul_assoc, nestCup_e_far q h i, ← mul_assoc, ← e_mul_cup_far q (show l + i ≤ j + 2 * i by omega),
      show j + 2 * i + 2 = j + 2 * (i + 1) by ring, mul_assoc]

/-- The channel projector commutes with the nested cup at the junction after it. -/
theorem jwAt_nestCup_comm (q : kˣ) (c i : ℕ) :
    jwAt q 0 c * nestCup q c i = nestCup q c i * (jwAt q 0 c : Module.End k (ModelSpace k)) := by
  unfold jwAt
  exact (jw_intertwine _ _ _ _ c fun j hj => (e_nestCup_near q (show j + 0 + 2 ≤ c by omega) i).symm).symm

/-- A nested cup moves a projector beyond it by `2i`. -/
theorem nestCup_jwAt_far (q : kˣ) {l s : ℕ} (h : l ≤ s) (n i : ℕ) :
    nestCup q l i * jwAt q s n = jwAt q (s + 2 * i) n * (nestCup q l i : Module.End k (ModelSpace k)) := by
  unfold jwAt
  exact jw_intertwine _ _ _ _ n fun j hj => by
    rw [nestCup_e_far q (show l ≤ j + s by omega), show j + s + 2 * i = j + (s + 2 * i) by ring]

lemma ra {M : Type*} [Monoid M] {A B C D : M} (h : A * B = C * D) (X : M) : A * (B * X) = C * (D * X) := by
  rw [← mul_assoc, h, mul_assoc]

lemma ras {M : Type*} [Monoid M] {R : Type*} [Monoid R] [MulAction R M] [IsScalarTower R M M] {A B C : M} {c : R}
    (h : A * B = c • C) (X : M) : A * (B * X) = c • (C * X) := by
  rw [← mul_assoc, h, smul_mul_assoc]

lemma raI {M : Type*} [Monoid M] {A B : M} (h : A * B = A) (X : M) : A * (B * X) = A * X := by
  rw [← mul_assoc, h]

/-- **The step of the base case of the twist** (all of the second block are cup legs): if the bundle crossing acts on
`V(m, i; i)` by `λ`, it acts on `V(m, i+1; i+1)` by `-a^{-(m+2)} λ` (`m = i + n + 1`). -/
theorem twist_base_step (a : kˣ) (i n : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : 2 * i + n + 3 ≤ N) (lam : k)
    (ih : bundleX (a : k) (eA a) 0 (i + n + 1) i * Vop (a ^ 2) (i + n + 1) i i =
      lam • Vop (a ^ 2) i (i + n + 1) i) :
    bundleX (a : k) (eA a) 0 (i + n + 1) (i + 1) * Vop (a ^ 2) (i + n + 1) (i + 1) (i + 1) =
      (-((a : k)⁻¹ ^ (i + n + 3)) * lam) • Vop (a ^ 2) (i + 1) (i + n + 1) (i + 1) := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  have hTL := isTL_eA a
  set m := i + n + 1 with hm
  set q := a ^ 2
  set P : ℕ → ℕ → Module.End k (ModelSpace k) := fun s n => jwAt q s n with hP
  have pJ : ∀ s n, s + n ≤ m + i + 1 →
      JwProps (loopVal q) (fun j => (modelE q (j + s) : Module.End k (ModelSpace k))) n :=
    fun s n hsn => jwProps_of_le (isTL_shift (k := k) q s) n (fun j hj => hd j (by omega)) n le_rfl
  -- the vertex with the outer cup peeled
  have hV : Vop q m (i + 1) (i + 1) = P 0 m * P m (i + 1) * Vop q m i i * cupOp q n * P 0 n := by
    unfold Vop Qab
    rw [show m - (i + 1) = n by omega, show m + (i + 1) - 2 * (i + 1) = n by omega, show m - i = n + 1 by omega,
      show m + i - 2 * i = n + 1 by omega, nestCup_succ_left]
    have e1 : P m (i + 1) * P 0 m = P 0 m * P m (i + 1) := (jwAt_comm_far q (by omega)).symm
    have e2 : P 0 m * P 0 m = P 0 m := (pJ 0 m (by omega)).absR m le_rfl
    have e3 : P m (i + 1) * P m i = P m (i + 1) := (pJ m (i + 1) (by omega)).absR i (by omega)
    have e4 : nestCup q (n + 1) i * P 0 (n + 1) = P 0 (n + 1) * nestCup q (n + 1) i := (jwAt_nestCup_comm q (n + 1) i).symm
    have e5 : P 0 m * P 0 (n + 1) = P 0 m := (pJ 0 m (by omega)).absR (n + 1) (by omega)
    simp only [hP] at e1 e2 e3 e4 e5 ⊢
    simp only [mul_assoc]
    rw [← mul_assoc (jwAt q m (i + 1)) (jwAt q 0 m), e1, mul_assoc, ← mul_assoc (jwAt q 0 m) (jwAt q 0 m), e2,
      ← mul_assoc (jwAt q m (i + 1)) (jwAt q m i), e3]
    have e6 : jwAt q m (i + 1) * jwAt q 0 (n + 1) = jwAt q 0 (n + 1) * jwAt q m (i + 1) :=
      (jwAt_comm_far q (show 0 + (n + 1) ≤ m by omega)).symm
    rw [← mul_assoc (nestCup q (n + 1) i) (jwAt q 0 (n + 1)), e4, mul_assoc (jwAt q 0 (n + 1)),
      ← mul_assoc (jwAt q m (i + 1)) (jwAt q 0 (n + 1)), e6, mul_assoc (jwAt q 0 (n + 1)),
      ← mul_assoc (jwAt q 0 m) (jwAt q 0 (n + 1)), e5]
  -- projectors pass the bundle; the induction hypothesis
  have hL : bundleX (a : k) (eA a) 0 m (i + 1) * P 0 m = P (i + 1) m * bundleX (a : k) (eA a) 0 m (i + 1) := by
    have := bundleX_jw_left ha hTL (loopVal q) 0 m (i + 1); simpa [hP, jwAt, eA] using this
  have hR : bundleX (a : k) (eA a) 0 m (i + 1) * P m (i + 1) = P 0 (i + 1) * bundleX (a : k) (eA a) 0 m (i + 1) := by
    have := bundleX_jw_right ha hTL (loopVal q) 0 m (i + 1); simpa [hP, jwAt, eA] using this
  have hX : bundleX (a : k) (eA a) 0 m (i + 1) = strandT (a : k) (eA a) i m * bundleX (a : k) (eA a) 0 m i := by
    simp [bundleX]
  -- the strand crossing through `V(i, m; i)`
  have t0 : strandT (a : k) (eA a) i m * P 0 i = P 0 i * strandT (a : k) (eA a) i m := by
    simp only [hP]; unfold jwAt
    refine jw_intertwine _ _ _ _ i fun j hj => ?_
    simpa [eA] using strandT_e_far_left hTL i (j := j) (by omega) m
  have t1 : strandT (a : k) (eA a) i m * P i m = P (i + 1) m * strandT (a : k) (eA a) i m := by
    have := bundleX_jw_left ha hTL (loopVal q) i m 1; simpa [hP, bundleX, jwAt, eA] using this
  have t2 : strandT (a : k) (eA a) i m * nestCup q 0 i =
      invChainR a 0 i * nestCup q 1 i * strandT (a : k) (eA a) 0 (n + 1) := by
    rw [show m = i + (n + 1) by omega, strandT_add, mul_assoc, show i + i = 0 + 2 * i by ring,
      strandT_nestCup_far a le_rfl (n + 1) i, ← mul_assoc]
    rw [show strandT (a : k) (eA a) i i * nestCup q 0 i = invChainR a 0 i * nestCup q 1 i by
      simpa using strandT_nestCup_right a 0 i]
  have t3 : strandT (a : k) (eA a) 0 (n + 1) * P 0 (n + 1) = P 1 (n + 1) * strandT (a : k) (eA a) 0 (n + 1) := by
    have := bundleX_jw_left ha hTL (loopVal q) 0 (n + 1) 1; simpa [hP, bundleX, jwAt, eA] using this
  have t4 : strandT (a : k) (eA a) 0 (n + 1) * cupOp q n = (-(a : k)⁻¹ ^ 3) • (invChain a n * cupOp q 0) := by
    simp only [strandT]
    rw [mul_assoc, show 0 + n = n by omega, crossA_cup_self, mul_smul_comm, strandT_cup_self]
  have t5 : P 1 (n + 1) * invChain a n = (a : k)⁻¹ ^ n • P 1 (n + 1) := by
    refine mul_invChain_of_kill a n fun j h1 h2 => ?_
    have := (pJ 1 (n + 1) (by omega)).killR (j - 1) (by omega)
    simpa [hP, eA, jwAt, show j - 1 + 1 = j by omega] using this
  -- the projectors of the new vertex
  have u1 : P (i + 1) m * P 0 (i + 1) = P 0 (i + 1) * P (i + 1) m := (jwAt_comm_far q (by omega)).symm
  have u2 : P 0 (i + 1) * P 0 i = P 0 (i + 1) := (pJ 0 (i + 1) (by omega)).absR i (by omega)
  have u3 : P (i + 1) m * P (i + 1) m = P (i + 1) m := (pJ (i + 1) m (by omega)).absR m le_rfl
  have u4 : P (i + 1) m * invChainR a 0 i = invChainR a 0 i * P (i + 1) m := by
    simp only [hP]; unfold jwAt
    refine (jw_intertwine _ _ _ _ m fun j hj => ?_).symm
    have key : ∀ t, t ≤ i → invChainR a 0 t * eA a (j + (i + 1)) = eA a (j + (i + 1)) * invChainR a 0 t := by
      intro t
      induction t with
      | zero => intro _; simp [invChainR]
      | succ t ih' =>
        intro ht
        simp only [invChainR]
        have hc : crossInv (a : k) (eA a) (0 + t) * eA a (j + (i + 1)) =
            eA a (j + (i + 1)) * crossInv (a : k) (eA a) (0 + t) := by
          unfold crossInv
          rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
            hTL.comm _ _ (by omega)]
        rw [mul_assoc, ih' (by omega), ← mul_assoc, hc, mul_assoc]
    simpa [eA] using key i le_rfl
  have u5 : P 0 (i + 1) * invChainR a 0 i = (a : k)⁻¹ ^ i • P 0 (i + 1) := by
    refine mul_invChainR_of_kill a 0 i fun j h1 h2 => ?_
    simpa [hP, eA, jwAt] using (pJ 0 (i + 1) (by omega)).killR j (by omega)
  have u6 : nestCup q 1 i * P 1 (n + 1) = P (1 + 2 * i) (n + 1) * nestCup q 1 i := nestCup_jwAt_far q le_rfl (n + 1) i
  have u7 : P (i + 1) m * P (1 + 2 * i) (n + 1) = P (i + 1) m := by
    have := jwAt_absorb_suffix_all_right (k := k) q (i + 1) i (n + 1) (fun j hj => hd j (by omega))
    simpa [hP, show n + 1 + i = m by omega, show i + 1 + i = 1 + 2 * i by ring] using this
  rw [hV]
  simp only [mul_assoc]
  rw [ra hL, ra hR, hX]
  simp only [mul_assoc]
  rw [ras ih]
  unfold Vop Qab
  rw [show i - i = 0 by omega, show i + m - 2 * i = n + 1 by omega, show i + 1 - (i + 1) = 0 by omega,
    show i + 1 + m - 2 * (i + 1) = n by omega, nestCup_succ_left]
  simp only [hP, zero_add, mul_assoc, mul_smul_comm]
  simp only [hP] at t0 t1 t2 t3 t4 t5 u1 u2 u3 u4 u5 u6 u7
  have t2' : ∀ X, strandT (a : k) (eA a) i m * (nestCup q 0 i * X) =
      invChainR a 0 i * (nestCup q 1 i * (strandT (a : k) (eA a) 0 (n + 1) * X)) := fun X => by
    rw [← mul_assoc, t2]; simp only [mul_assoc]
  rw [ra t0, ra t1, t2', ra t3, ras t4]
  simp only [mul_assoc, mul_smul_comm]
  rw [ras t5]
  simp only [mul_assoc, mul_smul_comm]
  rw [ra u6, raI u2, ra u4, ras u5]
  simp only [mul_assoc, mul_smul_comm]
  rw [raI u7, ra u1, raI u3]
  simp only [smul_smul]
  congr 1
  ring

/-- **The twist on a vertex whose second block is all cup legs**: `X(0; m, i) V(m, i; i) = (-a^{-(m+2)})^i V(i, m; i)`. -/
theorem twist_base (a : kˣ) (m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) :
    ∀ i, i ≤ m → m + i + 2 ≤ N → bundleX (a : k) (eA a) 0 m i * Vop (a ^ 2) m i i =
      (-((a : k)⁻¹ ^ (m + 2))) ^ i • Vop (a ^ 2) i m i
  | 0, _, hN => by
    have h := (jwProps_of_le (isTL_shift (k := k) (a ^ 2) 0) m (fun j hj => hd j (by omega)) m le_rfl).absR m le_rfl
    have j0 : ∀ s, (jwAt (a ^ 2) s 0 : Module.End k (ModelSpace k)) = 1 := fun s => rfl
    simp only [bundleX, Vop, Qab, nestCup, j0, one_mul, mul_one, pow_zero, one_smul, Nat.sub_zero, Nat.mul_zero,
      add_zero, zero_add]
  | i + 1, hi, hN => by
    obtain ⟨n, rfl⟩ : ∃ n, m = i + n + 1 := ⟨m - i - 1, by omega⟩
    have ih := twist_base a (i + n + 1) hd i (by omega) (by omega)
    rw [twist_base_step a i n hd (by omega) _ ih]
    congr 1
    ring

/-- **The twist eigenvalue of every vertex**: the bundle crossing of the second block over the first acts on
`V(m, i + n; i)` as `(-a^{-(m+2)})^i (a^{m-i} a^{-i})ⁿ` times `V(i + n, m; i)`. -/
theorem twist_Vop (a : kˣ) {m i : ℕ} (him : i ≤ m) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (n : ℕ) (hN : m + i + n + 2 ≤ N) :
    bundleX (a : k) (eA a) 0 m (i + n) * Vop (a ^ 2) m (i + n) i =
      ((-((a : k)⁻¹ ^ (m + 2))) ^ i * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ n) • Vop (a ^ 2) (i + n) m i :=
  twist_of_base a him hd _ (twist_base a m hd i him (by omega)) n hN

end Lightlike.TemperleyLieb
