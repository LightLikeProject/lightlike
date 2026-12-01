import Mathlib
import Lightlike.TemperleyLieb.CrossingRotate
import Lightlike.TemperleyLieb.BraidTrees

/-!
# The inverse bundle crossing and the inverse twist

The bundle crossing of the inverse crossings `X⁻ = bundleX a⁻¹` undoes the bundle crossing:
`X⁻(s; b, m) · X(s; m, b) = 1` (`bundleX_inv_mul`): the block moved left is moved back. Hence the inverse crossing of
the two legs of a vertex is the inverse twist eigenvalue (`twist_inv_Vop_sh`):

`X⁻(s; b, m) · sh_s V(b, m; i) = λ(m, b; i)⁻¹ · sh_s V(m, b; i)`, `λ = twistEig`.

This is the closure crossing of a Möbius ladder on the fused channel.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The model generators form a Temperley–Lieb family for the inverse crossing parameter too. -/
lemma isTL_eA_inv (a : kˣ) : IsTL (-(((a : k)⁻¹) ^ 2 + ((a : k)⁻¹)⁻¹ ^ 2)) (eA a) := by
  rw [inv_inv, add_comm]; exact isTL_eA a

/-- A bundle crossing commutes with a crossing beyond its strands. -/
lemma bundleX_cross_far {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s x : ℕ) {j : ℕ} :
    ∀ m, s + x + m ≤ j → bundleX c (eA a) s x m * cross c (eA a) j = cross c (eA a) j * bundleX c (eA a) s x m
  | 0, _ => by simp [bundleX]
  | m + 1, h => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_cross_far hTL s x m (by omega), ← mul_assoc,
      strandT_cross_far hTL (s + m) x (by omega), mul_assoc]

/-- **The crossed block splits off its last strand**: `X(s; x + 1, m) = X(s; x, m) · X(s + x; 1, m)`. -/
lemma bundleX_split_last {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s x : ℕ) :
    ∀ m, bundleX c (eA a) s (x + 1) m = bundleX c (eA a) s x m * bundleX c (eA a) (s + x) 1 m
  | 0 => by simp [bundleX]
  | m + 1 => by
    simp only [bundleX]
    rw [bundleX_split_last hTL s x m]
    have hf := bundleX_cross_far hTL s x m (j := s + m + x) (by omega)
    simp only [strandT, one_mul]
    rw [show s + x + m + 0 = s + m + x by ring, mul_assoc, ← mul_assoc (cross _ _ _), ← hf]
    simp only [mul_assoc]

lemma bundleX_zero_block_gen {a : kˣ} (c : k) (s : ℕ) : ∀ n, bundleX c (eA (k := k) a) s 0 n = 1
  | 0 => by simp [bundleX]
  | n + 1 => by simp [bundleX, strandT, bundleX_zero_block_gen c s n]

/-- The inverse crossings of the block moved back past one strand undo the strand's crossings. -/
lemma bundleX_inv_one_mul_strandT (a : kˣ) (t : ℕ) : ∀ m,
    bundleX ((a : k)⁻¹) (eA a) t 1 m * strandT (a : k) (eA a) t m = 1
  | 0 => by simp [bundleX, strandT]
  | m + 1 => by
    have hinv : cross ((a : k)⁻¹) (eA a) (t + m) * cross (a : k) (eA a) (t + m) = 1 := by
      have := crossInv_mul_cross (a := (a : k)) a.ne_zero (isTL_eA a) (t + m)
      simpa [crossInv, cross, inv_inv] using this
    simp only [bundleX, strandT, one_mul]
    rw [show t + m + 0 = t + m by ring, mul_assoc, ← mul_assoc (bundleX _ _ _ _ _), bundleX_inv_one_mul_strandT a t m,
      one_mul, hinv]

/-- **The inverse bundle crossing undoes the bundle crossing**: `X⁻(s; b, m) · X(s; m, b) = 1`. -/
theorem bundleX_inv_mul (a : kˣ) (s m : ℕ) : ∀ b,
    bundleX ((a : k)⁻¹) (eA a) s b m * bundleX (a : k) (eA a) s m b = 1
  | 0 => by simp [bundleX, bundleX_zero_block_gen]
  | b + 1 => by
    rw [bundleX_split_last (isTL_eA_inv a) s b m, bundleX]
    calc bundleX ((a : k)⁻¹) (eA a) s b m * bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m *
          (strandT (a : k) (eA a) (s + b) m * bundleX (a : k) (eA a) s m b)
        = bundleX ((a : k)⁻¹) (eA a) s b m * (bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m *
            strandT (a : k) (eA a) (s + b) m) * bundleX (a : k) (eA a) s m b := by simp only [mul_assoc]
      _ = 1 := by rw [bundleX_inv_one_mul_strandT, mul_one, bundleX_inv_mul a s m b]

/-- **The inverse twist**: the inverse crossing of the two legs of a vertex,
`X⁻(s; b, m) · sh_s V(b, m; i) = λ(m, b; i)⁻¹ · sh_s V(m, b; i)`. -/
theorem twist_inv_Vop_sh (a : kˣ) (s : ℕ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    bundleX ((a : k)⁻¹) (eA a) s b m * sh s (Vop (a ^ 2) b m i) =
      (twistEig a m b i)⁻¹ • sh s (Vop (a ^ 2) m b i : Module.End k (ModelSpace k)) := by
  have hlam : twistEig a m b i ≠ 0 := by
    have ha : (a : k) ≠ 0 := a.ne_zero
    unfold twistEig
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero ha))))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))))
  have ht := twist_Vop_sh a s him hib hd hN
  have key : sh s (Vop (a ^ 2) m b i : Module.End k (ModelSpace k)) =
      twistEig a m b i • (bundleX ((a : k)⁻¹) (eA a) s b m * sh s (Vop (a ^ 2) b m i)) := by
    rw [← mul_smul_comm, ← ht, ← mul_assoc, bundleX_inv_mul, one_mul]
  rw [key, smul_smul, inv_mul_cancel₀ hlam, one_smul]

end Lightlike.TemperleyLieb
