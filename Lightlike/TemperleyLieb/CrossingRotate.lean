import Mathlib
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.RainbowCross

/-!
# A bundle crossing turned by a rainbow of cups is the inverse crossing

A strand crossing the left leg of a cup is the inverse crossing of the strand with the right leg of the cup placed on
the other side (`crossA_cup_succ`). For blocks: the block of `n` strands crossing the left legs of a rainbow of `m`
cups is the inverse crossing of that block with the right legs, the rainbow placed on its left
(`bundleX_nestCup_rotate`):

`X(s; n, m) · N(s + n, m) = X⁻(s + m; m, n) · N(s, m)`,

where `X⁻ = bundleX a⁻¹` is the bundle crossing of the inverse crossings `σ⁻¹ = a⁻¹ + a e` (`cross a⁻¹ = crossInv a`).
This is how the crossing of a closed word changes when one of its bands is turned over by a cup.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A crossing of any parameter commutes with a nest of cups beyond it. -/
lemma cross_nestCup_near (a : kˣ) (c : k) {l j : ℕ} (h : l + 2 ≤ j) : ∀ m,
    cross c (eA a) l * nestCup (a ^ 2) j m = nestCup (a ^ 2) j m * cross c (eA a) l
  | 0 => by simp [nestCup]
  | m + 1 => by
    simp only [nestCup]
    have hc : cross c (eA a) l * cupOp (a ^ 2) (j + m) = cupOp (a ^ 2) (j + m) * cross c (eA a) l := by
      unfold cross eA
      rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
        e_mul_cup_near _ (show l + 2 ≤ j + m by omega)]
    rw [← mul_assoc, hc, mul_assoc, cross_nestCup_near a c h m, ← mul_assoc]

/-- A crossing beyond a nest of cups moves past it by twice its width. -/
lemma cross_nestCup_far (a : kˣ) (c : k) {l j : ℕ} (h : j ≤ l) : ∀ m,
    cross c (eA a) (l + 2 * m) * nestCup (a ^ 2) j m = nestCup (a ^ 2) j m * cross c (eA a) l
  | 0 => by simp [nestCup]
  | m + 1 => by
    simp only [nestCup]
    have hc : cross c (eA a) (l + 2 * m + 2) * cupOp (a ^ 2) (j + m) =
        cupOp (a ^ 2) (j + m) * cross c (eA a) (l + 2 * m) := by
      unfold cross eA
      rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
        e_mul_cup_far _ (show j + m ≤ l + 2 * m by omega)]
    rw [show l + 2 * (m + 1) = l + 2 * m + 2 by ring, ← mul_assoc, hc, mul_assoc, cross_nestCup_far a c h m,
      ← mul_assoc]

/-- The moving block of a bundle crossing of any parameter splits. -/
lemma bundleX_add_right' {A : Type*} [Ring A] [Algebra k A] (c : k) (e : ℕ → A) (s m n₁ : ℕ) :
    ∀ n₂, bundleX c e s m (n₁ + n₂) = bundleX c e (s + n₁) m n₂ * bundleX c e s m n₁
  | 0 => by simp [bundleX]
  | n₂ + 1 => by
    rw [← add_assoc, bundleX, bundleX_add_right' c e s m n₁ n₂, bundleX, mul_assoc,
      show s + (n₁ + n₂) = s + n₁ + n₂ by ring]


/-- The translate of a crossing of any parameter. -/
lemma sh_cross_gen (a : kˣ) (c : k) (s j : ℕ) : sh s (cross c (eA a) j) = cross c (eA a) (j + s) := by
  unfold cross eA
  rw [sh_add, sh_smul, sh_smul, sh_one, sh_modelE]

lemma sh_strandT_gen (a : kˣ) (c : k) (s t : ℕ) :
    ∀ n, sh s (strandT c (eA a) t n) = strandT c (eA a) (t + s) n
  | 0 => by simp [strandT, sh_one]
  | n + 1 => by
    simp only [strandT]
    rw [sh_mul, sh_strandT_gen a c s t n, sh_cross_gen, show t + n + s = t + s + n by ring]

/-- The translate of a bundle crossing of any parameter. -/
lemma sh_bundleX_gen (a : kˣ) (c : k) (s m : ℕ) :
    ∀ n, sh s (bundleX c (eA a) 0 m n) = bundleX c (eA a) s m n
  | 0 => by simp [bundleX, sh_one]
  | n + 1 => by
    simp only [bundleX]
    rw [sh_mul, sh_bundleX_gen a c s m n, sh_strandT_gen, zero_add, add_comm n s]

/-- **One strand crossing the left legs of a rainbow of cups**: `X(s; 1, m) · N(s + 1, m) = X⁻(s + m; m, 1) · N(s, m)`. -/
theorem bundleX_one_nestCup_rotate (a : kˣ) : ∀ (m s : ℕ),
    bundleX (a : k) (eA a) s 1 m * nestCup (a ^ 2) (s + 1) m =
      bundleX ((a : k)⁻¹) (eA a) (s + m) m 1 * nestCup (a ^ 2) s m
  | 0, s => by simp [bundleX, nestCup, strandT]
  | m + 1, s => by
    have hsplitL : bundleX (a : k) (eA a) s 1 (m + 1) = bundleX (a : k) (eA a) (s + 1) 1 m * cross (a : k) (eA a) s := by
      rw [bundleX_succ_right]; simp [strandT]
    have hcup : ∀ l, (nestCup (a ^ 2) l (m + 1) : Module.End k (ModelSpace k)) =
        nestCup (a ^ 2) (l + 1) m * cupOp (a ^ 2) l := by
      intro l; rw [show m + 1 = 1 + m by ring, nestCup_add]; simp [nestCup]
    have hrot : cross (a : k) (eA a) s * cupOp (a ^ 2) (s + 1) = cross ((a : k)⁻¹) (eA a) (s + 1) * cupOp (a ^ 2) s := by
      have := crossA_cup_succ a s
      simpa [crossA, crossInv, cross, inv_inv] using this
    have hnear := cross_nestCup_near a (a : k) (l := s) (j := s + 2) (by omega) m
    have hfar := cross_nestCup_far a ((a : k)⁻¹) (l := s + 1) (j := s + 1) le_rfl m
    have hR : bundleX ((a : k)⁻¹) (eA a) (s + (m + 1)) (m + 1) 1 =
        bundleX ((a : k)⁻¹) (eA a) (s + 1 + m) m 1 * cross ((a : k)⁻¹) (eA a) (s + 1 + 2 * m) := by
      simp only [bundleX, strandT, mul_one, add_zero]
      rw [show s + (m + 1) = s + 1 + m by ring, show s + 1 + m + m = s + 1 + 2 * m by ring]
    rw [hsplitL, hcup (s + 1), hcup s, hR]
    calc bundleX (a : k) (eA a) (s + 1) 1 m * cross (a : k) (eA a) s *
          (nestCup (a ^ 2) (s + 1 + 1) m * cupOp (a ^ 2) (s + 1))
        = bundleX (a : k) (eA a) (s + 1) 1 m * nestCup (a ^ 2) (s + 1 + 1) m *
            (cross (a : k) (eA a) s * cupOp (a ^ 2) (s + 1)) := by
          rw [show s + 1 + 1 = s + 2 by ring, mul_assoc, ← mul_assoc (cross _ _ _), hnear]; simp only [mul_assoc]
      _ = bundleX ((a : k)⁻¹) (eA a) (s + 1 + m) m 1 * (nestCup (a ^ 2) (s + 1) m *
            cross ((a : k)⁻¹) (eA a) (s + 1)) * cupOp (a ^ 2) s := by
          rw [bundleX_one_nestCup_rotate a m (s + 1), hrot]; simp only [mul_assoc]
      _ = bundleX ((a : k)⁻¹) (eA a) (s + 1 + m) m 1 * cross ((a : k)⁻¹) (eA a) (s + 1 + 2 * m) *
            (nestCup (a ^ 2) (s + 1) m * cupOp (a ^ 2) s) := by
          rw [← hfar]; simp only [mul_assoc]

/-- **A bundle crossing turned by a rainbow of cups**: `X(s; n, m) · N(s + n, m) = X⁻(s + m; m, n) · N(s, m)`. -/
theorem bundleX_nestCup_rotate (a : kˣ) (m : ℕ) : ∀ (n s : ℕ),
    bundleX (a : k) (eA a) s n m * nestCup (a ^ 2) (s + n) m =
      bundleX ((a : k)⁻¹) (eA a) (s + m) m n * nestCup (a ^ 2) s m
  | 0, s => by simp [bundleX_zero_block, bundleX]
  | n + 1, s => by
    have hsplit : bundleX (a : k) (eA a) s (1 + n) m = bundleX (a : k) (eA a) s 1 m * bundleX (a : k) (eA a) (s + 1) n m := by
      have e := congrArg (sh s) (bundleX_split a 1 n m)
      rwa [sh_mul, sh_bundleX, sh_bundleX, sh_bundleX_add] at e
    have hcomm : bundleX (a : k) (eA a) s 1 m * bundleX ((a : k)⁻¹) (eA a) (s + 1 + m) m n =
        bundleX ((a : k)⁻¹) (eA a) (s + 1 + m) m n * bundleX (a : k) (eA a) s 1 m := by
      rw [← sh_bundleX_gen a ((a : k)⁻¹) (s + 1 + m) m n]
      exact bundleX_comm_sh a s 1 m (by omega) _
    have hR : bundleX ((a : k)⁻¹) (eA a) (s + m) m (n + 1) =
        bundleX ((a : k)⁻¹) (eA a) (s + m + 1) m n * bundleX ((a : k)⁻¹) (eA a) (s + m) m 1 := by
      rw [show n + 1 = 1 + n by ring, bundleX_add_right']
    rw [show n + 1 = 1 + n by ring, hsplit, show s + (1 + n) = s + 1 + n by ring, mul_assoc,
      bundleX_nestCup_rotate a m n (s + 1), ← mul_assoc, hcomm, mul_assoc, bundleX_one_nestCup_rotate a m s,
      ← mul_assoc, show 1 + n = n + 1 by ring, hR, show s + 1 + m = s + m + 1 by ring]

end Lightlike.TemperleyLieb
