import Mathlib
import Lightlike.TemperleyLieb.CrossingCap
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.BraidTrees

/-!
# A cap in the moving block of a bundle crossing

Two adjacent strands that cross a block and are then capped are the cap taken before the crossing
(`cap_crossA_crossA_succ`, `cap_strandT_strandT`, Reidemeister II). For the bundle crossing `X(s; m, n)` (the block of
`n` strands at `s + m` crosses the block of `m` strands at `s`, `bundleX`) this gives the naturality of the braiding
through a rainbow of caps in the moving block: `N*(l, w) X(l; m, 2w + n) = X(l; m, n) N*(l + m, w)`
(`nestCap_bundleX_moving`). The moving block of a bundle crossing splits into two parts that cross one after the other
(`bundleX_add_right`).

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 3.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Reidemeister II for a cap**, the mirror form: `cap_t σ_{t+1} σ_t = cap_{t+1}`. -/
theorem cap_crossA_crossA_succ (a : kˣ) (t : ℕ) :
    capOp (a ^ 2) t * (crossA a (t + 1) * crossA a t) = capOp (a ^ 2) (t + 1) := by
  have h1 : capOp (a ^ 2) (t + 1) * eA a t = capOp (a ^ 2) t := cap_mul_e_pred _ t
  have h2 : capOp (a ^ 2) t * eA a (t + 1) = capOp (a ^ 2) (t + 1) := cap_mul_e_succ _ t
  have h3 : capOp (a ^ 2) t * eA a t = (-((a : k) ^ 2 + (a : k)⁻¹ ^ 2)) • capOp (a ^ 2) t := by
    unfold eA
    rw [cap_mul_e_self, ← Algebra.smul_def, Units.val_pow_eq_pow_val]
    congr 1
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    ring
  have ha : (a : k) ≠ 0 := a.ne_zero
  unfold crossA cross
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, h1, h2, h3, smul_add,
    smul_smul]
  match_scalars
  all_goals field_simp
  all_goals ring

/-- **Two strands crossing a block, then capped**, are the cap before the crossing:
`cap_t T(t + 1, m) T(t, m) = cap_{t+m}`. -/
theorem cap_strandT_strandT (a : kˣ) (t : ℕ) :
    ∀ m, capOp (a ^ 2) t * (strandT (a : k) (eA a) (t + 1) m * strandT (a : k) (eA a) t m) =
      capOp (a ^ 2) (t + m)
  | 0 => by simp [strandT]
  | m + 1 => by
    have hc : cross (a : k) (eA a) (t + 1 + m) * strandT (a : k) (eA a) t m =
        strandT (a : k) (eA a) t m * cross (a : k) (eA a) (t + 1 + m) :=
      (strandT_cross_far (isTL_eA a) t m (by omega)).symm
    simp only [strandT]
    rw [show strandT (a : k) (eA a) (t + 1) m * cross (a : k) (eA a) (t + 1 + m) *
        (strandT (a : k) (eA a) t m * cross (a : k) (eA a) (t + m)) =
        (strandT (a : k) (eA a) (t + 1) m * strandT (a : k) (eA a) t m) *
          (cross (a : k) (eA a) (t + 1 + m) * cross (a : k) (eA a) (t + m)) by
      rw [mul_assoc, ← mul_assoc (cross _ _ _), hc]; simp only [mul_assoc],
      ← mul_assoc, cap_strandT_strandT a t m, show t + 1 + m = t + m + 1 by ring]
    exact cap_crossA_crossA_succ a (t + m)

/-- **The moving block splits**: `X(s; m, n₁ + n₂) = X(s + n₁; m, n₂) X(s; m, n₁)`. -/
theorem bundleX_add_right (a : kˣ) (s m n₁ : ℕ) :
    ∀ n₂, bundleX (a : k) (eA a) s m (n₁ + n₂) =
      bundleX (a : k) (eA a) (s + n₁) m n₂ * bundleX (a : k) (eA a) s m n₁
  | 0 => by simp [bundleX]
  | n₂ + 1 => by
    rw [← add_assoc, bundleX, bundleX_add_right a s m n₁ n₂, bundleX, mul_assoc, show s + (n₁ + n₂) = s + n₁ + n₂ by ring]

/-- A cap beyond a bundle crossing commutes with it. -/
theorem cap_bundleX_near (a : kˣ) {s m p : ℕ} :
    ∀ n, s + m + n ≤ p → capOp (a ^ 2) p * bundleX (a : k) (eA a) s m n = bundleX (a : k) (eA a) s m n * capOp (a ^ 2) p
  | 0, _ => by simp [bundleX]
  | n + 1, h => by
    simp only [bundleX]
    rw [← mul_assoc, cap_strandT_near a m (by omega), mul_assoc, cap_bundleX_near a n (by omega), ← mul_assoc]

/-- A cap before a bundle crossing beyond it: `cap_c X(c + 2 + u; m, n) = X(c + u; m, n) cap_c`. -/
theorem cap_bundleX_far (a : kˣ) (c u m n : ℕ) :
    capOp (a ^ 2) c * bundleX (a : k) (eA a) (c + 2 + u) m n = bundleX (a : k) (eA a) (c + u) m n * capOp (a ^ 2) c := by
  rw [← sh_bundleX a (c + 2 + u), ← sh_bundleX a (c + u), show c + 2 + u = c + u + 2 by ring]
  exact capOp_comm_sh (a ^ 2) (s := c + u) (m := c) (by omega) _

/-- **A rainbow of caps on the moving block** is the rainbow before the crossing: `N*(l, w) X(l; m, 2w) = N*(l + m, w)`. -/
theorem nestCap_bundleX_rainbow (a : kˣ) (l m : ℕ) :
    ∀ w, nestCap (a ^ 2) l w * bundleX (a : k) (eA a) l m (2 * w) = nestCap (a ^ 2) (l + m) w
  | 0 => by simp [nestCap, bundleX]
  | w + 1 => by
    have e1 : bundleX (a : k) (eA a) l m (2 * (w + 1)) =
        bundleX (a : k) (eA a) (l + w + 2) m w * (bundleX (a : k) (eA a) (l + w) m 2 * bundleX (a : k) (eA a) l m w) := by
      rw [show 2 * (w + 1) = w + (2 + w) by ring, bundleX_add_right, bundleX_add_right, mul_assoc,
        show l + w + 2 = l + w + 2 by rfl]
    have e2 : bundleX (a : k) (eA a) l m (2 * w) = bundleX (a : k) (eA a) (l + w) m w * bundleX (a : k) (eA a) l m w := by
      rw [two_mul, bundleX_add_right]
    have e3 : capOp (a ^ 2) (l + w) * bundleX (a : k) (eA a) (l + w) m 2 = capOp (a ^ 2) (l + w + m) := by
      simp only [bundleX, mul_one]
      rw [add_zero]
      exact cap_strandT_strandT a (l + w) m
    have e4 := cap_bundleX_far a (l + w) 0 m w
    simp only [add_zero] at e4
    simp only [nestCap]
    rw [e1, mul_assoc, ← mul_assoc (capOp _ _), e4, mul_assoc, ← mul_assoc (capOp _ _), e3,
      cap_bundleX_near a w (by omega), ← mul_assoc, ← mul_assoc, mul_assoc (nestCap _ _ _), ← e2, nestCap_bundleX_rainbow a l m w,
      show l + w + m = l + m + w by ring]

/-- **A rainbow of caps in the moving block passes the crossed block**: `N*(l, w) X(l; m, 2w + n) = X(l; m, n) N*(l + m, w)`
(the caps join the first `2w` strands of the moving block). -/
theorem nestCap_bundleX_moving (a : kˣ) (l m w n : ℕ) :
    nestCap (a ^ 2) l w * bundleX (a : k) (eA a) l m (2 * w + n) =
      bundleX (a : k) (eA a) l m n * nestCap (a ^ 2) (l + m) w := by
  rw [bundleX_add_right, ← mul_assoc, ← sh_bundleX a (l + 2 * w), nestCap_comm_sh (a ^ 2) (le_refl l), sh_bundleX,
    mul_assoc, nestCap_bundleX_rainbow]

end Lightlike.TemperleyLieb
