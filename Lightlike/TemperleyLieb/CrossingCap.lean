import Lightlike.TemperleyLieb.Naturality
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.Shift

/-!
# Caps and crossings: naturality of the braiding through a dual vertex

The cap counterparts of the cup lemmas of `CrossingCup` and `Naturality`: Reidemeister II for a cap
(`cap_crossA_crossA`: `cap_{m+1} σ_m σ_{m+1} = cap_m`), a strand crossing a block passes a cap in its path
(`cap_strandT`), a bundle crossing passes caps in the crossed block (`bundleX_cap_crossed`, `bundleX_nestCap_crossed`)
and projectors there (`bundleX_jwAt_crossed`), and so the dual vertex `W` in the crossed block
(`bundleX_Wop_crossed`): `X(0; e, n) W(x, y; f) = sh_n W(x, y; f) X(0; x + y, n)`, `e = x + y - 2f`, the dual of
`bundleX_Vop_crossed`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Reidemeister II for a cap**: `cap_{m+1} σ_m σ_{m+1} = cap_m`. -/
theorem cap_crossA_crossA (a : kˣ) (m : ℕ) :
    capOp (a ^ 2) (m + 1) * (crossA a m * crossA a (m + 1)) = capOp (a ^ 2) m := by
  have h1 : capOp (a ^ 2) (m + 1) * eA a m = capOp (a ^ 2) m := cap_mul_e_pred _ m
  have h2 : capOp (a ^ 2) m * eA a (m + 1) = capOp (a ^ 2) (m + 1) := cap_mul_e_succ _ m
  have h3 : capOp (a ^ 2) (m + 1) * eA a (m + 1) = (-((a : k) ^ 2 + (a : k)⁻¹ ^ 2)) • capOp (a ^ 2) (m + 1) := by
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


/-- A cap before a model crossing beyond it: `cap_m σ_{l+2} = σ_l cap_m` for `m ≤ l`. -/
theorem cap_crossA_far (a : kˣ) {m l : ℕ} (h : m ≤ l) :
    capOp (a ^ 2) m * crossA a (l + 2) = crossA a l * capOp (a ^ 2) m := by
  unfold crossA cross eA
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul, mul_one,
    cap_mul_e_far _ h]

/-- A cap commutes with a model crossing before it: `cap_m σ_l = σ_l cap_m` for `l + 2 ≤ m`. -/
theorem cap_crossA_near (a : kˣ) {m l : ℕ} (h : l + 2 ≤ m) :
    capOp (a ^ 2) m * crossA a l = crossA a l * capOp (a ^ 2) m := by
  unfold crossA cross eA
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul, mul_one,
    cap_mul_e_near _ h]

theorem cap_strandT_far (a : kˣ) {m t : ℕ} (h : m ≤ t) :
    ∀ n, capOp (a ^ 2) m * strandT (a : k) (eA a) (t + 2) n = strandT (a : k) (eA a) t n * capOp (a ^ 2) m
  | 0 => by simp [strandT]
  | n + 1 => by
    simp only [strandT]
    rw [← mul_assoc, cap_strandT_far a h n, mul_assoc, show t + 2 + n = t + n + 2 by omega,
      cap_crossA_far a (show m ≤ t + n by omega), ← mul_assoc]

theorem cap_strandT_near (a : kˣ) {m s : ℕ} :
    ∀ n, s + n + 1 ≤ m → capOp (a ^ 2) m * strandT (a : k) (eA a) s n = strandT (a : k) (eA a) s n * capOp (a ^ 2) m
  | 0, _ => by simp [strandT]
  | n + 1, h => by
    simp only [strandT]
    rw [← mul_assoc, cap_strandT_near a n (by omega), mul_assoc, cap_crossA_near a (show s + n + 2 ≤ m by omega),
      ← mul_assoc]

/-- **A strand crossing a block passes a cap in its path**: `cap_{s+j+1} T(s, n + 2) = T(s, n) cap_{s+j}` for `j ≤ n`. -/
theorem cap_strandT (a : kˣ) (s : ℕ) {j n : ℕ} (hj : j ≤ n) :
    capOp (a ^ 2) (s + j + 1) * strandT (a : k) (eA a) s (n + 2) =
      strandT (a : k) (eA a) s n * capOp (a ^ 2) (s + j) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = j + l := ⟨n - j, by omega⟩
  rw [show j + l + 2 = j + 2 + l by omega, strandT_add, strandT_add (a : k) (eA a) s j 2,
    strandT_add (a : k) (eA a) s j l]
  have h2 : capOp (a ^ 2) (s + j + 1) * strandT (a : k) (eA a) (s + j) 2 = capOp (a ^ 2) (s + j) := by
    simp only [strandT, one_mul]
    rw [show s + j + 0 = s + j by omega]
    exact cap_crossA_crossA a (s + j)
  have hfar := cap_strandT_far a (m := s + j) (t := s + j) le_rfl l
  rw [show s + (j + 2) = s + j + 2 by omega]
  calc capOp (a ^ 2) (s + j + 1) * (strandT (a : k) (eA a) s j * strandT (a : k) (eA a) (s + j) 2 *
        strandT (a : k) (eA a) (s + j + 2) l)
      = strandT (a : k) (eA a) s j * (capOp (a ^ 2) (s + j + 1) * strandT (a : k) (eA a) (s + j) 2) *
          strandT (a : k) (eA a) (s + j + 2) l := by
        rw [← mul_assoc, ← mul_assoc, cap_strandT_near a j (by omega)]; simp only [mul_assoc]
    _ = strandT (a : k) (eA a) s j * strandT (a : k) (eA a) (s + j) l * capOp (a ^ 2) (s + j) := by
        rw [h2, mul_assoc, hfar, ← mul_assoc]

/-- **A cap in the crossed block passes the moving block**: `X(s; m, n) cap_{s+j} = cap_{s+n+j} X(s; m + 2, n)` for
`j ≤ m`. -/
theorem bundleX_cap_crossed (a : kˣ) (s m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ n, bundleX (a : k) (eA a) s m n * capOp (a ^ 2) (s + j) =
      capOp (a ^ 2) (s + n + j) * bundleX (a : k) (eA a) s (m + 2) n
  | 0 => by simp [bundleX]
  | n + 1 => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_cap_crossed a s m hj n, ← mul_assoc, ← mul_assoc,
      show s + (n + 1) + j = s + n + j + 1 by ring, show s + n + j = s + n + j by rfl]
    have := cap_strandT a (s + n) hj
    rw [show s + n + j + 1 = s + n + j + 1 by rfl] at this
    rw [← this]

/-- A nested cap in the crossed block passes the moving block. -/
theorem bundleX_nestCap_crossed (a : kˣ) (s m n : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ i, bundleX (a : k) (eA a) s m n * nestCap (a ^ 2) (s + j) i =
      nestCap (a ^ 2) (s + n + j) i * bundleX (a : k) (eA a) s (m + 2 * i) n
  | 0 => by simp [nestCap]
  | i + 1 => by
    simp only [nestCap]
    rw [← mul_assoc, bundleX_nestCap_crossed a s m n hj i, mul_assoc, show s + j + i = s + (j + i) by ring,
      bundleX_cap_crossed a s (m + 2 * i) (show j + i ≤ m + 2 * i by omega) n, ← mul_assoc,
      show s + n + (j + i) = s + n + j + i by ring, show m + 2 * i + 2 = m + 2 * (i + 1) by ring]

/-- A projector in the crossed block passes the moving block. -/
theorem bundleX_jwAt_crossed (a : kˣ) (s m n u c : ℕ) (hu : s ≤ u) (huc : u + c ≤ s + m) :
    bundleX (a : k) (eA a) s m n * jwAt (a ^ 2) u c = jwAt (a ^ 2) (u + n) c * bundleX (a : k) (eA a) s m n := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  unfold jwAt
  exact jw_intertwine _ _ _ _ c fun j hj => by
    have := bundleX_e_left ha (isTL_eA a) s m (j := j + u) (by omega) (by omega) n
    simpa [eA, add_comm, add_left_comm, add_assoc] using this

/-- **Naturality of the braiding through a dual vertex in the crossed block**:
`X(0; e, n) · W(x, y; f) = sh_n W(x, y; f) · X(0; x + y, n)`, `e = x + y - 2f`. -/
theorem bundleX_Wop_crossed (a : kˣ) {x y f n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 (x + y - 2 * f) n * Wop (a ^ 2) x y f =
      sh n (Wop (a ^ 2) x y f) * bundleX (a : k) (eA a) 0 (x + y) n := by
  rw [sh_Wop]
  have p1 := bundleX_jwAt_crossed a 0 (x + y - 2 * f) n 0 (x + y - 2 * f) le_rfl (by omega)
  have p2 : bundleX (a : k) (eA a) 0 (x + y - 2 * f) n * nestCap (a ^ 2) (x - f) f =
      nestCap (a ^ 2) (x - f + n) f * bundleX (a : k) (eA a) 0 (x + y) n := by
    have := bundleX_nestCap_crossed a 0 (x + y - 2 * f) n (j := x - f) (by omega) f
    rwa [show x + y - 2 * f + 2 * f = x + y by omega, show 0 + n + (x - f) = x - f + n by ring, zero_add] at this
  have p3 := bundleX_jwAt_crossed a 0 (x + y) n 0 x le_rfl (by omega)
  have p4 := bundleX_jwAt_crossed a 0 (x + y) n x y (by omega) (by omega)
  unfold Wop Qab
  simp only [← mul_assoc]
  rw [p1, mul_assoc _ (bundleX _ _ _ _ _), p2, ← mul_assoc, mul_assoc _ (bundleX _ _ _ _ _), p3, ← mul_assoc,
    mul_assoc _ (bundleX _ _ _ _ _), p4, ← mul_assoc]
  simp only [zero_add]
