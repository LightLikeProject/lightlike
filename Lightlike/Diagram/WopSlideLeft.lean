import Mathlib
import Lightlike.TemperleyLieb.CrossingCap
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TuraevViro.CraneYetterCrossRemove

/-!
# A band crossing a dual vertex from the left, with the direct crossing

The dual vertex `W(x, y; f)` fuses the bands `x`, `y` into the band `e = x + y - 2f`. A band of `c` strands that
crosses the two legs of `W` from the left crosses its channel instead (`bundleX_Wop`):
`X(0; c, e) · sh_c W(x, y; f) = W(x, y; f) · X(0; c, x + y)`. With `bundleX_Wop_crossed` (the band in the crossed block,
direct crossing), `bundleX_Wop_inv` (from the left, inverse crossing) and `bundleX_Wop_crossed_inv` below (the crossed
block, inverse crossing), every way a band can pass a dual vertex is a lemma.

The model generator `eA a = modelE (a ^ 2)` has the coefficients `q` and `q⁻¹` (`eBasis`), so the inverse crossing
`X⁻ = a⁻¹ + a e` is not the direct crossing at another unit: the crossed-block chain of `CrossingCap` (Reidemeister II
for a cap, a strand passing a cap, caps, nested caps and projectors in the crossed block, the dual vertex) is proved
again here for the inverse crossing, with `isTL_eA_inv` in place of `isTL_eA`. The left form then comes from the crossed
form by cancelling crossings (`bundleX_inv_mul`, `bundleX_mul_inv`), as `bundleX_Wop_inv` does for the other sense.

## Main results

* `cap_crossInv_crossInv`: Reidemeister II for a cap with inverse crossings.
* `bundleX_jwAt_crossed_inv`, `bundleX_nestCap_crossed_inv`: projectors and nested caps in the crossed block pass an
  inverse bundle crossing.
* `bundleX_Wop_crossed_inv`: the dual vertex in the crossed block passes an inverse bundle crossing.
* `bundleX_Wop`: a band crosses the legs of a dual vertex from the left, direct crossing.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Reidemeister II for a cap, inverse crossings**: `cap_{m+1} σ⁻_m σ⁻_{m+1} = cap_m`. -/
theorem cap_crossInv_crossInv (a : kˣ) (m : ℕ) :
    capOp (a ^ 2) (m + 1) * (cross ((a : k)⁻¹) (eA a) m * cross ((a : k)⁻¹) (eA a) (m + 1)) = capOp (a ^ 2) m := by
  have h1 : capOp (a ^ 2) (m + 1) * eA a m = capOp (a ^ 2) m := cap_mul_e_pred _ m
  have h2 : capOp (a ^ 2) m * eA a (m + 1) = capOp (a ^ 2) (m + 1) := cap_mul_e_succ _ m
  have h3 : capOp (a ^ 2) (m + 1) * eA a (m + 1) = (-((a : k) ^ 2 + (a : k)⁻¹ ^ 2)) • capOp (a ^ 2) (m + 1) := by
    unfold eA
    rw [cap_mul_e_self, ← Algebra.smul_def, Units.val_pow_eq_pow_val]
    congr 1
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    ring
  have ha : (a : k) ≠ 0 := a.ne_zero
  unfold cross
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, h1, h2, h3, smul_add,
    smul_smul]
  match_scalars
  all_goals field_simp
  all_goals ring

/-- A cap before an inverse crossing beyond it: `cap_m σ⁻_{l+2} = σ⁻_l cap_m` for `m ≤ l`. -/
theorem cap_crossInv_far (a : kˣ) {m l : ℕ} (h : m ≤ l) :
    capOp (a ^ 2) m * cross ((a : k)⁻¹) (eA a) (l + 2) = cross ((a : k)⁻¹) (eA a) l * capOp (a ^ 2) m := by
  unfold cross eA
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul, mul_one,
    cap_mul_e_far _ h]

/-- A cap commutes with an inverse crossing before it: `cap_m σ⁻_l = σ⁻_l cap_m` for `l + 2 ≤ m`. -/
theorem cap_crossInv_near (a : kˣ) {m l : ℕ} (h : l + 2 ≤ m) :
    capOp (a ^ 2) m * cross ((a : k)⁻¹) (eA a) l = cross ((a : k)⁻¹) (eA a) l * capOp (a ^ 2) m := by
  unfold cross eA
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul, mul_one,
    cap_mul_e_near _ h]

theorem cap_strandTInv_far (a : kˣ) {m t : ℕ} (h : m ≤ t) :
    ∀ n, capOp (a ^ 2) m * strandT ((a : k)⁻¹) (eA a) (t + 2) n =
      strandT ((a : k)⁻¹) (eA a) t n * capOp (a ^ 2) m
  | 0 => by simp [strandT]
  | n + 1 => by
    simp only [strandT]
    rw [← mul_assoc, cap_strandTInv_far a h n, mul_assoc, show t + 2 + n = t + n + 2 by omega,
      cap_crossInv_far a (show m ≤ t + n by omega), ← mul_assoc]

theorem cap_strandTInv_near (a : kˣ) {m s : ℕ} :
    ∀ n, s + n + 1 ≤ m → capOp (a ^ 2) m * strandT ((a : k)⁻¹) (eA a) s n =
      strandT ((a : k)⁻¹) (eA a) s n * capOp (a ^ 2) m
  | 0, _ => by simp [strandT]
  | n + 1, h => by
    simp only [strandT]
    rw [← mul_assoc, cap_strandTInv_near a n (by omega), mul_assoc,
      cap_crossInv_near a (show s + n + 2 ≤ m by omega), ← mul_assoc]

/-- **A strand of inverse crossings passes a cap in its path**:
`cap_{s+j+1} T⁻(s, n + 2) = T⁻(s, n) cap_{s+j}` for `j ≤ n`. -/
theorem cap_strandTInv (a : kˣ) (s : ℕ) {j n : ℕ} (hj : j ≤ n) :
    capOp (a ^ 2) (s + j + 1) * strandT ((a : k)⁻¹) (eA a) s (n + 2) =
      strandT ((a : k)⁻¹) (eA a) s n * capOp (a ^ 2) (s + j) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = j + l := ⟨n - j, by omega⟩
  rw [show j + l + 2 = j + 2 + l by omega, strandT_add, strandT_add ((a : k)⁻¹) (eA a) s j 2,
    strandT_add ((a : k)⁻¹) (eA a) s j l]
  have h2 : capOp (a ^ 2) (s + j + 1) * strandT ((a : k)⁻¹) (eA a) (s + j) 2 = capOp (a ^ 2) (s + j) := by
    simp only [strandT, one_mul]
    rw [show s + j + 0 = s + j by omega]
    exact cap_crossInv_crossInv a (s + j)
  have hfar := cap_strandTInv_far a (m := s + j) (t := s + j) le_rfl l
  rw [show s + (j + 2) = s + j + 2 by omega]
  calc capOp (a ^ 2) (s + j + 1) * (strandT ((a : k)⁻¹) (eA a) s j * strandT ((a : k)⁻¹) (eA a) (s + j) 2 *
        strandT ((a : k)⁻¹) (eA a) (s + j + 2) l)
      = strandT ((a : k)⁻¹) (eA a) s j * (capOp (a ^ 2) (s + j + 1) * strandT ((a : k)⁻¹) (eA a) (s + j) 2) *
          strandT ((a : k)⁻¹) (eA a) (s + j + 2) l := by
        rw [← mul_assoc, ← mul_assoc, cap_strandTInv_near a j (by omega)]; simp only [mul_assoc]
    _ = strandT ((a : k)⁻¹) (eA a) s j * strandT ((a : k)⁻¹) (eA a) (s + j) l * capOp (a ^ 2) (s + j) := by
        rw [h2, mul_assoc, hfar, ← mul_assoc]

/-- **A cap in the crossed block passes an inverse moving block**:
`X⁻(s; m, n) cap_{s+j} = cap_{s+n+j} X⁻(s; m + 2, n)` for `j ≤ m`. -/
theorem bundleX_cap_crossed_inv (a : kˣ) (s m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ n, bundleX ((a : k)⁻¹) (eA a) s m n * capOp (a ^ 2) (s + j) =
      capOp (a ^ 2) (s + n + j) * bundleX ((a : k)⁻¹) (eA a) s (m + 2) n
  | 0 => by simp [bundleX]
  | n + 1 => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_cap_crossed_inv a s m hj n, ← mul_assoc, ← mul_assoc,
      show s + (n + 1) + j = s + n + j + 1 by ring, show s + n + j = s + n + j by rfl]
    have := cap_strandTInv a (s + n) hj
    rw [show s + n + j + 1 = s + n + j + 1 by rfl] at this
    rw [← this]

/-- A nested cap in the crossed block passes an inverse moving block. -/
theorem bundleX_nestCap_crossed_inv (a : kˣ) (s m n : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ i, bundleX ((a : k)⁻¹) (eA a) s m n * nestCap (a ^ 2) (s + j) i =
      nestCap (a ^ 2) (s + n + j) i * bundleX ((a : k)⁻¹) (eA a) s (m + 2 * i) n
  | 0 => by simp [nestCap]
  | i + 1 => by
    simp only [nestCap]
    rw [← mul_assoc, bundleX_nestCap_crossed_inv a s m n hj i, mul_assoc, show s + j + i = s + (j + i) by ring,
      bundleX_cap_crossed_inv a s (m + 2 * i) (show j + i ≤ m + 2 * i by omega) n, ← mul_assoc,
      show s + n + (j + i) = s + n + j + i by ring, show m + 2 * i + 2 = m + 2 * (i + 1) by ring]

/-- A projector in the crossed block passes an inverse moving block. -/
theorem bundleX_jwAt_crossed_inv (a : kˣ) (s m n u c : ℕ) (hu : s ≤ u) (huc : u + c ≤ s + m) :
    bundleX ((a : k)⁻¹) (eA a) s m n * jwAt (a ^ 2) u c =
      jwAt (a ^ 2) (u + n) c * bundleX ((a : k)⁻¹) (eA a) s m n := by
  have ha : (a : k)⁻¹ ≠ 0 := inv_ne_zero a.ne_zero
  unfold jwAt
  exact jw_intertwine _ _ _ _ c fun j hj => by
    have := bundleX_e_left ha (isTL_eA_inv a) s m (j := j + u) (by omega) (by omega) n
    simpa [eA, add_comm, add_left_comm, add_assoc] using this

/-- **Naturality of the inverse braiding through a dual vertex in the crossed block**:
`X⁻(0; e, n) · W(x, y; f) = sh_n W(x, y; f) · X⁻(0; x + y, n)`, `e = x + y - 2f`. -/
theorem bundleX_Wop_crossed_inv (a : kˣ) {x y f n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) n * Wop (a ^ 2) x y f =
      sh n (Wop (a ^ 2) x y f) * bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n := by
  rw [sh_Wop]
  have p1 := bundleX_jwAt_crossed_inv a 0 (x + y - 2 * f) n 0 (x + y - 2 * f) le_rfl (by omega)
  have p2 : bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) n * nestCap (a ^ 2) (x - f) f =
      nestCap (a ^ 2) (x - f + n) f * bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n := by
    have := bundleX_nestCap_crossed_inv a 0 (x + y - 2 * f) n (j := x - f) (by omega) f
    rwa [show x + y - 2 * f + 2 * f = x + y by omega, show 0 + n + (x - f) = x - f + n by ring, zero_add] at this
  have p3 := bundleX_jwAt_crossed_inv a 0 (x + y) n 0 x le_rfl (by omega)
  have p4 := bundleX_jwAt_crossed_inv a 0 (x + y) n x y (by omega) (by omega)
  unfold Wop Qab
  simp only [← mul_assoc]
  rw [p1, mul_assoc _ (bundleX _ _ _ _ _), p2, ← mul_assoc, mul_assoc _ (bundleX _ _ _ _ _), p3, ← mul_assoc,
    mul_assoc _ (bundleX _ _ _ _ _), p4, ← mul_assoc]
  simp only [zero_add]

/-- **A band of `c` strands crosses the legs of a dual vertex from the left, with the direct crossing, as it crosses
its channel**: `X(0; c, e) · sh_c W(x, y; f) = W(x, y; f) · X(0; c, x + y)`, `e = x + y - 2f`. For any network move
that pushes a strand bundle past a fusion vertex from its left side. -/
theorem bundleX_Wop (a : kˣ) {x y f c : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f) =
      Wop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 c (x + y) := by
  have E := bundleX_Wop_crossed_inv (k := k) a (n := c) hfx hfy
  have h1 := bundleX_mul_inv (k := k) a 0 c (x + y - 2 * f)
  have h2 := bundleX_inv_mul (k := k) a 0 c (x + y)
  calc bundleX (a : k) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f)
      = bundleX (a : k) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f) *
          (bundleX ((a : k)⁻¹) (eA a) 0 (x + y) c * bundleX (a : k) (eA a) 0 c (x + y)) := by rw [h2, mul_one]
    _ = bundleX (a : k) (eA a) 0 c (x + y - 2 * f) *
          (sh c (Wop (a ^ 2) x y f) * bundleX ((a : k)⁻¹) (eA a) 0 (x + y) c) *
          bundleX (a : k) (eA a) 0 c (x + y) := by simp only [mul_assoc]
    _ = bundleX (a : k) (eA a) 0 c (x + y - 2 * f) *
          (bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) c * Wop (a ^ 2) x y f) *
          bundleX (a : k) (eA a) 0 c (x + y) := by rw [E]
    _ = (bundleX (a : k) (eA a) 0 c (x + y - 2 * f) * bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) c) *
          Wop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 c (x + y) := by simp only [mul_assoc]
    _ = Wop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 c (x + y) := by rw [h1, one_mul]

end Lightlike.TemperleyLieb
