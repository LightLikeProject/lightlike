import Mathlib
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TemperleyLieb.ReflectionQ

/-!
# A bundle crossing turned by a rainbow of cups or of caps, either crossing sense

`CrossingRotate.lean` turns a block of strands crossing the left legs of a rainbow of cups into the inverse crossing
with the right legs (`bundleX_nestCup_rotate`). The elementary move behind it,
`σ_m cup_{m+1} = σ_{m+1}⁻¹ cup_m`, holds for a crossing of any coefficient `c` and its partner of coefficient `c⁻¹`:
both sides are `c cup_{m+1} + c⁻¹ cup_m`. So the rotation holds for every coefficient `c` with `eA a` a
Temperley–Lieb family for `c` (`c = a`, the direct crossing, and `c = a⁻¹`, the inverse one):

* **cups** (`bundleX_nestCup_rotate_gen`): `X_c(s; n, m) · N(s + n, m) = X_{c⁻¹}(s + m; m, n) · N(s, m)`;
  for `c = a⁻¹` this is the inverse-to-direct form `bundleX_inv_nestCup_rotate`;
* **caps** (`nestCap_bundleX_rotate_gen`), the transpose of the cup form:
  `Ň(s + n, m) · X_c(s; m, n) = Ň(s, m) · X_{c⁻¹}(s + m; n, m)`, with the forms `nestCap_bundleX_rotate` (`c = a`)
  and `nestCap_bundleX_inv_rotate` (`c = a⁻¹`).

Here `N(l, m)` is the rainbow of `m` cups at `l` (`nestCup`), `Ň(l, m)` the rainbow of `m` caps (`nestCap`), and
`X_c(s; m, n)` the block of `n` strands at `s + m` crossing the block of `m` strands at `s` (`bundleX`). Read from
right to left, each identity also turns a crossing of the right legs into a crossing of the left legs, with the sense
flipped. Two quarter turns in a row keep the sense (a half turn).

Use beyond any single computation: every isotopy of a network drawing that turns a crossing around a maximum or a
minimum of a band (a cup or a cap on one side of the crossing), in Kauffman-bracket and Turaev–Viro or Crane–Yetter
state sums, and the conversion of crossings between the two sides of a turned band.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-! ### Far commutation for two crossing coefficients -/

/-- A bundle crossing commutes with a crossing of any coefficient beyond its strands. -/
lemma bundleX_cross_far_coef {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (c' : k)
    (s m n : ℕ) {j : ℕ} (hj : s + m + n ≤ j) :
    bundleX c (eA a) s m n * cross c' (eA a) j = cross c' (eA a) j * bundleX c (eA a) s m n := by
  unfold cross
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, one_mul,
    bundleX_e_far hTL s m n hj]

/-- A bundle crossing commutes with a strand crossing of any coefficient beyond its strands. -/
lemma bundleX_strandT_far_coef {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (c' : k)
    (s m n : ℕ) {t : ℕ} (ht : s + m + n ≤ t) : ∀ l,
    bundleX c (eA a) s m n * strandT c' (eA a) t l = strandT c' (eA a) t l * bundleX c (eA a) s m n
  | 0 => by simp [strandT]
  | l + 1 => by
    simp only [strandT]
    rw [← mul_assoc, bundleX_strandT_far_coef hTL c' s m n ht l, mul_assoc,
      bundleX_cross_far_coef hTL c' s m n (by omega), mul_assoc]

/-- The two decompositions of a bundle crossing, for every coefficient: `X(s; m, n + 1) = X(s + 1; m, n) T(s, m)`. -/
lemma bundleX_succ_right_coef (a : kˣ) (c : k) (s m : ℕ) : ∀ n,
    bundleX c (eA a) s m (n + 1) = bundleX c (eA a) (s + 1) m n * strandT c (eA a) s m
  | 0 => by simp [bundleX]
  | n + 1 => by
    rw [bundleX, bundleX_succ_right_coef a c s m n, bundleX, ← mul_assoc, show s + 1 + n = s + (n + 1) by ring]

/-! ### The cup form -/

/-- **One strand crossing the left legs of a rainbow of cups**, any coefficient:
`X_c(s; 1, m) · N(s + 1, m) = X_{c⁻¹}(s + m; m, 1) · N(s, m)`. -/
theorem bundleX_one_nestCup_rotate_gen (a : kˣ) (c : k) : ∀ (m s : ℕ),
    bundleX c (eA a) s 1 m * nestCup (a ^ 2) (s + 1) m = bundleX c⁻¹ (eA a) (s + m) m 1 * nestCup (a ^ 2) s m
  | 0, s => by simp [bundleX, nestCup, strandT]
  | m + 1, s => by
    have hsplitL : bundleX c (eA a) s 1 (m + 1) = bundleX c (eA a) (s + 1) 1 m * cross c (eA a) s := by
      rw [bundleX_succ_right_coef]; simp [strandT]
    have hcup : ∀ l, (nestCup (a ^ 2) l (m + 1) : Module.End k (ModelSpace k)) =
        nestCup (a ^ 2) (l + 1) m * cupOp (a ^ 2) l := by
      intro l; rw [show m + 1 = 1 + m by ring, nestCup_add]; simp [nestCup]
    have hrot : cross c (eA a) s * cupOp (a ^ 2) (s + 1) = cross c⁻¹ (eA a) (s + 1) * cupOp (a ^ 2) s := by
      have h1 : eA a (s + 1) * cupOp (a ^ 2) s = cupOp (a ^ 2) (s + 1) := e_mul_cup_succ _ s
      have h2 : eA a s * cupOp (a ^ 2) (s + 1) = cupOp (a ^ 2) s := e_mul_cup_pred _ s
      unfold cross
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, h1, h2,
        inv_inv, add_comm]
    have hnear := cross_nestCup_near a c (l := s) (j := s + 2) (by omega) m
    have hfar := cross_nestCup_far a c⁻¹ (l := s + 1) (j := s + 1) le_rfl m
    have hR : bundleX c⁻¹ (eA a) (s + (m + 1)) (m + 1) 1 =
        bundleX c⁻¹ (eA a) (s + 1 + m) m 1 * cross c⁻¹ (eA a) (s + 1 + 2 * m) := by
      simp only [bundleX, strandT, mul_one, add_zero]
      rw [show s + (m + 1) = s + 1 + m by ring, show s + 1 + m + m = s + 1 + 2 * m by ring]
    rw [hsplitL, hcup (s + 1), hcup s, hR]
    calc bundleX c (eA a) (s + 1) 1 m * cross c (eA a) s * (nestCup (a ^ 2) (s + 1 + 1) m * cupOp (a ^ 2) (s + 1))
        = bundleX c (eA a) (s + 1) 1 m * nestCup (a ^ 2) (s + 1 + 1) m *
            (cross c (eA a) s * cupOp (a ^ 2) (s + 1)) := by
          rw [show s + 1 + 1 = s + 2 by ring, mul_assoc, ← mul_assoc (cross _ _ _), hnear]; simp only [mul_assoc]
      _ = bundleX c⁻¹ (eA a) (s + 1 + m) m 1 * (nestCup (a ^ 2) (s + 1) m * cross c⁻¹ (eA a) (s + 1)) *
            cupOp (a ^ 2) s := by
          rw [bundleX_one_nestCup_rotate_gen a c m (s + 1), hrot]; simp only [mul_assoc]
      _ = bundleX c⁻¹ (eA a) (s + 1 + m) m 1 * cross c⁻¹ (eA a) (s + 1 + 2 * m) *
            (nestCup (a ^ 2) (s + 1) m * cupOp (a ^ 2) s) := by
          rw [← hfar]; simp only [mul_assoc]

/-- **A bundle crossing turned by a rainbow of cups**, any coefficient `c` for which `eA a` is a Temperley–Lieb
family: `X_c(s; n, m) · N(s + n, m) = X_{c⁻¹}(s + m; m, n) · N(s, m)`. The block of `n` strands crossing the left legs
of the rainbow becomes the block crossing its right legs with the opposite sense. -/
theorem bundleX_nestCup_rotate_gen {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (m : ℕ) :
    ∀ (n s : ℕ), bundleX c (eA a) s n m * nestCup (a ^ 2) (s + n) m =
      bundleX c⁻¹ (eA a) (s + m) m n * nestCup (a ^ 2) s m
  | 0, s => by simp [bundleX_zero_block_gen, bundleX]
  | n + 1, s => by
    have hcomm := bundleX_strandT_far_coef hTL c⁻¹ s n m (t := s + n + m) le_rfl m
    rw [bundleX_split_last hTL s n m, show s + (n + 1) = s + n + 1 by ring, mul_assoc,
      bundleX_one_nestCup_rotate_gen a c m (s + n), ← mul_assoc]
    simp only [bundleX, mul_one, add_zero]
    rw [hcomm, mul_assoc, bundleX_nestCup_rotate_gen hTL m n s, ← mul_assoc,
      show s + n + m = s + m + n by ring]

/-- **The inverse crossing turned by a rainbow of cups**: `X⁻(s; n, m) · N(s + n, m) = X(s + m; m, n) · N(s, m)`,
the inverse-to-direct form of `bundleX_nestCup_rotate`. -/
theorem bundleX_inv_nestCup_rotate (a : kˣ) (m n s : ℕ) :
    bundleX ((a : k)⁻¹) (eA a) s n m * nestCup (a ^ 2) (s + n) m =
      bundleX (a : k) (eA a) (s + m) m n * nestCup (a ^ 2) s m := by
  have h := bundleX_nestCup_rotate_gen (isTL_eA_inv a) m n s
  rwa [inv_inv] at h

/-! ### The cap form -/

/-- **A bundle crossing turned by a rainbow of caps**, any coefficient `c` for which `eA a` is a Temperley–Lieb
family: `Ň(s + n, m) · X_c(s; m, n) = Ň(s, m) · X_{c⁻¹}(s + m; n, m)`. The block of `n` strands crossing the block of
`m` strands that the caps close on their left legs becomes the block crossed by the right legs, with the opposite
sense. The transpose of `bundleX_nestCup_rotate_gen` (`adj_bundleX_coef`, `pairB_nestCup`). -/
theorem nestCap_bundleX_rotate_gen {a : kˣ} {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (m n s : ℕ) :
    nestCap (a ^ 2) (s + n) m * bundleX c (eA a) s m n = nestCap (a ^ 2) s m * bundleX c⁻¹ (eA a) (s + m) n m := by
  have hTL' : IsTL (-(c⁻¹ ^ 2 + c⁻¹⁻¹ ^ 2)) (eA (k := k) a) := by rw [inv_inv, add_comm]; exact hTL
  have hq : ((-(((a ^ 2 : kˣ)) : k)) ^ m) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (Units.ne_zero _))
  have key := bundleX_nestCup_rotate_gen hTL m n s
  refine eq_of_pairB fun x y => mul_left_cancel₀ hq ?_
  have h1 := congrArg (fun T : Module.End k (ModelSpace k) => pairB (T x) y) key
  simp only [Module.End.mul_apply] at h1
  rw [adj_bundleX_coef a hTL s n m, adj_bundleX_coef a hTL' (s + m) m n, one_mul, one_mul, pairB_nestCup,
    pairB_nestCup] at h1
  simpa only [Module.End.mul_apply] using h1

/-- **The direct crossing turned by a rainbow of caps**: `Ň(s + n, m) · X(s; m, n) = Ň(s, m) · X⁻(s + m; n, m)`. -/
theorem nestCap_bundleX_rotate (a : kˣ) (m n s : ℕ) :
    nestCap (a ^ 2) (s + n) m * bundleX (a : k) (eA a) s m n =
      nestCap (a ^ 2) s m * bundleX ((a : k)⁻¹) (eA a) (s + m) n m :=
  nestCap_bundleX_rotate_gen (isTL_eA a) m n s

/-- **The inverse crossing turned by a rainbow of caps**: `Ň(s + n, m) · X⁻(s; m, n) = Ň(s, m) · X(s + m; n, m)`. -/
theorem nestCap_bundleX_inv_rotate (a : kˣ) (m n s : ℕ) :
    nestCap (a ^ 2) (s + n) m * bundleX ((a : k)⁻¹) (eA a) s m n =
      nestCap (a ^ 2) s m * bundleX (a : k) (eA a) (s + m) n m := by
  have h := nestCap_bundleX_rotate_gen (isTL_eA_inv a) m n s
  rwa [inv_inv] at h

end Lightlike.TemperleyLieb
