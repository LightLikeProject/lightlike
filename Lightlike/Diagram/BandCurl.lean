import Mathlib
import Lightlike.TemperleyLieb.BraidTrees
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TuraevViro.CraneYetterCrossRemove

/-!
# A curl on a band

A band of colour `m` that crosses itself next to a cup or a cap (a curl, the move Reidemeister I for a band) is the
band without the curl times the twist factor `θ(m) = (-a^{-(m+2)})^m = (-1)^m a^{-m(m+2)}` for the direct crossing and
`θ(m)⁻¹` for the inverse crossing. The cup of the band, with its projectors, is the vertex `V(m, m; m)` from the empty
channel, and the cap is `W(m, m; m)`; at any position `s`:

* `bundleX_curl_cup`, `bundleX_curl_cup_inv`: `X_±(s; m, m) · sh_s V(m, m; m) = θ(m)^{±1} • sh_s V(m, m; m)`;
* `bundleX_curl_cap`, `bundleX_curl_cap_inv`: `sh_s W(m, m; m) · X_±(s; m, m) = θ(m)^{±1} • sh_s W(m, m; m)`.

The direct forms are the twist eigenvalues of `twist_Vop'` and `twist_Wop'` at the empty channel; the inverse forms
follow by cancelling crossings. At `m = 1` and without projectors this is `crossA_cup_self`.

For: the framing corrections in any isotopy of band words; removing a curl from a band of any colour.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The twist factor of a band of colour `m`: `twistEig a m m m = (-a^{-(m+2)})^m`. -/
theorem twistEig_self (a : kˣ) (m : ℕ) : twistEig a m m m = (-((a : k)⁻¹ ^ (m + 2))) ^ m := by
  simp [twistEig]

theorem twistEig_self_ne_zero (a : kˣ) (m : ℕ) : twistEig a m m m ≠ 0 := by
  rw [twistEig_self]
  exact pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero a.ne_zero)))

/-- **A curl on a cup, direct crossing**: `X(s; m, m) · sh_s V(m, m; m) = θ(m) • sh_s V(m, m; m)`. -/
theorem bundleX_curl_cup (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    bundleX (a : k) (eA a) s m m * sh s (Vop (a ^ 2) m m m) = twistEig a m m m • sh s (Vop (a ^ 2) m m m) := by
  have h := congrArg (sh s) (twist_Vop' a (le_refl m) (le_refl m) hd hN)
  rwa [sh_mul, sh_bundleX, sh_smul] at h

/-- **A curl on a cup, inverse crossing**: `X⁻(s; m, m) · sh_s V(m, m; m) = θ(m)⁻¹ • sh_s V(m, m; m)`. -/
theorem bundleX_curl_cup_inv (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    bundleX ((a : k)⁻¹) (eA a) s m m * sh s (Vop (a ^ 2) m m m) =
      (twistEig a m m m)⁻¹ • sh s (Vop (a ^ 2) m m m) := by
  have hc := twistEig_self_ne_zero a m
  have h := bundleX_curl_cup a s m hd hN
  calc bundleX ((a : k)⁻¹) (eA a) s m m * sh s (Vop (a ^ 2) m m m)
      = (twistEig a m m m)⁻¹ • (twistEig a m m m • (bundleX ((a : k)⁻¹) (eA a) s m m *
          sh s (Vop (a ^ 2) m m m))) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (twistEig a m m m)⁻¹ • (bundleX ((a : k)⁻¹) (eA a) s m m *
          (bundleX (a : k) (eA a) s m m * sh s (Vop (a ^ 2) m m m))) := by rw [h, mul_smul_comm]
    _ = (twistEig a m m m)⁻¹ • sh s (Vop (a ^ 2) m m m) := by
        rw [← mul_assoc, bundleX_inv_mul a s m m, one_mul]

/-- **A curl on a cap, direct crossing**: `sh_s W(m, m; m) · X(s; m, m) = θ(m) • sh_s W(m, m; m)`. -/
theorem bundleX_curl_cap (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    sh s (Wop (a ^ 2) m m m) * bundleX (a : k) (eA a) s m m = twistEig a m m m • sh s (Wop (a ^ 2) m m m) := by
  have h := congrArg (sh s) (twist_Wop' a (le_refl m) (le_refl m) hd hN)
  rwa [sh_mul, sh_bundleX, sh_smul] at h

/-- **A curl on a cap, inverse crossing**: `sh_s W(m, m; m) · X⁻(s; m, m) = θ(m)⁻¹ • sh_s W(m, m; m)`. -/
theorem bundleX_curl_cap_inv (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    sh s (Wop (a ^ 2) m m m) * bundleX ((a : k)⁻¹) (eA a) s m m =
      (twistEig a m m m)⁻¹ • sh s (Wop (a ^ 2) m m m) := by
  have hc := twistEig_self_ne_zero a m
  have h := bundleX_curl_cap a s m hd hN
  calc sh s (Wop (a ^ 2) m m m) * bundleX ((a : k)⁻¹) (eA a) s m m
      = (twistEig a m m m)⁻¹ • (twistEig a m m m • (sh s (Wop (a ^ 2) m m m) *
          bundleX ((a : k)⁻¹) (eA a) s m m)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (twistEig a m m m)⁻¹ • (sh s (Wop (a ^ 2) m m m) * bundleX (a : k) (eA a) s m m *
          bundleX ((a : k)⁻¹) (eA a) s m m) := by rw [h, smul_mul_assoc]
    _ = (twistEig a m m m)⁻¹ • sh s (Wop (a ^ 2) m m m) := by
        rw [mul_assoc, bundleX_mul_inv a s m m, mul_one]

end Lightlike.TemperleyLieb
