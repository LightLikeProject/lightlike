import Mathlib
import Lightlike.TemperleyLieb.Twist

/-!
# Naturality of the braiding through a vertex

A cup whose legs both lie in the moving block of a bundle crossing passes the crossed block (`bundleX_cup`; two
adjacent strands crossing a block carry their cup, `strandT_two_cup`), and so does a nested cup (`bundleX_nestCup`).
With the projectors passing the bundle this gives the naturality of the braiding through a vertex (`bundleX_Vop`):
the block of `V(a, b; f)` crossing `c` strands is the vertex after its channel crossed them. With the twist eigenvalue
(`twist_Vop`) this is the input of the hexagon identity of the recoupling coefficients.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Two adjacent strands crossing a block carry their cup**: `T(t+1, c) T(t, c) cup_{t+c} = cup_t`. -/
theorem strandT_two_cup (a : kˣ) (t : ℕ) :
    ∀ c, strandT (a : k) (eA a) (t + 1) c * strandT (a : k) (eA a) t c * cupOp (a ^ 2) (t + c) = cupOp (a ^ 2) t
  | 0 => by simp [strandT]
  | c + 1 => by
    have ih := strandT_two_cup a t c
    simp only [strandT]
    have hc : strandT (a : k) (eA a) t c * crossA a (t + 1 + c) = crossA a (t + 1 + c) * strandT (a : k) (eA a) t c :=
      strandT_cross_far (isTL_eA a) t c (by omega)
    rw [show t + 1 + c = t + c + 1 by omega] at hc ⊢
    rw [show t + (c + 1) = t + c + 1 by omega]
    calc strandT (a : k) (eA a) (t + 1) c * crossA a (t + c + 1) * (strandT (a : k) (eA a) t c * crossA a (t + c)) *
          cupOp (a ^ 2) (t + c + 1)
        = strandT (a : k) (eA a) (t + 1) c * strandT (a : k) (eA a) t c *
            (crossA a (t + c + 1) * crossA a (t + c) * cupOp (a ^ 2) (t + c + 1)) := by
          rw [mul_assoc (strandT _ _ (t + 1) c), ← mul_assoc (crossA a (t + c + 1)), ← hc]; simp only [mul_assoc]
      _ = cupOp (a ^ 2) t := by rw [crossA_crossA_cup', ih]

/-- `X(s; c, n)` commutes with a cup beyond both blocks. -/
theorem bundleX_cup_near (a : kˣ) (s c : ℕ) {m : ℕ} :
    ∀ n, s + c + n ≤ m → bundleX (a : k) (eA a) s c n * cupOp (a ^ 2) m = cupOp (a ^ 2) m * bundleX (a : k) (eA a) s c n
  | 0, _ => by simp [bundleX]
  | n + 1, h => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_cup_near a s c n (by omega), ← mul_assoc, strandT_cup_near a c (by omega), mul_assoc]

/-- **A cup in the moving block passes the crossed block**: `X(s; c, n + 2) cup_{s+c+j} = cup_{s+j} X(s; c, n)`. -/
theorem bundleX_cup (a : kˣ) (s c : ℕ) (n : ℕ) :
    ∀ j, j ≤ n → bundleX (a : k) (eA a) s c (n + 2) * cupOp (a ^ 2) (s + c + j) =
      cupOp (a ^ 2) (s + j) * bundleX (a : k) (eA a) s c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hj
  by_cases hjn : j = n
  · subst hjn
    simp only [bundleX]
    rw [mul_assoc, mul_assoc, bundleX_cup_near a s c j le_rfl, ← mul_assoc (strandT _ _ (s + j) c), ← mul_assoc,
      show s + c + j = s + j + c by omega, show s + (j + 1) = s + j + 1 by omega, ← mul_assoc, strandT_two_cup]
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have ih' := ih p (by omega) j (by omega)
    have hX : bundleX (a : k) (eA a) s c (p + 1 + 2) = strandT (a : k) (eA a) (s + (p + 2)) c * bundleX (a : k) (eA a) s c (p + 2) := by
      simp [bundleX]
    rw [hX, mul_assoc, ih', ← mul_assoc, show s + (p + 2) = s + p + 2 by omega,
      strandT_cup_far a (show s + j ≤ s + p by omega), mul_assoc]
    simp [bundleX]

/-- **A nested cup in the moving block passes the crossed block**:
`X(s; c, n + 2i) N(s + c + j, i) = N(s + j, i) X(s; c, n)` for `j ≤ n`. -/
theorem bundleX_nestCup (a : kˣ) (s c n : ℕ) {j : ℕ} (hj : j ≤ n) :
    ∀ i, bundleX (a : k) (eA a) s c (n + 2 * i) * nestCup (a ^ 2) (s + c + j) i =
      nestCup (a ^ 2) (s + j) i * bundleX (a : k) (eA a) s c n
  | 0 => by simp [nestCup]
  | i + 1 => by
    simp only [nestCup]
    rw [show n + 2 * (i + 1) = n + 2 * i + 2 by ring, ← mul_assoc, show s + c + j + i = s + c + (j + i) by ring,
      bundleX_cup a s c (n + 2 * i) (j + i) (by omega), mul_assoc, bundleX_nestCup a s c n hj i, ← mul_assoc,
      show s + (j + i) = s + j + i by ring]

/-- **Naturality of the braiding through a vertex**: the block of the vertex `V(a, b; f)` crossing `c` strands is the
vertex after the block of its channel crossed them, `X(0; c, a + b) · sh_c V(a, b; f) = V(a, b; f) · X(0; c, e)`,
`e = a + b - 2f`. -/
theorem bundleX_Vop (a : kˣ) {c x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 c (x + y) * sh c (Vop (a ^ 2) x y f) =
      Vop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 c (x + y - 2 * f) := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  have hTL := isTL_eA a
  set e := x + y - 2 * f with he
  rw [sh_Vop]
  have p1 : bundleX (a : k) (eA a) 0 c (x + y) * jwAt (a ^ 2) c x =
      jwAt (a ^ 2) 0 x * bundleX (a : k) (eA a) 0 c (x + y) := by
    unfold jwAt
    exact jw_intertwine _ _ _ _ x fun j hj => by
      have := bundleX_e_right ha hTL 0 c (x + y) j (by omega)
      simpa [eA, add_comm] using this
  have p2 : bundleX (a : k) (eA a) 0 c (x + y) * jwAt (a ^ 2) (x + c) y =
      jwAt (a ^ 2) x y * bundleX (a : k) (eA a) 0 c (x + y) := by
    unfold jwAt
    exact jw_intertwine _ _ _ _ y fun j hj => by
      have := bundleX_e_right ha hTL 0 c (x + y) (x + j) (by omega)
      rw [show 0 + c + (x + j) = j + (x + c) by ring, show 0 + (x + j) = j + x by ring] at this
      simpa [eA] using this
  have p3 : bundleX (a : k) (eA a) 0 c (x + y) * nestCup (a ^ 2) (x - f + c) f =
      nestCup (a ^ 2) (x - f) f * bundleX (a : k) (eA a) 0 c e := by
    have := bundleX_nestCup a 0 c e (j := x - f) (by omega) f
    rwa [show e + 2 * f = x + y by omega, show 0 + c + (x - f) = x - f + c by ring, zero_add] at this
  have p4 : bundleX (a : k) (eA a) 0 c e * jwAt (a ^ 2) c (x + y - 2 * f) =
      jwAt (a ^ 2) 0 e * bundleX (a : k) (eA a) 0 c e := by
    have := bundleX_jw_right ha hTL (loopVal (a ^ 2)) 0 c e
    simpa [jwAt, eA] using this
  unfold Vop Qab
  simp only [mul_assoc]
  rw [← mul_assoc _ (jwAt (a ^ 2) c x), p1, mul_assoc, ← mul_assoc _ (jwAt (a ^ 2) (x + c) y), p2, mul_assoc,
    ← mul_assoc _ (nestCup (a ^ 2) (x - f + c) f), p3, mul_assoc, p4]

end Lightlike.TemperleyLieb
