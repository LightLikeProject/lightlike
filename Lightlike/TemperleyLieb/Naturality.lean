import Mathlib
import Lightlike.TemperleyLieb.Twist

/-!
# Naturality of the braiding through a vertex

A cup whose legs both lie in the moving block of a bundle crossing passes the crossed block (`bundleX_cup`; two
adjacent strands crossing a block carry their cup, `strandT_two_cup`), and so does a nested cup (`bundleX_nestCup`).
With the projectors passing the bundle this gives the naturality of the braiding through a vertex (`bundleX_Vop`):
the block of `V(a, b; f)` crossing `c` strands is the vertex after its channel crossed them. The same holds for a vertex in the crossed block
(`bundleX_Vop_crossed`, from `bundleX_cup_crossed`, `bundleX_nestCup_crossed`), and a bundle crossing over two
blocks is the crossing of the second, then the first (`bundleX_split`). With the twist eigenvalue (`twist_Vop`) this is the input of the hexagon identity of the recoupling coefficients.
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

/-- **A cup in the crossed block passes the moving block**: `X(s; m + 2, n) cup_{s+j} = cup_{s+n+j} X(s; m, n)` for
`j ≤ m`. -/
theorem bundleX_cup_crossed (a : kˣ) (s m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ n, bundleX (a : k) (eA a) s (m + 2) n * cupOp (a ^ 2) (s + j) =
      cupOp (a ^ 2) (s + n + j) * bundleX (a : k) (eA a) s m n
  | 0 => by simp [bundleX]
  | n + 1 => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_cup_crossed a s m hj n, ← mul_assoc, strandT_cup a (s + n) hj,
      show s + n + j + 1 = s + (n + 1) + j by ring, mul_assoc]

/-- A distant strand crossing commutes with a bundle crossing before it. -/
theorem bundleX_strandT_far (a : kˣ) (s m : ℕ) {t : ℕ} (l : ℕ) :
    ∀ n, s + m + n ≤ t → bundleX (a : k) (eA a) s m n * strandT (a : k) (eA a) t l =
      strandT (a : k) (eA a) t l * bundleX (a : k) (eA a) s m n
  | 0, _ => by simp [bundleX]
  | n + 1, h => by
    simp only [bundleX]
    have hc : ∀ p, strandT (a : k) (eA a) (s + n) m * strandT (a : k) (eA a) t p =
        strandT (a : k) (eA a) t p * strandT (a : k) (eA a) (s + n) m := by
      intro p
      induction p with
      | zero => simp [strandT]
      | succ p ihp =>
        simp only [strandT]
        rw [← mul_assoc, ihp, mul_assoc, strandT_cross_far (isTL_eA a) (s + n) m (by omega), mul_assoc]
    rw [mul_assoc, bundleX_strandT_far a s m l n (by omega), ← mul_assoc, hc, mul_assoc]

/-- **The bundle crossing over two blocks** is the crossing of the second, then the first:
`X(0; a + b, c) = X(0; a, c) X(a; b, c)`. -/
theorem bundleX_split (a : kˣ) (x y : ℕ) :
    ∀ c, bundleX (a : k) (eA a) 0 (x + y) c = bundleX (a : k) (eA a) 0 x c * bundleX (a : k) (eA a) x y c
  | 0 => by simp [bundleX]
  | c + 1 => by
    simp only [bundleX]
    rw [bundleX_split a x y c, strandT_add, show 0 + c + x = x + c by ring, mul_assoc,
      ← mul_assoc (strandT _ _ (x + c) y), ← bundleX_strandT_far a 0 x y c (by omega)]
    simp only [mul_assoc]

/-- A nested cup in the crossed block passes the moving block. -/
theorem bundleX_nestCup_crossed (a : kˣ) (s m n : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∀ i, bundleX (a : k) (eA a) s (m + 2 * i) n * nestCup (a ^ 2) (s + j) i =
      nestCup (a ^ 2) (s + n + j) i * bundleX (a : k) (eA a) s m n
  | 0 => by simp [nestCup]
  | i + 1 => by
    simp only [nestCup]
    rw [show m + 2 * (i + 1) = m + 2 * i + 2 by ring, ← mul_assoc, show s + j + i = s + (j + i) by ring,
      bundleX_cup_crossed a s (m + 2 * i) (show j + i ≤ m + 2 * i by omega) n, mul_assoc,
      bundleX_nestCup_crossed a s m n hj i, ← mul_assoc, show s + n + (j + i) = s + n + j + i by ring]

/-- **Naturality of the braiding through a vertex in the crossed block**:
`X(0; x + y, n) · V(x, y; f) = sh_n V(x, y; f) · X(0; e, n)`, `e = x + y - 2f`. -/
theorem bundleX_Vop_crossed (a : kˣ) {x y f n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 (x + y) n * Vop (a ^ 2) x y f =
      sh n (Vop (a ^ 2) x y f) * bundleX (a : k) (eA a) 0 (x + y - 2 * f) n := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  have hTL := isTL_eA a
  set e := x + y - 2 * f with he
  rw [sh_Vop]
  have p1 : bundleX (a : k) (eA a) 0 (x + y) n * jwAt (a ^ 2) 0 x = jwAt (a ^ 2) n x * bundleX (a : k) (eA a) 0 (x + y) n := by
    unfold jwAt
    exact jw_intertwine _ _ _ _ x fun j hj => by
      have := bundleX_e_left ha hTL 0 (x + y) (j := j + 0) (by omega) (by omega) n
      simpa [eA, add_comm] using this
  have p2 : bundleX (a : k) (eA a) 0 (x + y) n * jwAt (a ^ 2) x y =
      jwAt (a ^ 2) (x + n) y * bundleX (a : k) (eA a) 0 (x + y) n := by
    unfold jwAt
    exact jw_intertwine _ _ _ _ y fun j hj => by
      have := bundleX_e_left ha hTL 0 (x + y) (j := j + x) (by omega) (by omega) n
      rw [show j + x + n = j + (x + n) by ring] at this
      simpa [eA] using this
  have p3 : bundleX (a : k) (eA a) 0 (x + y) n * nestCup (a ^ 2) (x - f) f =
      nestCup (a ^ 2) (x - f + n) f * bundleX (a : k) (eA a) 0 e n := by
    have := bundleX_nestCup_crossed a 0 e n (j := x - f) (by omega) f
    rwa [show e + 2 * f = x + y by omega, zero_add, zero_add, add_comm n (x - f)] at this
  have p4 : bundleX (a : k) (eA a) 0 e n * jwAt (a ^ 2) 0 e = jwAt (a ^ 2) n e * bundleX (a : k) (eA a) 0 e n := by
    have := bundleX_jw_left ha hTL (loopVal (a ^ 2)) 0 e n
    simpa [jwAt, eA] using this
  unfold Vop Qab
  simp only [mul_assoc]
  rw [← mul_assoc _ (jwAt (a ^ 2) 0 x), p1, mul_assoc, ← mul_assoc _ (jwAt (a ^ 2) x y), p2, mul_assoc,
    ← mul_assoc _ (nestCup (a ^ 2) (x - f) f), p3, mul_assoc, p4]

end Lightlike.TemperleyLieb
