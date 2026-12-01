import Mathlib
import Lightlike.TuraevViro.LadderCoefRoot
import Lightlike.TuraevViro.CraneYetterLadderRev

/-!
# The Kauffman–Lins functions at `q = e^{-iπ/r}` are the real ones of the Crane–Yetter closed form

At `θ₀ = -π/r` (`a = (qHalf r)⁻¹`), the loop value, the theta net and the tetrahedral net of the Temperley–Lieb model
are the real functions `tlDelta`, `tlTheta`, `tlTet` of `cyVertexLoc` (`deltaKL_root_tl`, `thetaKL_root_tl`,
`tetKL_root_tl`, the tetrahedral net with its arguments in the Crane–Yetter order), and the inverse twist of the
closure is the braiding eigenvalue `Rbr` (`twistEig_inv_root`). So a channel of the 15j network whose ladder triads are
within the level is the bubble coefficient times the summand of `rotSum` (`net15j₅Channel_root_tl`).
-/

open Complex Finset Filter Topology Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {r : ℕ}

theorem deltaKL_root_tl (n : ℕ) : deltaKL (qE (-(Real.pi / r))) n = (tlDelta r n : ℂ) := by
  rw [deltaKL_qE_neg, deltaKL_qE, qnG_root, tlDelta]

theorem thetaKL_root_tl {a b c : ℕ} (h : qAdm r a b c) :
    thetaKL (qE (-(Real.pi / r))) a b c = (tlTheta r a b c : ℂ) := by
  have h' := h
  unfold qAdm Tri at h'
  rw [thetaKL_qE_neg, thetaKL_qE]
  simp only [tlTheta, h, ↓reduceIte]
  unfold triPi
  simp only [qfG_root]
  rw [show (a + b + c) / 2 - a = (b + c - a) / 2 by omega, show (a + b + c) / 2 - b = (a + c - b) / 2 by omega,
    show (a + b + c) / 2 - c = (a + b - c) / 2 by omega]
  push_cast
  ring

/-- **The tetrahedral net at the root of unity** is the real tetrahedral graph of the closed form, its arguments in the
Crane–Yetter order, when its four triads are within the level. -/
theorem tetKL_root_tl {a b c D i j : ℕ} (h1 : qAdm r a b i) (h2 : qAdm r i c D) (h3 : qAdm r b c j)
    (h4 : qAdm r a j D) : tetKL (qE (-(Real.pi / r))) a b c D i j = (tlTet r a D i c b j : ℂ) := by
  have g1 : qAdm r a b i := h1
  have g2 : qAdm r D c i := by unfold qAdm Tri at h2 ⊢; omega
  have g3 : qAdm r a D j := by unfold qAdm Tri at h4 ⊢; omega
  have g4 : qAdm r c b j := by unfold qAdm Tri at h3 ⊢; omega
  rw [tetKL_qE_neg, tetKL_qE, racahG_root, qRacahSum_eq_tet r a D i c b j]
  unfold tlTet tetPreN
  simp only [g1, g2, g3, g4, and_self, ↓reduceIte, qfG_root, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  unfold qAdm Tri at h1 h2 h3 h4
  rw [show (D + c + i) / 2 = (i + c + D) / 2 by omega, show (c + b + j) / 2 = (b + c + j) / 2 by omega,
    show (a + D + j) / 2 = (a + j + D) / 2 by omega, show (D + b + i + j) / 2 = (b + D + i + j) / 2 by omega,
    show (a + D + c + b) / 2 = (a + b + c + D) / 2 by omega]
  push_cast
  ring

/-- **The inverse twist of the closure is the braiding eigenvalue** at `a = (qHalf r)⁻¹`. -/
theorem twistEig_inv_root (hr : 2 ≤ r) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    (twistEig (aHalf (-(Real.pi / r))) m b i)⁻¹ = Rbr r m b (m + b - 2 * i) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [twistEig_eq_zpow _ him hib, coe_aHalf_neg_pi_div, inv_inv]
  unfold Rbr qHalf
  rw [show (m + b - (m + b - 2 * i)) / 2 = i by omega, mul_inv]
  have hs : ((-1 : ℂ) ^ (i : ℤ))⁻¹ = (-1) ^ i := by
    rw [zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hs, ← zpow_neg, ← Complex.exp_int_mul]
  congr 2
  have hx : (((m + b - 2 * i) * (m + b - 2 * i + 2) : ℕ) : ℤ) =
      ((m : ℤ) + b - 2 * i) * ((m : ℤ) + b - 2 * i + 2) := by
    push_cast [Nat.cast_sub (show 2 * i ≤ m + b by omega)]; ring
  rw [hx]
  push_cast
  field_simp
  ring

/-- **A channel of the 15j network at `q = e^{-iπ/r}` in the closed form**: for a colouring within the level whose
ladder triads are within the level, with every colour at least `1`, the channel term is the bubble coefficient times
the summand of `rotSum` (`Δ_x λ_x Π_t Tet_t / θ_t` on the rotated ladder). -/
theorem net15j₅Channel_root_tl (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2)
    (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (p0 : 1 ≤ I 1) (p1 : 1 ≤ J {0, 2, 4}) (p2 : 1 ≤ J {2, 3, 4}) (p3 : 1 ≤ J {1, 2, 4}) (p4 : 1 ≤ J {0, 1, 4})
    (p5 : 1 ≤ J {1, 3, 4}) (p6 : 1 ≤ J {1, 2, 3}) (p7 : 1 ≤ J {0, 1, 3}) (p8 : 1 ≤ J {0, 3, 4})
    (p9 : 1 ≤ J {0, 2, 3})
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃)
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i))
    (l2 : qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i))
    (l4 : qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i)) :
    net15j₅Channel J I i (-(Real.pi / r)) = kapRec (qE (-(Real.pi / r))) (J {0, 1, 2}) (I 1) i *
      ((tlDelta r (J {0, 1, 2} + I 1 - 2 * i) : ℂ) * Rbr r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i) *
        ((tlTet r (I 1) (J {0, 1, 2} + I 1 - 2 * i) (J {2, 3, 4}) (I 3) (J {0, 2, 4}) (J {0, 1, 2}) : ℂ) /
            (tlTheta r (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) : ℂ) *
          ((tlTet r (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 0) (J {0, 1, 4}) (J {1, 2, 4}) (I 3) : ℂ) /
            (tlTheta r (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 2) (J {1, 2, 3}) (J {1, 3, 4}) (I 0) : ℂ) /
            (tlTheta r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) (I 4) (J {0, 3, 4}) (J {0, 1, 3}) (I 2) : ℂ) /
            (tlTheta r (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)) *
          ((tlTet r (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 1) (J {0, 1, 2}) (J {0, 2, 3}) (I 4) : ℂ) /
            (tlTheta r (I 1) (J {0, 1, 2}) (J {0, 1, 2} + I 1 - 2 * i) : ℂ)))) := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  rw [net15j₅Channel_root_of_level hθ₀ hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t p0 p1 p2 p3 p4 p5 p6
    p7 p8 p9 hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4 l0 l1 l2 l3 l4,
    net15jLadderKL_root hθ₀ hr J I q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3'
    t0 t1 t2 t3 t4 l0 l1 l2 l3 l4,
    tetKL_root_tl (qAdm_perm_321 q1b) (qAdm_swap12 l1) (qAdm_perm_132 q3t) (qAdm_swap12 l0), thetaKL_root_tl (qAdm_swap12 l1), tetKL_root_tl (qAdm_swap12 q0b) (qAdm_swap12 l2) (q3b) (qAdm_swap12 l1), thetaKL_root_tl (qAdm_swap12 l2), tetKL_root_tl (q2b) (l3) (qAdm_swap12 q0t) (l2), thetaKL_root_tl (l3), tetKL_root_tl (qAdm_swap12 q4b) (qAdm_swap12 l4) (q2t) (qAdm_swap12 l3), thetaKL_root_tl (qAdm_swap12 l4), tetKL_root_tl (q1t) (qAdm_swap12 l0) (qAdm_swap12 q4t) (l4), thetaKL_root_tl (qAdm_swap12 l0),
    twistEig_inv_root hr hiA hi1, deltaKL_root_tl]
  ring

end Lightlike.TV
