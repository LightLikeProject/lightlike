import Mathlib
import Lightlike.TuraevViro.CraneYetterNet15jChannelRoot
import Lightlike.TemperleyLieb.RecouplingKL

/-!
# The channel of the 15j network at the root of unity, rung by rung

At a generic angle the rung recoupling of the channel (`closedVal_net15j₅_channel`) is in the Kauffman–Lins form
(`net15jLadderCoef_eq_KL`: every `Fc` is its `klCoef`, the triads giving the admissible indices `klAdm_of_rung`), so
the identity that `net15j₅Channel_root` needs at the generic angles near the root holds (`net15j₅Channel_generic`),
and the channel at the root is the Kauffman–Lins ladder coefficient times the closure twist, the bubble and the loop
value (`net15j₅Channel_root_of_level`).

At the root the bubble coefficient is a theta net over a loop value (`kapRec_root`, from `kapRec_eq_theta` at a generic
`q` and continuity), so each rung contributes the tetrahedral net of the rung over the theta net of the next rails with
the channel (`klCoef_mul_kapRec_rung_root`), and the ladder coefficient is the product of the five ratios
(`net15jLadderKL_root`).
-/

open Complex Finset Filter Topology Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

section generic

variable {k : Type*} [Field k]

lemma thetaKL_comm12 (q : kˣ) (a b c : ℕ) : thetaKL q a b c = thetaKL q b a c := by
  unfold thetaKL
  rw [show b + a + c = a + b + c by ring]
  ring

/-- **The bubble coefficient is a theta net over a loop value** at a generic `q`. -/
theorem kapRec_eq_theta (q : kˣ) {i a b : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hq : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) :
    kapRec q a b i = thetaKL q a b (a + b - 2 * i) / deltaKL q (a + b - 2 * i) := by
  have hne := qfac_ne_of_pow (k := k) q (N := a + b + 1) (by omega) hq
  have hc1 : qfac q (a + b - 2 * i + 1) ≠ 0 := hne _ (by omega)
  have hqb : qb q (a + b - 2 * i + 1) ≠ 0 := by
    rw [qfac] at hc1; exact right_ne_zero_of_mul hc1
  rw [kapRec_eq q i a b hia hib hq]
  unfold thetaKL deltaKL
  rw [show (a + b + (a + b - 2 * i)) / 2 = a + b - 2 * i + i by omega,
    show a + b - 2 * i + i - (a + b - 2 * i) = i by omega, show a + b - 2 * i + i - a = b - i by omega,
    show a + b - 2 * i + i - b = a - i by omega, show a + b - i = a + b - 2 * i + i by omega]
  have qs : qfac q (a + b - 2 * i + 1) = qfac q (a + b - 2 * i) * qb q (a + b - 2 * i + 1) := rfl
  rw [qs]
  have ha := hne a (by omega); have hb := hne b (by omega); have hc := hne (a + b - 2 * i) (by omega)
  field_simp
  rw [pow_add]
  ring

end generic

section discharge

variable {k : Type*} [Field k] [CharZero k]

/-- The admissible indices of a recoupling coefficient from its four triads and the channel equations. -/
lemma klAdm_of_rung {a b c e d f d' A₁ X A₃ : ℕ} (he : 2 * e + A₁ = a + b) (hd : 2 * d + X = A₁ + c)
    (hf : 2 * f + A₃ = b + c) (hd' : 2 * d' + X = a + A₃) (t1 : IsTriad a b A₁) (t2 : IsTriad A₁ c X)
    (t3 : IsTriad b c A₃) (t4 : IsTriad a A₃ X) : KLAdm a b c e d f d' := by
  unfold IsTriad at t1 t2 t3 t4
  simp only [KLAdm, le_min_iff]
  omega

/-- **The ladder coefficient in the Kauffman–Lins form** at a generic `q`: every `Fc` of `net15jLadderCoef` is its
`klCoef` (`Fc_eq_klCoef`). -/
theorem net15jLadderCoef_eq_KL (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {M : ℕ}
    (hq2 : ∀ j, 1 ≤ j → j ≤ M → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1) (hM : 2 * (J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} + J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4) + 6 ≤ M)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ} (hi1 : i ≤ I 1) (hiA : i ≤ J {0, 1, 2})
    (c0 : d₀ ≤ I 3) (c0' : d₀ ≤ J {2, 3, 4}) (c1 : d₁ ≤ J {0, 1, 4}) (c1' : d₁ ≤ I 0)
    (c2 : d₂ ≤ J {1, 2, 3}) (c2' : d₂ ≤ I 2) (c3 : d₃ ≤ J {0, 3, 4}) (c3' : d₃ ≤ I 4)
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃) :
    (net15jLadderCoef a J I i d₀ d₁ d₂ d₃ : k) = net15jLadderKL a J I i d₀ d₁ d₂ d₃ := by
  obtain ⟨x, hx⟩ : ∃ x, J {0, 1, 2} + I 1 - 2 * i = x := ⟨_, rfl⟩
  have L0 : 2 * i + x = I 1 + J {0, 1, 2} := by omega
  have L1 : 2 * d₀ + x = J {2, 3, 4} + I 3 := by omega
  have L2 : 2 * d₁ + x = I 0 + J {0, 1, 4} := by omega
  have L3 : 2 * d₂ + x = I 2 + J {1, 2, 3} := by omega
  have L4 : 2 * d₃ + x = I 4 + J {0, 3, 4} := by omega
  clear t0 t1 t2 t3 t4 hx
  have f0 : Fc (a ^ 2) (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀ ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i =
      klCoef (a ^ 2) (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀ ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i := by
    have u := h1b; have v := h3t; unfold IsTriad at u v
    refine (Fc_eq_klCoef (k := k)) (a ^ 2) _ _ _ _ _ _ _ (fun m h1 h2 => hq2 m h1 (by omega)) ?_
    exact klAdm_of_rung (A₁ := J {2, 3, 4}) (X := x) (A₃ := J {0, 1, 2}) (by omega) (by omega) (by omega) (by omega)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega)
  have f1 : Fc (a ^ 2) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₁ ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) d₀ =
      klCoef (a ^ 2) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₁ ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) d₀ := by
    have u := h0b; have v := h3b; unfold IsTriad at u v
    refine (Fc_eq_klCoef (k := k)) (a ^ 2) _ _ _ _ _ _ _ (fun m h1 h2 => hq2 m h1 (by omega)) ?_
    exact klAdm_of_rung (A₁ := I 0) (X := x) (A₃ := I 3) (by omega) (by omega) (by omega) (by omega)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega)
  have f2 : Fc (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₂ ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) d₁ =
      klCoef (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₂ ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) d₁ := by
    have u := h2b; have v := h0t; unfold IsTriad at u v
    refine (Fc_eq_klCoef (k := k)) (a ^ 2) _ _ _ _ _ _ _ (fun m h1 h2 => hq2 m h1 (by omega)) ?_
    exact klAdm_of_rung (A₁ := I 2) (X := x) (A₃ := I 0) (by omega) (by omega) (by omega) (by omega)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega)
  have f3 : Fc (a ^ 2) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₃ ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) d₂ =
      klCoef (a ^ 2) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₃ ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) d₂ := by
    have u := h4b; have v := h2t; unfold IsTriad at u v
    refine (Fc_eq_klCoef (k := k)) (a ^ 2) _ _ _ _ _ _ _ (fun m h1 h2 => hq2 m h1 (by omega)) ?_
    exact klAdm_of_rung (A₁ := I 4) (X := x) (A₃ := I 2) (by omega) (by omega) (by omega) (by omega)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega)
  have f4 : Fc (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) i ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) d₃ =
      klCoef (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) i ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) d₃ := by
    have u := h1t; have v := h4t; unfold IsTriad at u v
    refine (Fc_eq_klCoef (k := k)) (a ^ 2) _ _ _ _ _ _ _ (fun m h1 h2 => hq2 m h1 (by omega)) ?_
    exact klAdm_of_rung (A₁ := I 1) (X := x) (A₃ := I 4) (by omega) (by omega) (by omega) (by omega)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by unfold IsTriad; omega)
  simp only [net15jLadderCoef, net15jLadderKL]
  rw [f0, f1, f2, f3, f4]

/-- **A channel of the 15j network at a generic angle** in the Kauffman–Lins form, from the rung recoupling
(`closedVal_net15j₅_channel`) with `Fc = klCoef` and `Δ = (-1)^n [n+1]`. -/
theorem net15j₅Channel_generic (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {θ : ℝ} {M : ℕ}
    (hM : 2 * (J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} + J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4) + 6 ≤ M) (hd : ∀ t, t ≤ M → chebD (loopVal (qE θ)) t ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ M + 1 → ((qE θ : ℂˣ) : ℂ) ^ (2 * j) ≠ 1) (hδ : loopVal (qE θ) ≠ 0)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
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
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃) :
    net15j₅Channel J I i θ = net15jLadderKL (aHalf θ) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ) (J {0, 1, 2}) (I 1) i *
        deltaKL (qE θ) (J {0, 1, 2} + I 1 - 2 * i) := by
  have hq2' : ∀ j, 1 ≤ j → j ≤ M → (((aHalf θ ^ 2 : ℂˣ) : ℂ)) ^ (2 * j) ≠ 1 := fun j h1 h2 => by
    rw [aHalf_sq]; exact hq2 j h1 (by omega)
  have h := closedVal_net15j₅_channel (k := ℂ) (aHalf θ) J I (by rw [aHalf_sq]; exact hδ) (M := M)
    (fun j hj => by rw [aHalf_sq]; exact hd j hj) hq2' (by omega) h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4
  rw [net15jLadderCoef_eq_KL (aHalf θ) J I hq2' hM h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hi1 hiA
    c0 c0' c1 c1' c2 c2' c3 c3' t0 t1 t2 t3 t4] at h
  have hD : ((qE θ : ℂˣ) : ℂ) - ((qE θ : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
    intro h0
    have hq0 : ((qE θ : ℂˣ) : ℂ) ≠ 0 := (qE θ).ne_zero
    apply hq2 1 le_rfl (by omega)
    have : ((qE θ : ℂˣ) : ℂ) = ((qE θ : ℂˣ) : ℂ)⁻¹ := sub_eq_zero.mp h0
    rw [show 2 * 1 = 2 by rfl, pow_two]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ hq0
  rw [aHalf_sq, chebD_eq_qb _ hD] at h
  exact h

/-- **A channel of the 15j network at the root of unity**, for a colouring within the level whose ladder triads are
within the level, with every colour at least `1`: `net15j₅Channel_root` with the identity at the generic angles
supplied by the rung recoupling. -/
theorem net15j₅Channel_root_of_level {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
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
    net15j₅Channel J I i θ₀ = net15jLadderKL (aHalf θ₀) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ₀) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i *
        deltaKL (qE θ₀) (J {0, 1, 2} + I 1 - 2 * i) := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  refine net15j₅Channel_root hθ₀ hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t t0 t1 t2 t3 t4 l0 l1 l2 l3 l4
    (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t) hiA hi1 ?_
  filter_upwards [eventually_generic θ₀ (2 * (J {0, 1, 2} + J {0, 1, 3} + J {0, 1, 4} + J {0, 2, 3} + J {0, 2, 4} + J {0, 3, 4} + J {1, 2, 3} + J {1, 2, 4} + J {1, 3, 4} + J {2, 3, 4} + I 0 + I 1 + I 2 + I 3 + I 4) + 6)] with θ hG
  exact net15j₅Channel_generic J I le_rfl hG.1 hG.2.1 hG.2.2 (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t) (tr q1t)
    (tr q2b) (tr q2t) (tr q4b) (tr q4t) p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 hi1 hiA c0 c0' c1 c1' c2 c2' c3 c3'
    t0 t1 t2 t3 t4

end discharge

section root

variable {r : ℕ} {θ₀ : ℝ}

/-- **The bubble coefficient at the root of unity** for a triad within the level. -/
theorem kapRec_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {i a b : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (h : qAdm r a b (a + b - 2 * i)) :
    kapRec (qE θ₀) a b i = thetaKL (qE θ₀) a b (a + b - 2 * i) / deltaKL (qE θ₀) (a + b - 2 * i) := by
  have h' := h
  unfold qAdm Tri at h'
  have hcont : ContinuousAt (fun θ => thetaKL (qE θ) a b (a + b - 2 * i) / deltaKL (qE θ) (a + b - 2 * i)) θ₀ :=
    (continuousAt_thetaKL_root hθ₀ hr (by omega) (by omega) (by omega)).div (continuousAt_deltaKL_root hθ₀ hr _)
      (deltaKL_root_ne hθ₀ hr (by omega))
  refine eq_of_eventually_punctured (continuousAt_kapRec θ₀ i a b fun j hj => hθ₀.chebD_ne hr ?_) hcont ?_
  · exact le_trans hj (max_le (by omega) (by omega))
  · filter_upwards [eventually_generic θ₀ (a + b)] with θ hG
    exact kapRec_eq_theta _ hia hib fun j h1 h2 => hG.2.1 j h1 h2

/-- **A rung at the root of unity**: the Kauffman–Lins coefficient of the rung times its bubble coefficient is the
tetrahedral net over the theta net of the next rails with the channel. -/
theorem klCoef_mul_kapRec_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {b c a' g d f i : ℕ}
    (hA : KLAdm b c a' g d f i) (h1 : qAdm r b c (b + c - 2 * g))
    (h2 : qAdm r (b + c - 2 * g) a' (b + c - 2 * g + a' - 2 * d)) :
    klCoef (qE θ₀) b c a' g d f i * kapRec (qE θ₀) c b g =
      tetKL (qE θ₀) b c a' (b + c - 2 * g + a' - 2 * d) (b + c - 2 * g) (c + a' - 2 * f) /
        thetaKL (qE θ₀) (b + c - 2 * g) a' (b + c - 2 * g + a' - 2 * d) := by
  have hA' := hA
  simp only [KLAdm, le_min_iff] at hA'
  have h1' := h1
  unfold qAdm Tri at h1'
  have hcb : qAdm r c b (c + b - 2 * g) := by rw [show c + b = b + c by ring]; exact qAdm_swap12 h1
  unfold klCoef
  simp only [hA, ↓reduceIte]
  rw [kapRec_root hθ₀ hr (by omega) (by omega) hcb, show c + b - 2 * g = b + c - 2 * g by omega,
    thetaKL_comm12 (qE θ₀) c b]
  have n1 := thetaKL_root_ne' hθ₀ hr h1
  have n2 := thetaKL_root_ne' hθ₀ hr h2
  have n3 := deltaKL_root_ne hθ₀ hr (n := b + c - 2 * g) (by omega)
  field_simp

/-- A rung at the root of unity, with the triads named by their colours (bubble on the first two blocks in the
reversed order). -/
theorem klCoef_mul_kapRec_rung_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c e d f d' A₁ X A₃ : ℕ}
    (he : 2 * e + A₁ = a + b) (hd : 2 * d + X = A₁ + c) (hf : 2 * f + A₃ = b + c) (hd' : 2 * d' + X = a + A₃)
    (h1 : qAdm r a b A₁) (h2 : qAdm r A₁ c X) (h3 : qAdm r b c A₃) (h4 : qAdm r a A₃ X) :
    klCoef (qE θ₀) a b c e d f d' * kapRec (qE θ₀) b a e = tetKL (qE θ₀) a b c X A₁ A₃ / thetaKL (qE θ₀) A₁ c X := by
  have tr : ∀ {u v w : ℕ}, qAdm r u v w → IsTriad u v w := fun h => by unfold qAdm Tri at h; unfold IsTriad; omega
  have hA := klAdm_of_rung he hd hf hd' (tr h1) (tr h2) (tr h3) (tr h4)
  have e1 : a + b - 2 * e = A₁ := by omega
  have e2 : A₁ + c - 2 * d = X := by omega
  have e3 : b + c - 2 * f = A₃ := by omega
  have key := klCoef_mul_kapRec_root hθ₀ hr hA (by rw [e1]; exact h1) (by rw [e1, e2]; exact h2)
  rwa [e1, e2, e3] at key

/-- A rung at the root of unity, bubble on the first two blocks in their order. -/
theorem klCoef_mul_kapRec_rung_root' (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c e d f d' A₁ X A₃ : ℕ}
    (he : 2 * e + A₁ = a + b) (hd : 2 * d + X = A₁ + c) (hf : 2 * f + A₃ = b + c) (hd' : 2 * d' + X = a + A₃)
    (h1 : qAdm r a b A₁) (h2 : qAdm r A₁ c X) (h3 : qAdm r b c A₃) (h4 : qAdm r a A₃ X) :
    klCoef (qE θ₀) a b c e d f d' * kapRec (qE θ₀) a b e = tetKL (qE θ₀) a b c X A₁ A₃ / thetaKL (qE θ₀) A₁ c X := by
  rw [kapRec_comm]
  exact klCoef_mul_kapRec_rung_root hθ₀ hr he hd hf hd' h1 h2 h3 h4

/-- **The ladder coefficient at the root of unity** is the product over the five rungs of the tetrahedral net of the
rung over the theta net of the next rails with the channel. -/
theorem net15jLadderKL_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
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
    net15jLadderKL (aHalf θ₀) J I i d₀ d₁ d₂ d₃ =
      (tetKL (qE θ₀) (I 1) (J {0, 2, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i) (J {2, 3, 4}) (J {0, 1, 2}) / thetaKL (qE θ₀) (J {2, 3, 4}) (I 3) (J {0, 1, 2} + I 1 - 2 * i)) *
      (tetKL (qE θ₀) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 0) (I 3) / thetaKL (qE θ₀) (I 0) (J {0, 1, 4}) (J {0, 1, 2} + I 1 - 2 * i)) *
      (tetKL (qE θ₀) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i) (I 2) (I 0) / thetaKL (qE θ₀) (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i)) *
      (tetKL (qE θ₀) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i) (I 4) (I 2) / thetaKL (qE θ₀) (I 4) (J {0, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i)) *
      (tetKL (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) (J {0, 1, 2} + I 1 - 2 * i) (I 1) (I 4) / thetaKL (qE θ₀) (I 1) (J {0, 1, 2}) (J {0, 1, 2} + I 1 - 2 * i)) := by
  obtain ⟨x, hx⟩ : ∃ x, J {0, 1, 2} + I 1 - 2 * i = x := ⟨_, rfl⟩
  rw [hx] at l0 l1 l2 l3 l4 ⊢
  have L0 : 2 * i + x = I 1 + J {0, 1, 2} := by omega
  have L1 : 2 * d₀ + x = J {2, 3, 4} + I 3 := by omega
  have L2 : 2 * d₁ + x = I 0 + J {0, 1, 4} := by omega
  have L3 : 2 * d₂ + x = I 2 + J {1, 2, 3} := by omega
  have L4 : 2 * d₃ + x = I 4 + J {0, 3, 4} := by omega
  clear t0 t1 t2 t3 t4 hx
  have r0 : klCoef (qE θ₀) (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀ ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i * kapRec (qE θ₀) (J {0, 2, 4}) (I 1) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) =
      tetKL (qE θ₀) (I 1) (J {0, 2, 4}) (I 3) x (J {2, 3, 4}) (J {0, 1, 2}) / thetaKL (qE θ₀) (J {2, 3, 4}) (I 3) x := by
    have u := q1b; have v := q3t; unfold qAdm Tri at u v
    exact klCoef_mul_kapRec_rung_root hθ₀ hr (by omega) (by omega) (by omega) (by omega) (qAdm_perm_321 q1b) (qAdm_swap12 l1) (qAdm_perm_132 q3t) (qAdm_swap12 l0)
  have r1 : klCoef (qE θ₀) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₁ ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) d₀ * kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) =
      tetKL (qE θ₀) (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) x (I 0) (I 3) / thetaKL (qE θ₀) (I 0) (J {0, 1, 4}) x := by
    have u := q0b; have v := q3b; unfold qAdm Tri at u v
    exact klCoef_mul_kapRec_rung_root hθ₀ hr (by omega) (by omega) (by omega) (by omega) (qAdm_swap12 q0b) (qAdm_swap12 l2) (q3b) (qAdm_swap12 l1)
  have r2 : klCoef (qE θ₀) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₂ ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) d₁ * kapRec (qE θ₀) (J {0, 1, 4}) (J {1, 3, 4}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) =
      tetKL (qE θ₀) (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) x (I 2) (I 0) / thetaKL (qE θ₀) (I 2) (J {1, 2, 3}) x := by
    have u := q2b; have v := q0t; unfold qAdm Tri at u v
    exact klCoef_mul_kapRec_rung_root' hθ₀ hr (by omega) (by omega) (by omega) (by omega) (q2b) (l3) (qAdm_swap12 q0t) (l2)
  have r3 : klCoef (qE θ₀) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₃ ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) d₂ * kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) =
      tetKL (qE θ₀) (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) x (I 4) (I 2) / thetaKL (qE θ₀) (I 4) (J {0, 3, 4}) x := by
    have u := q4b; have v := q2t; unfold qAdm Tri at u v
    exact klCoef_mul_kapRec_rung_root hθ₀ hr (by omega) (by omega) (by omega) (by omega) (qAdm_swap12 q4b) (qAdm_swap12 l4) (q2t) (qAdm_swap12 l3)
  have r4 : klCoef (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) i ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) d₃ * kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) =
      tetKL (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) x (I 1) (I 4) / thetaKL (qE θ₀) (I 1) (J {0, 1, 2}) x := by
    have u := q1t; have v := q4t; unfold qAdm Tri at u v
    exact klCoef_mul_kapRec_rung_root' hθ₀ hr (by omega) (by omega) (by omega) (by omega) (q1t) (qAdm_swap12 l0) (qAdm_swap12 q4t) (l4)
  simp only [net15jLadderKL, aHalf_sq]
  rw [r0, r1, r2, r3, r4]

end root

end Lightlike.TV
