import Lightlike.TuraevViro.CraneYetterNet15jTwistRoot
import Lightlike.TuraevViro.CraneYetter

/-!
# The prefactor of the Crane–Yetter vertex is the twist phase of the reversed colouring

The closed form `cyVertexLoc` of the vertex carries the prefactor `(-1)^s A^P` (`A = qHalf r`, `cyPrefactor`). The
reversal `0 ↔ 4, 1 ↔ 3` of the five local vertices acts on a colouring by `revJ`, `revI`; it keeps the ten triads of the
15j network (`net15jAdmissible_rev`). At `a = aHalf (-(π/r)) = A⁻¹` (`coe_aHalf_neg_pi_div`) the prefactor is the twist
phase `net15jTwist` of the reversed colouring (`cyPrefactor_eq_net15jTwist_rev`): each twist eigenvalue is
`(-1)^i A^{(m(m+2) + b(b+2) - c(c+2))/2}` (`twistEig_eq_zpow`), the four exponents add up to `P`, and the four signs
to `s` modulo `2`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The faces of the reversed colouring: `0 ↔ 4`, `1 ↔ 3`. -/
def revJ (J : Finset (Fin 5) → ℕ) : Finset (Fin 5) → ℕ := fun F => J (F.map Fin.revPerm.toEmbedding)

/-- The tetrahedra of the reversed colouring: `0 ↔ 4`, `1 ↔ 3`. -/
def revI (I : Fin 5 → ℕ) : Fin 5 → ℕ := fun k => I (Fin.rev k)

section rev

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

@[simp] lemma revJ_012 : revJ J {0, 1, 2} = J {2, 3, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_013 : revJ J {0, 1, 3} = J {1, 3, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_014 : revJ J {0, 1, 4} = J {0, 3, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_023 : revJ J {0, 2, 3} = J {1, 2, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_024 : revJ J {0, 2, 4} = J {0, 2, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_034 : revJ J {0, 3, 4} = J {0, 1, 4} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_123 : revJ J {1, 2, 3} = J {1, 2, 3} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_124 : revJ J {1, 2, 4} = J {0, 2, 3} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_134 : revJ J {1, 3, 4} = J {0, 1, 3} := by unfold revJ; congr 1; decide
@[simp] lemma revJ_234 : revJ J {2, 3, 4} = J {0, 1, 2} := by unfold revJ; congr 1; decide

@[simp] lemma revI_0 : revI I 0 = I 4 := rfl
@[simp] lemma revI_1 : revI I 1 = I 3 := rfl
@[simp] lemma revI_2 : revI I 2 = I 2 := rfl
@[simp] lemma revI_3 : revI I 3 = I 1 := rfl
@[simp] lemma revI_4 : revI I 4 = I 0 := rfl

/-- **The reversal keeps the triads** of the 15j network. -/
theorem net15jAdmissible_rev (h : Net15jAdmissible J I) : Net15jAdmissible (revJ J) (revI I) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have sw : ∀ {x y z : ℕ}, IsTriad x y z → IsTriad y x z := fun h => by
    obtain ⟨a, b, c, d⟩ := h; exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [Net15jAdmissible, revJ_012, revJ_013, revJ_014, revJ_023, revJ_024, revJ_034, revJ_123, revJ_124,
    revJ_134, revJ_234, revI_0, revI_1, revI_2, revI_3, revI_4]
  exact ⟨sw h9, sw h4, sw h6, sw h2, sw h10, sw h3, sw h8, sw h7, sw h1, sw h5⟩

end rev

/-- The `A`-exponent `P` of the prefactor of `cyVertexLoc`. -/
noncomputable def cyPrefactorExp (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℤ :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let pr : ℕ → ℤ := fun x => ((x * (x + 2) : ℕ) : ℤ)
  (-pr (I 4) + pr (I 3) - pr (I 2) - pr (I 0) + pr (j 0 1 3) + pr (j 1 2 3) + pr (j 1 3 4) + pr (j 2 3 4)) / 2

/-- The sign exponent `s` of the prefactor of `cyVertexLoc`. -/
noncomputable def cyPrefactorSign (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℤ :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  (((j 1 2 3 : ℕ) + j 1 3 4 - I 0 : ℤ) + ((j 0 3 4 : ℕ) + j 0 2 3 - I 1 : ℤ) +
    ((j 2 3 4 : ℕ) + j 0 2 4 - I 1 : ℤ) + ((j 0 1 3 : ℕ) + j 0 3 4 - I 2 : ℤ) +
    ((j 0 2 4 : ℕ) + j 0 1 2 - I 3 : ℤ) + ((j 0 1 2 : ℕ) + j 0 2 3 - I 4 : ℤ)) / 2

/-- **The prefactor** `(-1)^s A^P` of the closed form `cyVertexLoc`, `A = qHalf r`. -/
noncomputable def cyPrefactor (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℂ :=
  (-1 : ℂ) ^ cyPrefactorSign J I * qHalf r ^ cyPrefactorExp J I

/-- The crossing parameter at the root angle `-π/r` is `A⁻¹`, `A = qHalf r`. -/
lemma coe_aHalf_neg_pi_div (r : ℕ) : ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ) = (qHalf r)⁻¹ := by
  rw [aHalf, coe_qE, qHalf, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- **The twist eigenvalue as a power**: `λ(m, b; i) = (-1)^i (a⁻¹)^{(m+2) i - (m - 2i)(b - i)}`. -/
lemma twistEig_eq_zpow {k : Type*} [Field k] (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    twistEig a m b i =
      (-1 : k) ^ (i : ℤ) * ((a : k)⁻¹) ^ (((m : ℤ) + 2) * i - ((m : ℤ) - 2 * i) * ((b : ℤ) - i)) := by
  have hx : ((a : k)⁻¹) ≠ 0 := inv_ne_zero a.ne_zero
  obtain ⟨p, rfl⟩ : ∃ p, m = i + p := ⟨m - i, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, b = i + n := ⟨b - i, by omega⟩
  have e : (((i + p : ℕ) : ℤ) + 2) * i - (((i + p : ℕ) : ℤ) - 2 * i) * (((i + n : ℕ) : ℤ) - i) =
      (((i + p + 2) * i + i * n : ℕ) : ℤ) - ((p * n : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_sub₀ hx, zpow_natCast, zpow_natCast, zpow_natCast, twistEig, show i + p - i = p by omega,
    show i + n - i = n by omega]
  rw [show (a : k) = ((a : k)⁻¹)⁻¹ from (inv_inv _).symm, inv_inv]
  generalize (a : k)⁻¹ = x at hx ⊢
  rw [neg_pow, mul_pow, inv_pow, pow_add, pow_add, ← inv_pow, ← pow_mul, ← pow_mul]
  field_simp
  have hc : (1 / x) ^ (p * n) * x ^ (p * n) = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hx, one_pow]
  linear_combination ((x ^ i * x ^ p * x ^ 2) ^ i * x ^ (i * n)) * hc

/-- Four monomials in two nonzero numbers multiply exponentwise. -/
private lemma zpow_four {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (a b c d e f g h : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) * (x ^ e * y ^ f)⁻¹ * (x ^ g * y ^ h) =
      x ^ (a + c - e + g) * y ^ (b + d - f + h) := by
  simp only [zpow_add₀ hx, zpow_sub₀ hx, zpow_add₀ hy, zpow_sub₀ hy]
  field_simp

/-- The parity of the sign exponent, on plain colours: from the parities of the ten triads and the four arms. -/
private lemma sign_parity {A B C D E F G H i j I0 I1 I2 I3 I4 n0 n1 n2 n4 : ℕ}
    (p1 : (A + G + I4) % 2 = 0) (p2 : (B + D + I2) % 2 = 0) (p3 : (B + E + I4) % 2 = 0)
    (p4 : (C + F + I2) % 2 = 0) (p5 : (D + G + I1) % 2 = 0) (p6 : (E + F + I0) % 2 = 0)
    (p7 : (H + A + I3) % 2 = 0) (p8 : (j + H + I1) % 2 = 0) (p9 : (i + j + I0) % 2 = 0)
    (p10 : (i + C + I3) % 2 = 0)
    (e0 : 2 * n0 + I4 = E + B) (e2 : 2 * n2 + I2 = F + C) (e1 : 2 * n1 + I3 = C + i) (e4 : 2 * n4 + I0 = j + i) :
    Even ((((E : ℕ) + F - I0 : ℤ) + ((D : ℕ) + G - I1 : ℤ) + ((j : ℕ) + H - I1 : ℤ) + ((B : ℕ) + D - I2 : ℤ) +
      ((H : ℕ) + A - I3 : ℤ) + ((A : ℕ) + G - I4 : ℤ)) / 2 - ((n0 : ℤ) + n2 - n1 + n4)) :=
  Int.even_iff.2 (by omega)

/-- **The prefactor of the vertex is the twist phase of the reversed colouring**: at `a = aHalf (-(π/r)) = A⁻¹`,
`(-1)^s A^P = λ · λ · λ⁻¹ · λ` on the reversed colouring, for every colouring with the triads of the 15j network. -/
theorem cyPrefactor_eq_net15jTwist_rev (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (h : Net15jAdmissible J I) :
    cyPrefactor r J I = net15jTwist (aHalf (-(Real.pi / r))) (revJ J) (revI I) := by
  have sw : ∀ {x y z : ℕ}, IsTriad x y z → IsTriad y x z := fun h => by
    obtain ⟨a, b, c, d⟩ := h; exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have a0 := (sw h3).arms
  have a2 := (sw h4).arms
  have a1 := (sw h10).arms
  have a4 := (sw h9).arms
  have hs : Even (cyPrefactorSign J I - ((((J {1, 2, 3} + J {0, 1, 3} - I 4) / 2 : ℕ) : ℤ) +
      (((J {1, 3, 4} + J {0, 1, 4} - I 2) / 2 : ℕ) : ℤ) - (((J {0, 1, 4} + J {1, 2, 4} - I 3) / 2 : ℕ) : ℤ) +
      (((J {2, 3, 4} + J {1, 2, 4} - I 0) / 2 : ℕ) : ℤ))) :=
    sign_parity h1.2.2.2 h2.2.2.2 h3.2.2.2 h4.2.2.2 h5.2.2.2 h6.2.2.2 h7.2.2.2 h8.2.2.2 h9.2.2.2 h10.2.2.2
      a0.1 a2.1 a1.1 a4.1
  have e0 := congrArg (Nat.cast (R := ℤ)) a0.1
  have e2 := congrArg (Nat.cast (R := ℤ)) a2.1
  have e1 := congrArg (Nat.cast (R := ℤ)) a1.1
  have e4 := congrArg (Nat.cast (R := ℤ)) a4.1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at e0 e2 e1 e4
  have hA : qHalf r ≠ 0 := qHalf_ne_zero r
  have hm : (-1 : ℂ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  unfold net15jTwist
  simp only [revJ_012, revJ_013, revJ_023, revJ_034, revJ_123, revJ_134, revI_0, revI_1, revI_2, revI_4]
  rw [twistEig_eq_zpow _ a0.2.1 a0.2.2, twistEig_eq_zpow _ a2.2.1 a2.2.2, twistEig_eq_zpow _ a1.2.2 a1.2.1,
    twistEig_eq_zpow _ a4.2.1 a4.2.2, coe_aHalf_neg_pi_div, inv_inv, zpow_four hm hA, cyPrefactor]
  generalize (((J {1, 2, 3} + J {0, 1, 3} - I 4) / 2 : ℕ) : ℤ) = n0 at hs e0 ⊢
  generalize (((J {1, 3, 4} + J {0, 1, 4} - I 2) / 2 : ℕ) : ℤ) = n2 at hs e2 ⊢
  generalize (((J {0, 1, 4} + J {1, 2, 4} - I 3) / 2 : ℕ) : ℤ) = n1 at hs e1 ⊢
  generalize (((J {2, 3, 4} + J {1, 2, 4} - I 0) / 2 : ℕ) : ℤ) = n4 at hs e4 ⊢
  congr 1
  · rw [show cyPrefactorSign J I = (n0 + n2 - n1 + n4) + (cyPrefactorSign J I - (n0 + n2 - n1 + n4)) by ring,
      zpow_add₀ hm, hs.neg_one_zpow, mul_one]
  · congr 1
    unfold cyPrefactorExp
    simp only []
    apply Int.ediv_eq_of_eq_mul_right two_ne_zero
    push_cast
    linear_combination (-((I 4 : ℤ) + J {1, 2, 3} + J {0, 1, 3} - 2 * n0 + 2)) * e0 +
      (-((I 2 : ℤ) + J {1, 3, 4} + J {0, 1, 4} - 2 * n2 + 2)) * e2 +
      ((I 3 : ℤ) + J {1, 2, 4} + J {0, 1, 4} - 2 * n1 + 2) * e1 +
      (-((I 0 : ℤ) + J {2, 3, 4} + J {1, 2, 4} - 2 * n4 + 2)) * e4

end Lightlike.TV
