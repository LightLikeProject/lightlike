import Mathlib

/-!
# Levi's convolution and the iterated remainders

For kernels `P, Q : ℝ → X → X → ℝ` on a finite measure space `(X, μ)` the time–space convolution is
`(P # Q)(t, x, y) = ∫₀ᵗ ∫_X P(t − s, x, z) Q(s, z, y) dμ(z) ds` (`Lightlike.levi_conv`). If `|P(τ)| ≤ a τ^α` and
`|Q(s)| ≤ b s^β` on `(0, 1]` with `α, β ≥ 0`, then `|(P # Q)(t)| ≤ a b μ(X) t^{α + β + 1}/(β + 1)`
(`Lightlike.abs_levi_conv_le`). The iterated remainders `r^{(k+1)} = r # r^{(k)}` of a remainder with `|r(τ)| ≤ a τ^α`
satisfy `|r^{(k)}(t)| ≤ a^{k+1} μ(X)^k t^{(k+1)α + k}/k!` (`Lightlike.abs_levi_iter_le`), so the Volterra series
`Σ_k (−1)^k r^{(k)}` converges absolutely and uniformly on `(0, 1] × X × X` (Liu Bo, *Note on Global Analysis on
Manifolds*, Lemma 3.2.4, (3.2.28), printed p. 114, read; the toy model Thm 3.2.2, (3.2.13)–(3.2.16), p. 112).
No measurability is needed for these bounds: `|∫ f| ≤ ∫ |f|` always holds for the Bochner integral.
-/

open Set Filter MeasureTheory intervalIntegral Nat

noncomputable section

namespace Lightlike

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- **Levi's convolution** `(P # Q)(t, x, y) = ∫₀ᵗ ∫_X P(t − s, x, z) Q(s, z, y) dμ(z) ds`. -/
def levi_conv (P Q : ℝ → X → X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ z, P (t - s) x z * Q s z y ∂μ

/-- **The iterated remainders** `r^{(0)} = r`, `r^{(k+1)} = r # r^{(k)}`. -/
def levi_iter (R : ℝ → X → X → ℝ) : ℕ → ℝ → X → X → ℝ
  | 0 => R
  | k + 1 => levi_conv μ R (levi_iter R k)

/-- Almost every real number differs from a given one. -/
theorem ae_ne_real (t : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
  rw [ae_iff]; simp

variable [IsFiniteMeasure μ]

/-- **The bound of a convolution**: `|(P # Q)(t)| ≤ a b μ(X) t^{α + β + 1}/(β + 1)` for `t ∈ (0, 1]`. -/
theorem abs_levi_conv_le {P Q : ℝ → X → X → ℝ} {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hP : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x z, |P τ x z| ≤ a * τ ^ α)
    (hQ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ b * s ^ β) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, |levi_conv μ P Q t x y| ≤ a * b * (μ univ).toReal * t ^ (α + β + 1) / (β + 1) := by
  intro t ht x y
  have ht0 : 0 < t := ht.1
  set V := (μ univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- the inner integral
  have hin : ∀ s ∈ Ioo (0 : ℝ) t, |∫ z, P (t - s) x z * Q s z y ∂μ| ≤ a * b * V * t ^ α * s ^ β := by
    intro s hs
    have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have hpt : ∀ z, |P (t - s) x z * Q s z y| ≤ a * (t - s) ^ α * (b * s ^ β) := fun z => by
      rw [abs_mul]
      exact mul_le_mul (hP _ hts x z) (hQ s hs1 z y) (abs_nonneg _)
        (mul_nonneg ha (Real.rpow_nonneg hts.1.le _))
    calc |∫ z, P (t - s) x z * Q s z y ∂μ| ≤ ∫ z, |P (t - s) x z * Q s z y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, a * (t - s) ^ α * (b * s ^ β) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall hpt)
      _ = a * (t - s) ^ α * (b * s ^ β) * V := by
          rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ a * t ^ α * (b * s ^ β) * V := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ ha) (mul_nonneg hb (Real.rpow_nonneg hs.1.le _))) hV0
          exact Real.rpow_le_rpow hts.1.le (by linarith [hs.1]) hα
      _ = a * b * V * t ^ α * s ^ β := by ring
  have hint : IntervalIntegrable (fun s => a * b * V * t ^ α * s ^ β) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β)).const_mul _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht0.le
    (f := fun s => ∫ z, P (t - s) x z * Q s z y ∂μ) (g := fun s => a * b * V * t ^ α * s ^ β)
    ((ae_ne_real t).mono fun s hst hs => by
      rw [Real.norm_eq_abs]; exact hin s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩) hint
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < β)),
    Real.zero_rpow (by linarith : β + 1 ≠ 0), sub_zero, Real.rpow_add ht0, Real.rpow_add ht0,
    Real.rpow_add ht0, Real.rpow_one]
  ring

/-- **The iterated remainders decay like `1/k!`**: `|r^{(k)}(t)| ≤ a^{k+1} μ(X)^k t^{(k+1)α + k}/k!`. -/
theorem abs_levi_iter_le {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α) (k : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y,
      |levi_iter μ R k t x y| ≤ a ^ (k + 1) * (μ univ).toReal ^ k / k ! * t ^ ((k + 1 : ℕ) * α + k) := by
  set V := (μ univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  induction k with
  | zero =>
    intro t ht x y
    simp only [levi_iter, zero_add, pow_one, pow_zero, factorial_zero, Nat.cast_one, div_one, mul_one,
      CharP.cast_eq_zero, add_zero, one_mul]
    exact hR t ht x y
  | succ k ih =>
    intro t ht x y
    have ht0 : 0 < t := ht.1
    have hb : 0 ≤ a ^ (k + 1) * V ^ k / k ! := by positivity
    have hβ : 0 ≤ ((k + 1 : ℕ) : ℝ) * α + k := by positivity
    have h := abs_levi_conv_le μ ha hb hα hβ hR
      (fun s hs z y => by
        have := ih s hs z y
        calc _ ≤ _ := this
          _ = a ^ (k + 1) * V ^ k / k ! * s ^ (((k + 1 : ℕ) : ℝ) * α + k) := by rfl) t ht x y
    simp only [levi_iter]
    refine h.trans ?_
    have hfac : ((k + 1 : ℕ) ! : ℝ) = (k + 1) * k ! := by push_cast [Nat.factorial_succ]; ring
    have hk1 : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) * α + k + 1 := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * α := by positivity
      linarith
    have hexp : α + (((k + 1 : ℕ) : ℝ) * α + k) + 1 = ((k + 1 + 1 : ℕ) : ℝ) * α + ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) * α + k + 1 := by linarith [hk1]
    have htp : 0 ≤ t ^ (((k + 1 + 1 : ℕ) : ℝ) * α + ((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg ht0.le _
    have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hcoef : a * (a ^ (k + 1) * V ^ k / k !) * V / (((k + 1 : ℕ) : ℝ) * α + k + 1) ≤
        a ^ (k + 1 + 1) * V ^ (k + 1) / ((k + 1 : ℕ) !) := by
      rw [hfac, show a * (a ^ (k + 1) * V ^ k / (k ! : ℝ)) * V = a ^ (k + 1 + 1) * V ^ (k + 1) / (k ! : ℝ) by ring,
        div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    calc a * (a ^ (k + 1) * V ^ k / k !) * V * t ^ (((k + 1 + 1 : ℕ) : ℝ) * α + ((k + 1 : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * α + k + 1)
        = a * (a ^ (k + 1) * V ^ k / k !) * V / (((k + 1 : ℕ) : ℝ) * α + k + 1) *
            t ^ (((k + 1 + 1 : ℕ) : ℝ) * α + ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ a ^ (k + 1 + 1) * V ^ (k + 1) / ((k + 1 : ℕ) !) *
            t ^ (((k + 1 + 1 : ℕ) : ℝ) * α + ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcoef htp

end Lightlike
