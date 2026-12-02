import Lightlike.Spacetime.EnergyConditions

/-!
# When a scalar field violates the weak energy condition

For a Klein–Gordon field with potential `V` at a point, `T = dφ ⊗ dφ − (½ g⁻¹(dφ, dφ) + V) g` (`scalarT`) on a
four-dimensional Lorentzian vector space (signature `(−, +, +, +)`):

`scalar_violates_weak_iff`: **`T` violates the weak energy condition iff `V + ½ |g⁻¹(dφ, dφ)| < 0`.**

In a Lorentz frame with `v` timelike, `T(v, v) = (dφ v)² − (½ X + V) g(v, v)` with `X = g⁻¹(dφ, dφ)`. The bound
`(dφ v)² ≥ g(v, v) X` for timelike `v` when `X ≤ 0` (the reverse Cauchy–Schwarz inequality, `rev_cs`) gives
`T(v, v) ≥ −g(v, v) (V + ½ |X|)`, so the condition is necessary; it is sufficient by explicit timelike witnesses: `v`
along the dual of `dφ` when `dφ` is timelike, `v` with `dφ(v) = 0` when `dφ` is spacelike, and, when `dφ` is null and
nonzero, a family of timelike `v` approaching the null direction of `dφ` (the infimum `V` is not attained).

This is the general form of the trust check `scalar_negative_potential_violates_weak` (the case `dφ = 0`): a negative
potential violates the weak condition exactly where `½ |g⁻¹(dφ, dφ)| < −V`.
-/

open Module

noncomputable section

namespace Lightlike

/-! ## The real inequalities in a Lorentz frame -/

/-- **Reverse Cauchy–Schwarz in signature `(−, +, +, +)`**: for `v` timelike (`v₀² > |v⃗|²`),
`(v₀ c₀ + v⃗·c⃗)² ≥ (v₀² − |v⃗|²)(c₀² − |c⃗|²)`. -/
lemma rev_cs (v0 v1 v2 v3 c0 c1 c2 c3 : ℝ) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 < v0 ^ 2) :
    (v0 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) * (c0 ^ 2 - (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)) ≤
      (v0 * c0 + (v1 * c1 + v2 * c2 + v3 * c3)) ^ 2 := by
  set a := v1 * c1 + v2 * c2 + v3 * c3
  set b := v1 ^ 2 + v2 ^ 2 + v3 ^ 2
  set c := c1 ^ 2 + c2 ^ 2 + c3 ^ 2
  have hcs : 0 ≤ b * c - a ^ 2 := by
    have : b * c - a ^ 2 = (v1 * c2 - v2 * c1) ^ 2 + (v1 * c3 - v3 * c1) ^ 2 + (v2 * c3 - v3 * c2) ^ 2 := by
      simp only [a, b, c]; ring
    rw [this]; positivity
  set Q := (v0 * c0 + a) ^ 2 - (v0 ^ 2 - b) * (c0 ^ 2 - c) with hQ
  have hid : b * Q = (b * c0 + a * v0) ^ 2 + (v0 ^ 2 - b) * (b * c - a ^ 2) := by simp only [hQ]; ring
  have hb : 0 ≤ b := by positivity
  rcases hb.lt_or_eq with hb | hb
  · have : 0 ≤ b * Q := by rw [hid]; have := mul_nonneg (by linarith : 0 ≤ v0 ^ 2 - b) hcs; positivity
    have hQ0 : 0 ≤ Q := nonneg_of_mul_nonneg_right (by linarith) hb
    linarith [hQ0]
  · have h1 : v1 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
    have h2 : v2 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
    have h3 : v3 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
    subst h1 h2 h3
    simp only [a, b, c] at *
    nlinarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3, sq_nonneg v0]

/-- **The lower bound**: for `v` timelike, `T(v, v) ≥ −g(v, v) (V + ½ |X|)`. -/
lemma scalar_lower_bound (v0 v1 v2 v3 c0 c1 c2 c3 Vp : ℝ) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 < v0 ^ 2) :
    (v0 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) * (Vp + |-c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)| / 2) ≤
      (v0 * c0 + (v1 * c1 + v2 * c2 + v3 * c3)) ^ 2 -
        ((1 / 2) * (-c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)) + Vp) * (-v0 ^ 2 + (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) := by
  have hcs := rev_cs v0 v1 v2 v3 c0 c1 c2 c3 hv
  have hq : 0 < v0 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by linarith
  rcases le_or_gt 0 (-c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)) with hX | hX
  · rw [abs_of_nonneg hX]; nlinarith [sq_nonneg (v0 * c0 + (v1 * c1 + v2 * c2 + v3 * c3))]
  · rw [abs_of_neg hX]; nlinarith

/-! ## The weak energy condition of a scalar field -/

section Scalar
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V]

/-- In a Lorentz frame `e` with `c i = dφ(eᵢ)`: `T(v, v) = (dφ v)² − (½ X + V) g(v, v)` with `X = Σ ηᵢᵢ cᵢ²`. -/
private lemma scalarT_apply {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : IsLorentzianForm 4 g) (e : Basis (Fin 4) ℝ V)
    (he : ∀ i j, g (e i) (e j) = eta 4 i j) (dφ : V →L[ℝ] ℝ) (Vp : ℝ) (v : V) :
    scalarT g hg dφ Vp v v = (∑ i, e.repr v i * dφ (e i)) ^ 2 -
      ((1 / 2) * (∑ i, etaDiag i * (dφ (e i) * dφ (e i))) + Vp) * (∑ i, etaDiag i * e.repr v i * e.repr v i) := by
  have hdv : dφ v = ∑ i, e.repr v i * dφ (e i) := by
    calc dφ v = dφ (∑ i, e.repr v i • e i) := by rw [e.sum_repr v]
      _ = ∑ i, e.repr v i * dφ (e i) := by rw [map_sum]; simp only [map_smul, smul_eq_mul]
  have htr : traceG g (dφ.smulRight dφ) hg.bilinForm_nondegenerate =
      ∑ i, etaDiag i * (dφ (e i) * dφ (e i)) := by
    rw [traceG_eq_sum g _ _ e he]
    simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  simp only [scalarT, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, htr, IsLorentzianForm.apply_eq_sum e he v v, ← hdv]
  ring

/-- **A Klein–Gordon field violates the weak energy condition exactly when `V + ½ |g⁻¹(dφ, dφ)| < 0`**, where
`g⁻¹(dφ, dφ) = tr_g(dφ ⊗ dφ)`. -/
theorem scalar_violates_weak_iff {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : IsLorentzianForm 4 g) (dφ : V →L[ℝ] ℝ) (Vp : ℝ) :
    ¬ WeakEC g (scalarT g hg dφ Vp) ↔
      Vp + |traceG g (dφ.smulRight dφ) hg.bilinForm_nondegenerate| / 2 < 0 := by
  obtain ⟨e, he⟩ := id hg
  have htr : traceG g (dφ.smulRight dφ) hg.bilinForm_nondegenerate =
      -dφ (e 0) ^ 2 + (dφ (e 1) ^ 2 + dφ (e 2) ^ 2 + dφ (e 3) ^ 2) := by
    rw [traceG_eq_sum g _ _ e he]
    simp [ContinuousLinearMap.smulRight_apply, Fin.sum_univ_four, etaDiag]
    ring
  rw [htr]
  set c0 := dφ (e 0); set c1 := dφ (e 1); set c2 := dφ (e 2); set c3 := dφ (e 3)
  have hT : ∀ v : V, scalarT g hg dφ Vp v v =
      (e.repr v 0 * c0 + (e.repr v 1 * c1 + e.repr v 2 * c2 + e.repr v 3 * c3)) ^ 2 -
        ((1 / 2) * (-c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)) + Vp) *
          (-e.repr v 0 ^ 2 + (e.repr v 1 ^ 2 + e.repr v 2 ^ 2 + e.repr v 3 ^ 2)) := fun v => by
    rw [scalarT_apply hg e he dφ Vp v]
    simp [Fin.sum_univ_four, etaDiag]
    ring
  have hgv : ∀ v : V, g v v = -e.repr v 0 ^ 2 + (e.repr v 1 ^ 2 + e.repr v 2 ^ 2 + e.repr v 3 ^ 2) := fun v => by
    rw [IsLorentzianForm.apply_eq_sum e he v v]
    simp [Fin.sum_univ_four, etaDiag]
    ring
  -- the vector with frame components `w`
  have hrep : ∀ w : Fin 4 → ℝ, e.repr (e.equivFun.symm w) = w := fun w => by
    ext i
    have := congrFun (e.equivFun.apply_symm_apply w) i
    rwa [Basis.equivFun_apply] at this
  set X := -c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) with hX
  constructor
  · -- necessity
    intro hW
    by_contra hge
    have hge : 0 ≤ Vp + |X| / 2 := le_of_not_gt hge
    apply hW
    intro v hv
    rw [hgv] at hv
    rw [hT]
    have hb := scalar_lower_bound (e.repr v 0) (e.repr v 1) (e.repr v 2) (e.repr v 3) c0 c1 c2 c3 Vp (by linarith)
    have hq : 0 ≤ e.repr v 0 ^ 2 - (e.repr v 1 ^ 2 + e.repr v 2 ^ 2 + e.repr v 3 ^ 2) := by linarith
    have := mul_nonneg hq hge
    linarith
  · -- sufficiency: a timelike witness with `T(v, v) < 0`
    intro hlt hW
    have key : ∀ w0 w1 w2 w3 : ℝ, -w0 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 0 →
        0 ≤ (w0 * c0 + (w1 * c1 + w2 * c2 + w3 * c3)) ^ 2 -
          ((1 / 2) * X + Vp) * (-w0 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2)) := fun w0 w1 w2 w3 hw => by
      have hr := hrep ![w0, w1, w2, w3]
      have h := hW (e.equivFun.symm ![w0, w1, w2, w3]) (by
        rw [hgv, hr]; simpa using hw)
      rw [hT, hr] at h
      simpa using h
    set s := c1 ^ 2 + c2 ^ 2 + c3 ^ 2 with hs
    rcases lt_trichotomy X 0 with hXn | hX0 | hXp
    · -- `dφ` timelike: `v` along the dual of `dφ`
      have h := key c0 (-c1) (-c2) (-c3) (by nlinarith)
      rw [abs_of_neg hXn] at hlt
      nlinarith
    · -- `dφ` null
      rw [hX0, abs_zero] at hlt
      by_cases hs0 : s = 0
      · have h := key 1 0 0 0 (by norm_num)
        nlinarith
      · have hsp : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
        have hc0 : c0 ^ 2 = s := by linarith
        set ε := min (1 / 2) (-Vp / s) with hε
        have hεp : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hsp)
        have hε1 : ε ≤ 1 / 2 := min_le_left _ _
        have hε2 : ε * s ≤ -Vp := by
          have := min_le_right (1 / 2 : ℝ) (-Vp / s)
          rw [← hε] at this
          calc ε * s ≤ -Vp / s * s := mul_le_mul_of_nonneg_right this hsp.le
            _ = -Vp := by field_simp
        have hc0' : c0 ^ 2 = c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by rw [hc0, hs]
        have hD : c0 * c0 + (-(1 - ε) * c1 * c1 + -(1 - ε) * c2 * c2 + -(1 - ε) * c3 * c3) = ε * s := by
          rw [hs]; linear_combination hc0'
        have hG : -c0 ^ 2 + ((-(1 - ε) * c1) ^ 2 + (-(1 - ε) * c2) ^ 2 + (-(1 - ε) * c3) ^ 2) =
            -(ε * (2 - ε)) * s := by
          rw [hs]; linear_combination (-1 : ℝ) * hc0'
        have hneg : -(ε * (2 - ε)) * s < 0 := by
          have : 0 < ε * (2 - ε) := mul_pos hεp (by linarith)
          nlinarith
        have h := key c0 (-(1 - ε) * c1) (-(1 - ε) * c2) (-(1 - ε) * c3) (by rw [hG]; exact hneg)
        rw [hD, hG, hX0] at h
        have h1 : ε * s + Vp * (2 - ε) < 0 := by nlinarith
        have h2 : ε * s * (ε * s + Vp * (2 - ε)) < 0 := mul_neg_of_pos_of_neg (mul_pos hεp hsp) h1
        nlinarith
    · -- `dφ` spacelike: `v` with `dφ(v) = 0`
      have hsc : c0 ^ 2 < s := by linarith
      have hsp : 0 < s := by nlinarith [sq_nonneg c0]
      have h := key s (-c0 * c1) (-c0 * c2) (-c0 * c3) (by nlinarith [sq_nonneg c0])
      rw [abs_of_pos hXp] at hlt
      nlinarith [mul_pos hsp (by linarith : (0 : ℝ) < s - c0 ^ 2)]

/-- **Non-vacuity of the dichotomy**: at a point with `dφ = 0` a negative potential violates the weak condition (the
former trust check `scalar_negative_potential_violates_weak`), recovered from `scalar_violates_weak_iff`. -/
theorem scalar_zero_violates_weak_iff {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : IsLorentzianForm 4 g) (Vp : ℝ) :
    ¬ WeakEC g (scalarT g hg 0 Vp) ↔ Vp < 0 := by
  rw [scalar_violates_weak_iff hg 0 Vp]
  have h00 : traceG g ((0 : V →L[ℝ] ℝ).smulRight (0 : V →L[ℝ] ℝ)) hg.bilinForm_nondegenerate = 0 := by
    obtain ⟨e, he⟩ := id hg
    rw [traceG_eq_sum g _ _ e he]
    simp
  rw [h00]; simp

end Scalar

end Lightlike
