import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffSym
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairing
import Lightlike.Lorentz.SL2ROddPlancherel.OddClaimStep

/-!
# The pairing of a block profile with a matrix coefficient, step by step

`pairO m n F = ∫_{ξ>0} F(ξ) conj(Φ_{m,n}(ξ)) sinh ξ dξ`.  For a profile `F` of closed form and a ladder step of it
(raising or lowering, in either index), the pairing with the matrix coefficient of the next `K`-type is a constant
times the pairing with the previous one, by the adjointness of the ladders (`integral_Ioi_ladUp_mul_conj`) and the ladder
relations of the coefficients: for `a = n + ε/2`, `b = -(m + ε/2)`,

* `ladUp a b`: `pairO m (n+1) = -conj(s + n + 1 + ε) · pairO m n`;
* `ladDown a b`: `pairO m (n-1) = conj(s - n + 1) · pairO m n`;
* `ladUp b a`: `pairO (m-1) n = (s - m + 1) · pairO m n`;
* `ladDown b a`: `pairO (m+1) n = -(s + m + 1 + ε) · pairO m n`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

variable (ε : ℤ) (ν : ℝ)

/-- The pairing of a profile with the matrix coefficient `Φ_{m,n}` on `(0, ∞)` for `sinh ξ dξ`. -/
def pairO (m n : ℤ) (F : ℝ → ℂ) : ℂ :=
  ∫ ξ in Ioi (0 : ℝ), F ξ * (starRingEnd ℂ) (mcoefO ε ν m n ξ) * (Real.sinh ξ : ℂ)

lemma continuous_mcoefO (m n : ℤ) : Continuous (mcoefO ε ν m n) :=
  (differentiable_mcoefO ε ν m n).continuous

lemma contDiff_one_mcoefO (m n : ℤ) : ContDiff ℝ 1 (mcoefO ε ν m n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_mcoefO ε ν m n, ?_⟩
  have : deriv (mcoefO ε ν m n) = fun ξ => ((weightExp ε ν - n) / 2) * mcoefO ε ν m (n + 1) ξ +
      ((weightExp ε ν + n + ε) / 2) * mcoefO ε ν m (n - 1) ξ :=
    funext fun ξ => (hasDerivAt_mcoefO ε ν m n ξ).deriv
  rw [this]
  exact (continuous_const.mul (continuous_mcoefO ε ν m (n + 1))).add
    (continuous_const.mul (continuous_mcoefO ε ν m (n - 1)))

lemma norm_mcoefO_le (m n : ℤ) (ξ : ℝ) :
    ‖mcoefO ε ν m n ξ‖ ≤ ‖weightL2 ε ν m‖ * ‖weightL2 ε ν n‖ := by
  unfold mcoefO
  refine (norm_inner_le_norm _ _).trans ?_
  rw [principalSeries_norm]

/-- A closed form vanishes beyond some radius. -/
lemma closed_zero_beyond {p : ℕ} {f : ℝ → ℂ} (h : Closed p f) : ∃ R : ℝ, ∀ ξ : ℝ, R < ξ → f ξ = 0 := by
  obtain ⟨F, -, hFf, B, hB, hBl⟩ := closed_ext h
  refine ⟨B, fun ξ hξ => ?_⟩
  rw [hFf ξ (lt_trans hB hξ)]
  exact hBl ξ hξ.le

lemma integrableOn_closed_mul_bdd {p : ℕ} {F : ℝ → ℂ} (hF : Closed p F) {Ψ : ℝ → ℂ}
    (hΨ : Continuous Ψ) :
    IntegrableOn (fun ξ => F ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
  obtain ⟨F', hF', hFf, B, hB, hBl⟩ := closed_ext hF
  have hc : Continuous fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ) :=
    (hF'.continuous.mul (Complex.continuous_conj.comp hΨ)).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)
  have h1 : IntegrableOn (fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (Ioc 0 B) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (Ioi B) := by
    refine (integrableOn_zero (μ := volume) (s := Ioi B)).congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    simp [hBl ξ (le_of_lt hξ)]
  have h3 : IntegrableOn (fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hB.le]
    exact h1.union h2
  exact h3.congr_fun (fun ξ hξ => by simp only [hFf ξ hξ]) measurableSet_Ioi

lemma integrableOn_conj_swap {F Ψ : ℝ → ℂ}
    (h : IntegrableOn (fun ξ => F ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (Ioi 0)) :
    IntegrableOn (fun ξ => Ψ ξ * (starRingEnd ℂ) (F ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
  have := (Complex.conjCLE.toContinuousLinearMap).integrable_comp h
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma tendsto_closed_mul {p : ℕ} {F : ℝ → ℂ} (hF : Closed p F) {Ψ : ℝ → ℂ} (hΨ : Continuous Ψ) :
    Tendsto (fun a => F a * (starRingEnd ℂ) (Ψ a) * (Real.sinh a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F', hF', hFf, B, hB, hBl⟩ := closed_ext hF
  have hc : Continuous fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ) :=
    (hF'.continuous.mul (Complex.continuous_conj.comp hΨ)).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)
  have h0 : Tendsto (fun ξ : ℝ => F' ξ * (starRingEnd ℂ) (Ψ ξ) * (Real.sinh ξ : ℂ)) (𝓝 0) (𝓝 0) := by
    have := hc.tendsto 0
    simpa using this
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [hFf a ha]

/-- **Raising `n`**: `pairO m (n+1) (ladUp_{a,b} F) = -conj(s + n + 1 + ε) · pairO m n F`. -/
theorem pairO_ladUp_n (m n : ℤ) {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F)
    (hF' : Closed p' (ladUp ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) F)) :
    pairO ε ν m (n + 1) (ladUp ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) F) =
      -(starRingEnd ℂ) (weightExp ε ν + ((n + 1 : ℤ) : ℂ) + ε) * pairO ε ν m n F := by
  obtain ⟨R, hR⟩ := closed_zero_beyond hF
  have ha : ((n + 1 : ℤ) : ℝ) + (ε : ℝ) / 2 = ((n : ℝ) + (ε : ℝ) / 2) + 1 := by push_cast; ring
  have hrel : ∀ ξ : ℝ, 0 < ξ → ladDown (((n : ℝ) + (ε : ℝ) / 2) + 1) (-((m : ℝ) + (ε : ℝ) / 2))
      (mcoefO ε ν m (n + 1)) ξ = -(weightExp ε ν + ((n + 1 : ℤ) : ℂ) + ε) * mcoefO ε ν m n ξ := by
    intro ξ hξ
    have := ladDown_mcoefO ε ν m (n + 1) hξ.ne'
    rw [ha] at this
    simpa using this
  have h2 : IntegrableOn (fun ξ => F ξ * (starRingEnd ℂ) (ladDown (((n : ℝ) + (ε : ℝ) / 2) + 1)
      (-((m : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m (n + 1)) ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun ξ : ℝ => -(starRingEnd ℂ) (weightExp ε ν + ((n + 1 : ℤ) : ℂ) + ε) *
        (F ξ * (starRingEnd ℂ) (mcoefO ε ν m n ξ) * (Real.sinh ξ : ℂ))) (Ioi 0) :=
      (integrableOn_closed_mul_bdd hF (continuous_mcoefO ε ν m n)).const_mul _
    refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [hrel ξ hξ, map_mul, map_neg]
    ring
  have key := integral_Ioi_ladUp_mul_conj ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2))
    (F := F) (G := mcoefO ε ν m (n + 1)) (R := R)
    ((closed_contDiffOn hF).of_le (by norm_cast)) ((contDiff_one_mcoefO ε ν m (n + 1)).contDiffOn)
    hR (tendsto_closed_mul hF (continuous_mcoefO ε ν m (n + 1)))
    (integrableOn_closed_mul_bdd hF' (continuous_mcoefO ε ν m (n + 1))) h2
  unfold pairO
  rw [key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  simp only [hrel ξ hξ, map_mul, map_neg]
  ring

lemma tendsto_bdd_mul_closed {p : ℕ} {F : ℝ → ℂ} (hF : Closed p F) {Ψ : ℝ → ℂ} (hΨ : Continuous Ψ) :
    Tendsto (fun a => Ψ a * (starRingEnd ℂ) (F a) * (Real.sinh a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Complex.continuous_conj.tendsto 0).comp (tendsto_closed_mul hF hΨ))
  simp only [map_zero] at h
  refine h.congr (fun a => ?_)
  simp only [Function.comp_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- **Lowering `n`**: `pairO m (n-1) (ladDown_{a,b} F) = conj(s - n + 1) · pairO m n F`. -/
theorem pairO_ladDown_n (m n : ℤ) {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F)
    (hF' : Closed p' (ladDown ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) F)) :
    pairO ε ν m (n - 1) (ladDown ((n : ℝ) + (ε : ℝ) / 2) (-((m : ℝ) + (ε : ℝ) / 2)) F) =
      (starRingEnd ℂ) (weightExp ε ν - n + 1) * pairO ε ν m n F := by
  obtain ⟨R, hR⟩ := closed_zero_beyond hF
  have ha : ((n - 1 : ℤ) : ℝ) + (ε : ℝ) / 2 = ((n : ℝ) + (ε : ℝ) / 2) - 1 := by push_cast; ring
  have hrel : ∀ ξ : ℝ, 0 < ξ → ladUp (((n : ℝ) + (ε : ℝ) / 2) - 1) (-((m : ℝ) + (ε : ℝ) / 2))
      (mcoefO ε ν m (n - 1)) ξ = (weightExp ε ν - n + 1) * mcoefO ε ν m n ξ := by
    intro ξ hξ
    have := ladUp_mcoefO ε ν m (n - 1) hξ.ne'
    rw [ha] at this
    simp only [sub_add_cancel] at this
    rw [this]; push_cast; ring
  have h1 : IntegrableOn (fun ξ => ladUp (((n : ℝ) + (ε : ℝ) / 2) - 1) (-((m : ℝ) + (ε : ℝ) / 2))
      (mcoefO ε ν m (n - 1)) ξ * (starRingEnd ℂ) (F ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun ξ : ℝ => (weightExp ε ν - n + 1) *
        (mcoefO ε ν m n ξ * (starRingEnd ℂ) (F ξ) * (Real.sinh ξ : ℂ))) (Ioi 0) :=
      (integrableOn_conj_swap (integrableOn_closed_mul_bdd hF (continuous_mcoefO ε ν m n))).const_mul _
    refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [hrel ξ hξ]
    ring
  have h2 := integrableOn_conj_swap (integrableOn_closed_mul_bdd hF' (continuous_mcoefO ε ν m (n - 1)))
  have key := integral_Ioi_ladUp_mul_conj_right (((n : ℝ) + (ε : ℝ) / 2) - 1)
    (-((m : ℝ) + (ε : ℝ) / 2)) (F := mcoefO ε ν m (n - 1)) (G := F) (R := R)
    ((contDiff_one_mcoefO ε ν m (n - 1)).contDiffOn) ((closed_contDiffOn hF).of_le (by norm_cast))
    hR (tendsto_bdd_mul_closed hF (continuous_mcoefO ε ν m (n - 1))) h1
    (by simpa only [sub_add_cancel] using h2)
  simp only [sub_add_cancel] at key
  have key' := congrArg (starRingEnd ℂ) key
  rw [← integral_conj, ← integral_conj] at key'
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at key'
  unfold pairO
  have eL : ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ) (ladUp (((n : ℝ) + (ε : ℝ) / 2) - 1)
      (-((m : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m (n - 1)) ξ) * F ξ * (Real.sinh ξ : ℂ) =
      (starRingEnd ℂ) (weightExp ε ν - n + 1) *
        ∫ ξ in Ioi (0 : ℝ), F ξ * (starRingEnd ℂ) (mcoefO ε ν m n ξ) * (Real.sinh ξ : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    simp only [hrel ξ hξ, map_mul]
    ring
  rw [← eL, key']
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  ring

/-- **Raising the second ladder index** (`b = -(m + ε/2)`, `m ↦ m - 1`):
`pairO (m-1) n (ladUp_{b,a} F) = (s - m + 1) · pairO m n F`. -/
theorem pairO_ladUp_m (m n : ℤ) {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F)
    (hF' : Closed p' (ladUp (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) F)) :
    pairO ε ν (m - 1) n (ladUp (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) F) =
      (weightExp ε ν - m + 1) * pairO ε ν m n F := by
  obtain ⟨R, hR⟩ := closed_zero_beyond hF
  have hb : -(((m - 1 : ℤ) : ℝ) + (ε : ℝ) / 2) = -((m : ℝ) + (ε : ℝ) / 2) + 1 := by push_cast; ring
  have hrel : ∀ ξ : ℝ, 0 < ξ → ladDown (-((m : ℝ) + (ε : ℝ) / 2) + 1) ((n : ℝ) + (ε : ℝ) / 2)
      (mcoefO ε ν (m - 1) n) ξ = (starRingEnd ℂ) (weightExp ε ν - m + 1) * mcoefO ε ν m n ξ := by
    intro ξ hξ
    have := ladDown_mcoefO_left ε ν (m - 1) n hξ.ne'
    rw [hb] at this
    simp only [sub_add_cancel] at this
    rw [this]; push_cast; ring_nf
  have h2 : IntegrableOn (fun ξ => F ξ * (starRingEnd ℂ) (ladDown (-((m : ℝ) + (ε : ℝ) / 2) + 1)
      ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν (m - 1) n) ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun ξ : ℝ => (weightExp ε ν - m + 1) *
        (F ξ * (starRingEnd ℂ) (mcoefO ε ν m n ξ) * (Real.sinh ξ : ℂ))) (Ioi 0) :=
      (integrableOn_closed_mul_bdd hF (continuous_mcoefO ε ν m n)).const_mul _
    refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [hrel ξ hξ, map_mul, Complex.conj_conj]
    ring
  have key := integral_Ioi_ladUp_mul_conj (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2)
    (F := F) (G := mcoefO ε ν (m - 1) n) (R := R)
    ((closed_contDiffOn hF).of_le (by norm_cast)) ((contDiff_one_mcoefO ε ν (m - 1) n).contDiffOn)
    hR (tendsto_closed_mul hF (continuous_mcoefO ε ν (m - 1) n))
    (integrableOn_closed_mul_bdd hF' (continuous_mcoefO ε ν (m - 1) n)) h2
  unfold pairO
  rw [key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  simp only [hrel ξ hξ, map_mul, Complex.conj_conj]
  ring

/-- **Lowering the second ladder index** (`m ↦ m + 1`):
`pairO (m+1) n (ladDown_{b,a} F) = -(s + m + 1 + ε) · pairO m n F`. -/
theorem pairO_ladDown_m (m n : ℤ) {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F)
    (hF' : Closed p' (ladDown (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) F)) :
    pairO ε ν (m + 1) n (ladDown (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) F) =
      -(weightExp ε ν + ((m + 1 : ℤ) : ℂ) + ε) * pairO ε ν m n F := by
  obtain ⟨R, hR⟩ := closed_zero_beyond hF
  have hb : -(((m + 1 : ℤ) : ℝ) + (ε : ℝ) / 2) = -((m : ℝ) + (ε : ℝ) / 2) - 1 := by push_cast; ring
  have hrel : ∀ ξ : ℝ, 0 < ξ → ladUp (-((m : ℝ) + (ε : ℝ) / 2) - 1) ((n : ℝ) + (ε : ℝ) / 2)
      (mcoefO ε ν (m + 1) n) ξ =
      -(starRingEnd ℂ) (weightExp ε ν + ((m + 1 : ℤ) : ℂ) + ε) * mcoefO ε ν m n ξ := by
    intro ξ hξ
    have := ladUp_mcoefO_left ε ν (m + 1) n hξ.ne'
    rw [hb] at this
    simp only [add_sub_cancel_right] at this
    exact this
  have h1 : IntegrableOn (fun ξ => ladUp (-((m : ℝ) + (ε : ℝ) / 2) - 1) ((n : ℝ) + (ε : ℝ) / 2)
      (mcoefO ε ν (m + 1) n) ξ * (starRingEnd ℂ) (F ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    have h : IntegrableOn (fun ξ : ℝ => -(starRingEnd ℂ) (weightExp ε ν + ((m + 1 : ℤ) : ℂ) + ε) *
        (mcoefO ε ν m n ξ * (starRingEnd ℂ) (F ξ) * (Real.sinh ξ : ℂ))) (Ioi 0) :=
      (integrableOn_conj_swap (integrableOn_closed_mul_bdd hF (continuous_mcoefO ε ν m n))).const_mul _
    refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [hrel ξ hξ]
    ring
  have h2 := integrableOn_conj_swap (integrableOn_closed_mul_bdd hF' (continuous_mcoefO ε ν (m + 1) n))
  have key := integral_Ioi_ladUp_mul_conj_right (-((m : ℝ) + (ε : ℝ) / 2) - 1)
    ((n : ℝ) + (ε : ℝ) / 2) (F := mcoefO ε ν (m + 1) n) (G := F) (R := R)
    ((contDiff_one_mcoefO ε ν (m + 1) n).contDiffOn) ((closed_contDiffOn hF).of_le (by norm_cast))
    hR (tendsto_bdd_mul_closed hF (continuous_mcoefO ε ν (m + 1) n)) h1
    (by simpa only [sub_add_cancel] using h2)
  simp only [sub_add_cancel] at key
  have key' := congrArg (starRingEnd ℂ) key
  rw [← integral_conj, ← integral_conj] at key'
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at key'
  unfold pairO
  have eL : ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ) (ladUp (-((m : ℝ) + (ε : ℝ) / 2) - 1)
      ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν (m + 1) n) ξ) * F ξ * (Real.sinh ξ : ℂ) =
      -(weightExp ε ν + ((m + 1 : ℤ) : ℂ) + ε) *
        ∫ ξ in Ioi (0 : ℝ), F ξ * (starRingEnd ℂ) (mcoefO ε ν m n ξ) * (Real.sinh ξ : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    simp only [hrel ξ hξ, map_mul, map_neg, Complex.conj_conj]
    ring
  rw [← eL, key']
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
