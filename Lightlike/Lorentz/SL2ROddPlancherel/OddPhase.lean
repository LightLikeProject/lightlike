import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddPhaseBase
import Lightlike.Lorentz.SL2ROddPlancherel.DiscreteMinusTie

/-!
# The `K`-diagonal intertwiner between the odd principal series at `ν` and at `-ν`

With `s = (iν - 2)/2` (`weightExp 1 ν`) and `s̄ = weightExp 1 (-ν)`, the unimodular numbers `c_k` (`oddNegPhase`) with
`c_0 = 1` and `c_{k+1} = c_k (s̄ - k)/(s - k)` (`oddNegPhase_succ`) intertwine the matrix coefficients of the odd principal
series at `ν` and `-ν` (`inner_principalSeries_odd_neg`):

`⟪e^ν_a, π_ν(g) e^ν_b⟫ = conj(c_a) c_b ⟪e^{-ν}_a, π_{-ν}(g) e^{-ν}_b⟫` for all `g ∈ SL(2,ℝ)`.

The proof runs on the radial coefficients `Φ_{m,n}(ξ)`. The base `Φ^ν_{0,0} = Φ^{-ν}_{0,0}` is `mcoefO_zero_zero_neg`.
At `ξ ≠ 0` the derivative (`hasDerivAt_mcoefO`) and the rotation relation (`mcoefO_rot_rel`) are two linear equations in
`Φ_{m,n+1}`, `Φ_{m,n-1}` whose coefficients depend on `ν` only through `s - n` and `s + n + 1`, so the identity at
`(m, n)` gives it at `(m, n ± 1)` (`oddNegPhase_step`), first along the row `m = 0`, then, by unitarity
(`mcoefO_eq_conj`), along the column `n = 0`, then along every row. The `KAK` form of the coefficients
(`inner_weightL2_kak`, `exists_rot_aR_rot`) gives every `g`. At `ν = 0` the statement is trivial with `c = 1`.
The phases are measurable in `ν` (`measurable_oddNegPhase`) and of modulus `1` (`norm_oddNegPhase`): `s̄ - k = conj(s - k)`.
-/

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz Lightlike.Lorentz.SL2RPlancherel

/-- The ratio `(s̄ - n)/(s - n)` of consecutive phases. -/
def oddNegPhaseRatio (ν : ℝ) (n : ℤ) : ℂ := (weightExp 1 (-ν) - n) / (weightExp 1 ν - n)

/-- The phases of the nonnegative weights. -/
def oddNegPhaseNat (ν : ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => oddNegPhaseNat ν n * oddNegPhaseRatio ν n

/-- The phases of the negative weights. -/
def oddNegPhaseNeg (ν : ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => oddNegPhaseNeg ν n / oddNegPhaseRatio ν (-(n : ℤ) - 1)

/-- **The phases of the intertwiner** `π_ν → π_{-ν}` of the odd principal series: `c_0 = 1`,
`c_{k+1} = c_k (s̄ - k)/(s - k)`; `c = 1` at `ν = 0`. -/
def oddNegPhase (ν : ℝ) (k : ℤ) : ℂ :=
  if ν = 0 then 1 else if 0 ≤ k then oddNegPhaseNat ν k.toNat else oddNegPhaseNeg ν (-k).toNat

lemma weightExp_sub_ne_zero {ν : ℝ} (hν : ν ≠ 0) (n : ℤ) : weightExp 1 ν - n ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [weightExp] at this
  exact hν this

lemma conj_weightExp_sub (ν : ℝ) (n : ℤ) : conj (weightExp 1 ν - n) = weightExp 1 (-ν) - n := by
  rw [map_sub, conj_weightExp, map_intCast]

lemma oddNegPhaseRatio_ne_zero {ν : ℝ} (hν : ν ≠ 0) (n : ℤ) : oddNegPhaseRatio ν n ≠ 0 := by
  unfold oddNegPhaseRatio
  rw [← conj_weightExp_sub]
  exact div_ne_zero ((map_ne_zero _).2 (weightExp_sub_ne_zero hν n)) (weightExp_sub_ne_zero hν n)

lemma norm_oddNegPhaseRatio {ν : ℝ} (hν : ν ≠ 0) (n : ℤ) : ‖oddNegPhaseRatio ν n‖ = 1 := by
  unfold oddNegPhaseRatio
  rw [← conj_weightExp_sub, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (weightExp_sub_ne_zero hν n))]

lemma oddNegPhase_zero (ν : ℝ) : oddNegPhase ν 0 = 1 := by
  unfold oddNegPhase; split_ifs <;> rfl

/-- **The ratio of consecutive phases.** -/
theorem oddNegPhase_succ {ν : ℝ} (hν : ν ≠ 0) (k : ℤ) : oddNegPhase ν (k + 1) = oddNegPhase ν k * oddNegPhaseRatio ν k := by
  unfold oddNegPhase
  simp only [hν, ↓reduceIte]
  rcases le_or_gt 0 k with hk | hk
  · simp only [show (0 : ℤ) ≤ k + 1 by omega, hk, ↓reduceIte]
    rw [show (k + 1).toNat = k.toNat + 1 by omega, oddNegPhaseNat, Int.toNat_of_nonneg hk]
  · rcases (show k = -1 ∨ k ≤ -2 by omega) with rfl | hk2
    · simp only [show ((-1 : ℤ) + 1) = 0 by rfl, le_refl, ↓reduceIte, Int.toNat_zero, oddNegPhaseNat,
        show (0 : ℤ) ≤ -1 ↔ False by decide, show (- -1 : ℤ).toNat = 0 + 1 by rfl, oddNegPhaseNeg]
      simp only [Nat.cast_zero, neg_zero, zero_sub, one_div]
      rw [inv_mul_cancel₀ (oddNegPhaseRatio_ne_zero hν _)]
    · simp only [show ¬ (0 : ℤ) ≤ k + 1 by omega, show ¬ (0 : ℤ) ≤ k by omega, ↓reduceIte]
      rw [show (-k).toNat = (-(k + 1)).toNat + 1 by omega, oddNegPhaseNeg,
        show (-((-(k + 1)).toNat : ℤ) - 1) = k by omega, div_mul_cancel₀ _ (oddNegPhaseRatio_ne_zero hν k)]

lemma norm_oddNegPhaseNat {ν : ℝ} (hν : ν ≠ 0) : ∀ n, ‖oddNegPhaseNat ν n‖ = 1
  | 0 => by simp [oddNegPhaseNat]
  | n + 1 => by rw [oddNegPhaseNat, norm_mul, norm_oddNegPhaseNat hν n, norm_oddNegPhaseRatio hν, one_mul]

lemma norm_oddNegPhaseNeg {ν : ℝ} (hν : ν ≠ 0) : ∀ n, ‖oddNegPhaseNeg ν n‖ = 1
  | 0 => by simp [oddNegPhaseNeg]
  | n + 1 => by rw [oddNegPhaseNeg, norm_div, norm_oddNegPhaseNeg hν n, norm_oddNegPhaseRatio hν, div_one]

/-- The phases are unimodular. -/
theorem norm_oddNegPhase (ν : ℝ) (k : ℤ) : ‖oddNegPhase ν k‖ = 1 := by
  unfold oddNegPhase
  split_ifs with hν
  · simp
  · exact norm_oddNegPhaseNat hν _
  · exact norm_oddNegPhaseNeg hν _

lemma measurable_oddNegPhaseRatio (n : ℤ) : Measurable fun ν => oddNegPhaseRatio ν n := by
  unfold oddNegPhaseRatio weightExp
  fun_prop

lemma measurable_oddNegPhaseNat : ∀ n, Measurable fun ν => oddNegPhaseNat ν n
  | 0 => measurable_const
  | n + 1 => (measurable_oddNegPhaseNat n).mul (measurable_oddNegPhaseRatio n)

lemma measurable_oddNegPhaseNeg : ∀ n, Measurable fun ν => oddNegPhaseNeg ν n
  | 0 => measurable_const
  | n + 1 => (measurable_oddNegPhaseNeg n).div (measurable_oddNegPhaseRatio _)

/-- The phases are measurable in the parameter. -/
theorem measurable_oddNegPhase (k : ℤ) : Measurable fun ν => oddNegPhase ν k := by
  unfold oddNegPhase
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  split_ifs
  · exact measurable_oddNegPhaseNat _
  · exact measurable_oddNegPhaseNeg _

/-- The downward ratio: `c_{n-1} = c_n (s̄ + n + 1)/(s + n + 1)`. -/
lemma oddNegPhase_pred {ν : ℝ} (hν : ν ≠ 0) (n : ℤ) :
    oddNegPhase ν (n - 1) * (weightExp 1 ν + n + 1) = oddNegPhase ν n * (weightExp 1 (-ν) + n + 1) := by
  have h := oddNegPhase_succ hν (n - 1)
  rw [sub_add_cancel] at h
  rw [h, oddNegPhaseRatio]
  have hd := weightExp_sub_ne_zero hν (n - 1)
  field_simp
  simp only [weightExp]
  push_cast
  ring

/-- The identity of the radial coefficients at `(m, n)`. -/
def OddNegPhaseRel (ν : ℝ) (m n : ℤ) : Prop :=
  ∀ ξ, mcoefO 1 ν m n ξ = conj (oddNegPhase ν m) * oddNegPhase ν n * mcoefO 1 (-ν) m n ξ

/-- **One step of the propagation**: the identity at `(m, n)` gives it at `(m, n + 1)` and `(m, n - 1)`. -/
theorem oddNegPhase_step {ν : ℝ} (hν : ν ≠ 0) {m n : ℤ} (h : OddNegPhaseRel ν m n) :
    OddNegPhaseRel ν m (n + 1) ∧ OddNegPhaseRel ν m (n - 1) := by
  set K := conj (oddNegPhase ν m) * oddNegPhase ν n with hK
  have hf : mcoefO 1 ν m n = fun ξ => K * mcoefO 1 (-ν) m n ξ := funext h
  have key : ∀ ξ, ξ ≠ 0 →
      mcoefO 1 ν m (n + 1) ξ = conj (oddNegPhase ν m) * oddNegPhase ν (n + 1) * mcoefO 1 (-ν) m (n + 1) ξ ∧
      mcoefO 1 ν m (n - 1) ξ = conj (oddNegPhase ν m) * oddNegPhase ν (n - 1) * mcoefO 1 (-ν) m (n - 1) ξ := by
    intro ξ hξ
    have hsh : (Real.sinh ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_ne_zero.2 hξ)
    have d1 := hasDerivAt_mcoefO 1 ν m n ξ
    have d2 := (hasDerivAt_mcoefO 1 (-ν) m n ξ).const_mul K
    rw [← hf] at d2
    have hD := d1.unique d2
    have r1 := mcoefO_rot_rel 1 ν ξ m n
    have r2 := mcoefO_rot_rel 1 (-ν) ξ m n
    rw [h ξ] at r1
    have hR : (weightExp 1 ν - n) * mcoefO 1 ν m (n + 1) ξ - (weightExp 1 ν + n + (1 : ℤ)) * mcoefO 1 ν m (n - 1) ξ =
        K * ((weightExp 1 (-ν) - n) * mcoefO 1 (-ν) m (n + 1) ξ -
          (weightExp 1 (-ν) + n + (1 : ℤ)) * mcoefO 1 (-ν) m (n - 1) ξ) := by
      apply mul_left_cancel₀ (neg_ne_zero.2 hsh)
      linear_combination -r1 + K * r2
    have hP : (weightExp 1 ν - n) * mcoefO 1 ν m (n + 1) ξ =
        K * ((weightExp 1 (-ν) - n) * mcoefO 1 (-ν) m (n + 1) ξ) := by
      linear_combination hD + (1 / 2 : ℂ) * hR
    have hM : (weightExp 1 ν + n + 1) * mcoefO 1 ν m (n - 1) ξ =
        K * ((weightExp 1 (-ν) + n + 1) * mcoefO 1 (-ν) m (n - 1) ξ) := by
      push_cast at hD hR
      linear_combination hD - (1 / 2 : ℂ) * hR
    have hα := weightExp_sub_ne_zero hν n
    have hβ : weightExp 1 ν + n + 1 ≠ 0 := by
      have := weightExp_sub_ne_zero hν (-n - 1)
      push_cast at this
      contrapose! this
      linear_combination this
    constructor
    · apply mul_left_cancel₀ hα
      rw [hP, oddNegPhase_succ hν, oddNegPhaseRatio, hK]
      field_simp
    · apply mul_left_cancel₀ hβ
      rw [hM, hK]
      linear_combination (conj (oddNegPhase ν m) * mcoefO 1 (-ν) m (n - 1) ξ) * (oddNegPhase_pred hν n).symm
  have hc : ∀ k, Continuous fun ξ => mcoefO 1 ν m k ξ := fun k => (differentiable_mcoefO 1 ν m k).continuous
  have hc' : ∀ k, Continuous fun ξ => mcoefO 1 (-ν) m k ξ := fun k =>
    (differentiable_mcoefO 1 (-ν) m k).continuous
  constructor
  · intro ξ
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc (n + 1))
      (continuous_const.mul (hc' (n + 1))) (fun ξ hξ => (key ξ hξ).1)
    exact congrFun this ξ
  · intro ξ
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc (n - 1))
      (continuous_const.mul (hc' (n - 1))) (fun ξ hξ => (key ξ hξ).2)
    exact congrFun this ξ

/-- The identity along a whole row from one entry. -/
theorem oddNegPhaseRel_row {ν : ℝ} (hν : ν ≠ 0) {m n₀ : ℤ} (h : OddNegPhaseRel ν m n₀) : ∀ n, OddNegPhaseRel ν m n := by
  intro n
  exact Int.inductionOn' n n₀ h (fun k _ ih => (oddNegPhase_step hν ih).1) (fun k _ ih => (oddNegPhase_step hν ih).2)

/-- The identity is symmetric in the two indices (unitarity). -/
theorem oddNegPhaseRel_symm {ν : ℝ} {m n : ℤ} (h : OddNegPhaseRel ν m n) : OddNegPhaseRel ν n m := by
  intro ξ
  rw [mcoefO_eq_conj 1 ν ξ n m, h ξ, mcoefO_eq_conj 1 (-ν) ξ n m, map_mul, map_mul, Complex.conj_conj]
  ring

/-- **The radial coefficients at `ν` and `-ν`**, for every pair of weights. -/
theorem oddNegPhaseRel_all {ν : ℝ} (hν : ν ≠ 0) (m n : ℤ) : OddNegPhaseRel ν m n := by
  have h00 : OddNegPhaseRel ν 0 0 := fun ξ => by
    rw [oddNegPhase_zero, map_one, one_mul, one_mul, mcoefO_zero_zero_neg]
  have hm0 : OddNegPhaseRel ν m 0 := oddNegPhaseRel_symm (oddNegPhaseRel_row hν h00 m)
  exact oddNegPhaseRel_row hν hm0 n

/-- **The odd principal series at `ν` and `-ν` have the same matrix coefficients up to the phases**:
`⟪e^ν_a, π_ν(g) e^ν_b⟫ = conj(c_a) c_b ⟪e^{-ν}_a, π_{-ν}(g) e^{-ν}_b⟫`. -/
theorem inner_principalSeries_odd_neg (ν : ℝ) (a b : ℤ) (g : SL2R) :
    ⟪weightL2 1 ν a, principalSeries 1 ν g (weightL2 1 ν b)⟫_ℂ =
      conj (oddNegPhase ν a) * oddNegPhase ν b * ⟪weightL2 1 (-ν) a, principalSeries 1 (-ν) g (weightL2 1 (-ν) b)⟫_ℂ := by
  by_cases hν : ν = 0
  · subst hν
    simp [oddNegPhase, neg_zero]
  · obtain ⟨α, ξ, θ, rfl⟩ := exists_rot_aR_rot g
    rw [inner_weightL2_kak, inner_weightL2_kak, oddNegPhaseRel_all hν a b ξ]
    ring

/-- **The `K`-diagonal unitary intertwiner `π_ν → π_{-ν}` of the odd principal series**, in the form of its phases:
unimodular, measurable in `ν`, and relating the matrix coefficients at `ν` and `-ν` for every `g`. -/
theorem exists_oddPhase : ∃ c : ℝ → ℤ → ℂ, (∀ ν k, ‖c ν k‖ = 1) ∧ (∀ k, Measurable fun ν => c ν k) ∧
    ∀ (ν : ℝ) (a b : ℤ) (g : SL2R),
      ⟪weightL2 1 ν a, principalSeries 1 ν g (weightL2 1 ν b)⟫_ℂ =
        (starRingEnd ℂ) (c ν a) * c ν b * ⟪weightL2 1 (-ν) a, principalSeries 1 (-ν) g (weightL2 1 (-ν) b)⟫_ℂ :=
  ⟨oddNegPhase, norm_oddNegPhase, measurable_oddNegPhase, inner_principalSeries_odd_neg⟩

end Lightlike.Lorentz.SL2ROddPlancherel
