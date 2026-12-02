import Lightlike.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Linearized stability of an equilibrium

For `ẋ = f(x)` with `f` of class C¹ on a finite-dimensional real space and an equilibrium `x₀`, this file defines
Lyapunov stability, asymptotic stability and exponential stability (`IsLyapunovStable`, `IsAsymptoticallyStable`,
`IsExponentiallyStable`), and proves the exponential decay of `e^{tA}` for a real square matrix `A` whose eigenvalues
all have negative real part, with no symmetry assumption on `A` (`norm_exp_le_of_re_neg`).

The decay bound is proved over `ℂ`. For a complex linear map `B` of a finite-dimensional space, the space is the
direct sum of the generalized eigenspaces of `B`, with bounded projections (`exists_genEigen_decomposition`). On the
generalized eigenspace of `μ`, `B = μ + N` with `N` nilpotent there, so
`‖e^{tB} x‖ ≤ e^{t Re μ} ∑_{j < d} (|t| ‖N‖)^j / j! ‖x‖` (`norm_exp_smul_apply_le_of_mem`), and the polynomial factor
is absorbed into any larger exponential rate (`exists_norm_exp_smul_le`). A real matrix acts on `ℂⁿ` by the same
entries, and its real exponential is the restriction of the complex one, by uniqueness of solutions of linear
equations.
-/

open Set Filter Topology Metric Module
open scoped Nat

namespace Lightlike.ODE

/-! ### Stability of an equilibrium -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x₀` is **Lyapunov stable** for `ẋ = f(x)`: for every `ε > 0` there is `δ > 0` such that every solution on an
interval `[0, T]` starting within `δ` of `x₀` stays within `ε` of `x₀`. -/
def IsLyapunovStable (f : E → E) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (γ : ℝ → E) (T : ℝ), dist (γ 0) x₀ < δ →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) → ∀ t ∈ Icc 0 T, dist (γ t) x₀ < ε

/-- `x₀` is **asymptotically stable** for `ẋ = f(x)`: it is Lyapunov stable, and there is `δ > 0` such that from every
point within `δ` a solution on `[0, ∞)` exists, and every such solution tends to `x₀`. -/
def IsAsymptoticallyStable (f : E → E) (x₀ : E) : Prop :=
  IsLyapunovStable f x₀ ∧ ∃ δ > 0,
    (∀ y, dist y x₀ < δ → ∃ γ : ℝ → E, γ 0 = y ∧ ∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Ici 0) t) ∧
    ∀ γ : ℝ → E, dist (γ 0) x₀ < δ → (∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Ici 0) t) →
      Tendsto γ atTop (𝓝 x₀)

/-- `x₀` is **exponentially stable** for `ẋ = f(x)`: there are `δ, C, α > 0` such that from every point within `δ` a
solution on `[0, ∞)` exists, and every solution on an interval `[0, T]` starting within `δ` satisfies
`‖γ t − x₀‖ ≤ C e^{−α t} ‖γ 0 − x₀‖`. -/
def IsExponentiallyStable (f : E → E) (x₀ : E) : Prop :=
  ∃ δ > 0, ∃ C > 0, ∃ α > 0,
    (∀ y, dist y x₀ < δ → ∃ γ : ℝ → E, γ 0 = y ∧ ∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Ici 0) t) ∧
    ∀ (γ : ℝ → E) (T : ℝ), dist (γ 0) x₀ < δ → (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, dist (γ t) x₀ ≤ C * Real.exp (-α * t) * dist (γ 0) x₀

/-- **Exponential stability implies asymptotic stability.** -/
theorem IsExponentiallyStable.isAsymptoticallyStable {f : E → E} {x₀ : E} (h : IsExponentiallyStable f x₀) :
    IsAsymptoticallyStable f x₀ := by
  obtain ⟨δ, hδ, C, hC, α, hα, hex, hbd⟩ := h
  refine ⟨fun ε hε => ⟨min δ (ε / (C + 1)), lt_min hδ (by positivity), fun γ T h0 hγ t ht => ?_⟩,
    δ, hδ, hex, fun γ h0 hγ => ?_⟩
  · have hb := hbd γ T (lt_of_lt_of_le h0 (min_le_left _ _)) hγ t ht
    have h1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h2 : dist (γ 0) x₀ < ε / (C + 1) := lt_of_lt_of_le h0 (min_le_right _ _)
    have h3 : C * Real.exp (-α * t) * dist (γ 0) x₀ ≤ C * dist (γ 0) x₀ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le)
        (dist_nonneg (x := γ 0) (y := x₀))
      simpa using this
    have h4 : C * dist (γ 0) x₀ < ε := by
      have : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      have := dist_nonneg (x := γ 0) (y := x₀)
      nlinarith
    linarith
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun t => C * Real.exp (-α * t) * dist (γ 0) x₀) atTop (𝓝 0) := by
      have : Tendsto (fun t => Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα) |>.congr
          fun t => by simp)
      simpa using (this.const_mul C).mul_const (dist (γ 0) x₀)
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hbd γ t h0 (fun s hs => (hγ s hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

end Defs

/-! ### Exponential bounds over `ℂ` -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in

/-- The powers of a bounded operator on a vector: `‖B^n x‖ ≤ ‖B‖^n ‖x‖`. -/
lemma norm_pow_apply_le (B : F →L[ℂ] F) (n : ℕ) (x : F) : ‖(B ^ n) x‖ ≤ ‖B‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show ‖B ((B ^ n) x)‖ ≤ ‖B‖ ^ (n + 1) * ‖x‖
    rw [pow_succ', mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **The exponential on a generalized eigenspace.** If `(B − μ)^d x = 0`, then for every real `t`,
`‖e^{tB} x‖ ≤ e^{t Re μ} ∑_{j < d} (|t| ‖B − μ‖)^j / j! ‖x‖`. -/
theorem norm_exp_smul_apply_le_of_mem (B : F →L[ℂ] F) (μ : ℂ) {d : ℕ} {x : F}
    (hx : ((B - μ • (1 : F →L[ℂ] F)) ^ d) x = 0) (t : ℝ) :
    ‖NormedSpace.exp (t • B) x‖ ≤
      Real.exp (t * μ.re) * (∑ j ∈ Finset.range d, (|t| * ‖B - μ • (1 : F →L[ℂ] F)‖) ^ j / j !) * ‖x‖ := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ (F →L[ℂ] F)
  set N := B - μ • (1 : F →L[ℂ] F)
  have hsplit : t • B = algebraMap ℂ (F →L[ℂ] F) ((t : ℂ) * μ) + t • N := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul, Complex.coe_smul]
    simp only [N, smul_sub]; abel
  have hc : Commute (algebraMap ℂ (F →L[ℂ] F) ((t : ℂ) * μ)) (t • N) := Algebra.commutes _ _
  rw [hsplit, NormedSpace.exp_add_of_commute hc, ← NormedSpace.algebraMap_exp_comm,
    ContinuousLinearMap.mul_apply, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
  rw [hre, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- the exponential series of `t N` applied to `x` is a finite sum
  have hs := ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • N)).hasSum).mapL
    (ContinuousLinearMap.apply ℂ F x)
  have hzero : ∀ n ∉ Finset.range d,
      (ContinuousLinearMap.apply ℂ F x) (((n ! : ℂ)⁻¹) • (t • N) ^ n) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + d := ⟨n - d, by omega⟩
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_pow, pow_add,
      ContinuousLinearMap.mul_apply]
    rw [show ((N ^ d) x) = 0 from hx]
    simp
  have heq : NormedSpace.exp (t • N) x =
      ∑ n ∈ Finset.range d, (ContinuousLinearMap.apply ℂ F x) (((n ! : ℂ)⁻¹) • (t • N) ^ n) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    show (ContinuousLinearMap.apply ℂ F x) (∑' n : ℕ, ((n ! : ℂ)⁻¹) • (t • N) ^ n) = _
    rw [← hs.tsum_eq]
    exact tsum_eq_sum (fun n hn => hzero n hn)
  rw [heq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, norm_smul, norm_inv,
    Complex.norm_natCast]
  have h1 := norm_pow_apply_le (t • N) n x
  rw [norm_smul, Real.norm_eq_abs] at h1
  rw [div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `(t c)^j / j! ≤ (c / ε)^j e^{ε t}` for `t ≥ 0`, `c ≥ 0`, `ε > 0`. -/
lemma pow_div_factorial_le_exp {t c ε : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hε : 0 < ε) (j : ℕ) :
    (t * c) ^ j / j ! ≤ (c / ε) ^ j * Real.exp (ε * t) := by
  have h := Real.pow_div_factorial_le_exp (ε * t) (by positivity) j
  have e : (t * c) ^ j / j ! = (c / ε) ^ j * ((ε * t) ^ j / j !) := by
    rw [div_pow, mul_pow, mul_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Generalized eigenspace decomposition with bounded projections.** For a complex linear map `B` of a
finite-dimensional space, indexed by its eigenvalues, there are linear projections `P μ` onto the generalized
eigenspaces with `y = ∑ μ, P μ y` and `‖P μ y‖ ≤ K ‖y‖`. Every eigenvalue has an index, `P i` is the identity on the
`i`-th generalized eigenspace and vanishes on the others. -/
theorem exists_genEigen_decomposition (B : F →L[ℂ] F) :
    ∃ (ι : Type) (_ : Fintype ι) (μ : ι → ℂ) (P : ι → F →L[ℂ] F) (K : ℝ),
      (∀ i, Module.End.HasEigenvalue (B : F →ₗ[ℂ] F) (μ i)) ∧ (∀ y, y = ∑ i, P i y) ∧
      (∀ i y, ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) (P i y) = 0) ∧ (∀ i y, ‖P i y‖ ≤ K * ‖y‖) ∧
      (∀ ν, Module.End.HasEigenvalue (B : F →ₗ[ℂ] F) ν → ∃ i, μ i = ν) ∧
      (∀ i x, ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 → P i x = x) ∧
      (∀ i j x, j ≠ i → ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 → P j x = 0) := by
  classical
  set f : End ℂ F := (B : F →ₗ[ℂ] F)
  set ι := {μ : ℂ // f.HasEigenvalue μ}
  haveI : Fintype ι := f.finite_hasEigenvalue.fintype
  set W : ι → Submodule ℂ F := fun i => f.maxGenEigenspace i.1
  have hind : iSupIndep W := (f.independent_maxGenEigenspace).comp Subtype.val_injective
  have hsup : iSup W = ⊤ := by
    rw [eq_top_iff, ← f.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ => ?_
    by_cases h : f.HasEigenvalue μ
    · exact le_iSup_of_le (⟨μ, h⟩ : ι) le_rfl
    · intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact zero_mem _
      exfalso
      apply h
      rw [f.maxGenEigenspace_eq_genEigenspace_finrank] at hx
      refine f.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ F) ?_
      exact (f.hasGenEigenvalue_iff).2 fun hb => hx0 (by rw [hb] at hx; simpa using hx)
  have hint : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
  set Q : F →ₗ[ℂ] (∀ i, W i) := (DirectSum.linearEquivFunOnFintype ℂ ι fun i => W i).toLinearMap ∘ₗ e.symm.toLinearMap
  set Qc : F →L[ℂ] (∀ i, W i) := LinearMap.toContinuousLinearMap Q
  have hco' : ∀ ν : ℂ, ((B - ν • (1 : F →L[ℂ] F) : F →L[ℂ] F) : F →ₗ[ℂ] F) = f - algebraMap ℂ (End ℂ F) ν := by
    intro ν; ext v; simp [f, Algebra.algebraMap_eq_smul_one]
  have hmem : ∀ (i : ι) (x : F), ((B - (i.1 : ℂ) • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 → x ∈ W i := by
    intro i x hx
    show x ∈ f.maxGenEigenspace i.1
    rw [f.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat]
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_pow, hco'] at hx
    exact hx
  have hQ : ∀ (i : ι) (x : F) (hx : x ∈ W i), Q x = Pi.single i ⟨x, hx⟩ := by
    intro i x hx
    have he : e.symm x = DirectSum.of (fun i => W i) i ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      show x = DirectSum.coeLinearMap W (DirectSum.of (fun i => W i) i ⟨x, hx⟩)
      rw [DirectSum.coeLinearMap_of]
    simp only [Q, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he]
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.linearEquivFunOnFintype_lof]
  refine ⟨ι, inferInstance, fun i => i.1, fun i => (W i).subtypeL.comp ((ContinuousLinearMap.proj i).comp Qc),
    ‖Qc‖, fun i => i.2, fun y => ?_, fun i y => ?_, fun i y => ?_, fun ν hν => ⟨⟨ν, hν⟩, rfl⟩,
    fun i x hx => ?_, fun i j x hji hx => ?_⟩
  · have hy : y = DirectSum.coeLinearMap W (e.symm y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [hy, ← DirectSum.sum_univ_of (e.symm y)]
    simp only [map_sum, DirectSum.coeLinearMap_of]
    rfl
  · have hm : (Q y i : F) ∈ f.maxGenEigenspace i.1 := (Q y i).2
    rw [f.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hm
    have hco : ((B - (i.1 : ℂ) • (1 : F →L[ℂ] F) : F →L[ℂ] F) : F →ₗ[ℂ] F) = f - algebraMap ℂ (End ℂ F) i.1 := by
      ext v; simp [f, Algebra.algebraMap_eq_smul_one]
    show ((B - (i.1 : ℂ) • (1 : F →L[ℂ] F)) ^ finrank ℂ F) (Q y i : F) = 0
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_pow, hco]
    exact hm
  · show ‖((Qc y) i : F)‖ ≤ ‖Qc‖ * ‖y‖
    rw [Submodule.norm_coe]
    exact (norm_le_pi_norm (Qc y) i).trans (Qc.le_opNorm y)
  · show ((Q x) i : F) = x
    rw [hQ i x (hmem i x hx), Pi.single_eq_same]
  · show ((Q x) j : F) = 0
    rw [hQ i x (hmem i x hx), Pi.single_eq_of_ne hji]
    rfl

/-- **Exponential growth bound over `ℂ`.** If every eigenvalue of `B` has real part `< β`, then
`‖e^{tB}‖ ≤ C e^{β t}` for `t ≥ 0`. -/
theorem exists_norm_exp_smul_le (B : F →L[ℂ] F) {β : ℝ}
    (hβ : ∀ μ, Module.End.HasEigenvalue (B : F →ₗ[ℂ] F) μ → μ.re < β) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ C * Real.exp (β * t) := by
  obtain ⟨ι, _, μ, P, K, hev, hsum, hker, hP, -⟩ := exists_genEigen_decomposition B
  set d := finrank ℂ F
  set N : ι → F →L[ℂ] F := fun i => B - μ i • (1 : F →L[ℂ] F)
  set ε : ι → ℝ := fun i => β - (μ i).re
  have hε : ∀ i, 0 < ε i := fun i => sub_pos.2 (hβ _ (hev i))
  set Ci : ι → ℝ := fun i => ∑ j ∈ Finset.range d, (‖N i‖ / ε i) ^ j
  have hCi : ∀ i, 0 ≤ Ci i := fun i => Finset.sum_nonneg fun j _ => pow_nonneg (div_nonneg (norm_nonneg _)
    (hε i).le) _
  set K' := max K 0
  have hK : 0 ≤ K' := le_max_right _ _
  have hP' : ∀ i y, ‖P i y‖ ≤ K' * ‖y‖ := fun i y =>
    (hP i y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨(∑ i, Ci i) * K', mul_nonneg (Finset.sum_nonneg fun i _ => hCi i) hK, fun t ht => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hCi i) hK) (Real.exp_pos _).le) fun y => ?_
  have hcomp : ∀ i, ‖NormedSpace.exp (t • B) (P i y)‖ ≤ Ci i * Real.exp (β * t) * (K' * ‖y‖) := by
    intro i
    refine (norm_exp_smul_apply_le_of_mem B (μ i) (hker i y) t).trans ?_
    rw [abs_of_nonneg ht]
    have hpoly : ∑ j ∈ Finset.range d, (t * ‖N i‖) ^ j / j ! ≤ Ci i * Real.exp (ε i * t) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => pow_div_factorial_le_exp ht (norm_nonneg _) (hε i) j
    have hexp : Real.exp (t * (μ i).re) * Real.exp (ε i * t) = Real.exp (β * t) := by
      rw [← Real.exp_add]; congr 1; simp only [ε]; ring
    calc Real.exp (t * (μ i).re) * (∑ j ∈ Finset.range d, (t * ‖N i‖) ^ j / j !) * ‖P i y‖
        ≤ Real.exp (t * (μ i).re) * (Ci i * Real.exp (ε i * t)) * (K' * ‖y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le) (hP' i y) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hCi i) (Real.exp_pos _).le))
      _ = Ci i * Real.exp (β * t) * (K' * ‖y‖) := by rw [← hexp]; ring
  conv_lhs => rw [hsum y, map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hcomp i).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end Complex

/-! ### Real matrices -/

section Real

variable {n : ℕ}

/-- A **complex eigenvalue** of a real square matrix: an eigenvalue of the same matrix acting on `ℂⁿ`. -/
def IsComplexEigenvalue (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : Prop :=
  Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ

/-- A real square matrix as a continuous linear map of `ℝⁿ` (with the sup norm). -/
noncomputable def matCLM (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

/-- The same matrix acting on `ℂⁿ`. -/
noncomputable def matCLMℂ (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map (algebraMap ℝ ℂ)))

/-- The inclusion `ℝⁿ → ℂⁿ`. -/
noncomputable def ofRealCLM : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

lemma ofRealCLM_apply (v : Fin n → ℝ) (i : Fin n) : (ofRealCLM v) i = (v i : ℂ) := rfl

lemma ofReal_smul_clm (u : ℝ) (B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (u : ℂ) • B = u • B := by
  ext w i
  simp [Complex.real_smul]

lemma norm_ofRealCLM (v : Fin n → ℝ) : ‖(ofRealCLM v : Fin n → ℂ)‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [ofRealCLM_apply, Complex.norm_real]; exact norm_le_pi_norm v i
  · have := norm_le_pi_norm (ofRealCLM v : Fin n → ℂ) i
    rwa [ofRealCLM_apply, Complex.norm_real] at this

lemma matCLMℂ_ofReal (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matCLMℂ A (ofRealCLM v) = ofRealCLM (matCLM A v) := by
  ext i
  simp only [matCLMℂ, matCLM, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ofRealCLM_apply]
  simp [Matrix.mulVec, dotProduct, ofRealCLM_apply]

/-- **The real exponential is the restriction of the complex one**: `e^{tA} v`, viewed in `ℂⁿ`, is `e^{tA_ℂ} v`. -/
lemma ofRealCLM_exp (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    ofRealCLM (NormedSpace.exp (t • matCLM A) v) = NormedSpace.exp (t • matCLMℂ A) (ofRealCLM v) := by
  set B := matCLMℂ A
  set L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := B.restrictScalars ℝ
  have hu : ∀ s : ℝ, HasDerivAt (fun s => ofRealCLM (NormedSpace.exp (s • matCLM A) v))
      (L (ofRealCLM (NormedSpace.exp (s • matCLM A) v))) s := by
    intro s
    have h1 := (ContinuousLinearMap.apply ℝ (Fin n → ℝ) v).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matCLM A) s)
    have h2 := (ofRealCLM (n := n)).hasFDerivAt.comp_hasDerivAt s h1
    have e : ofRealCLM ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) v) (matCLM A * NormedSpace.exp (s • matCLM A))) =
        L (ofRealCLM (NormedSpace.exp (s • matCLM A) v)) := by
      show ofRealCLM (matCLM A (NormedSpace.exp (s • matCLM A) v)) = B (ofRealCLM (NormedSpace.exp (s • matCLM A) v))
      rw [matCLMℂ_ofReal]
    exact h2.congr_deriv e
  have hw : ∀ s : ℝ, HasDerivAt (fun s => NormedSpace.exp (s • B) (ofRealCLM v)) (L (NormedSpace.exp (s • B)
      (ofRealCLM v))) s := by
    intro s
    have h0 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) B (s : ℂ)
    have h1 := (h0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (Complex.ofRealCLM.hasDerivAt (x := s))
    have h2 := ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) (ofRealCLM v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      s h1
    have hf : (fun s : ℝ => NormedSpace.exp (s • B) (ofRealCLM v)) =
        ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) (ofRealCLM v)).restrictScalars ℝ) ∘
          ((fun u : ℂ => NormedSpace.exp (u • B)) ∘ Complex.ofRealCLM) := by
      funext u
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.apply_apply, ofReal_smul_clm]
    rw [hf]
    refine h2.congr_deriv ?_
    simp only [L, ContinuousLinearMap.coe_restrictScalars', Function.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ofReal_smul_clm]
    simp
  have := eqOn_of_linear (A := fun _ => L) (K := ‖L‖) (T := |t|) (fun _ _ => le_rfl)
    (fun s _ => (hu s).hasDerivWithinAt) (fun s _ => (hw s).hasDerivWithinAt)
    (by
      show ofRealCLM (NormedSpace.exp ((0:ℝ) • matCLM A) v) = NormedSpace.exp ((0:ℝ) • B) (ofRealCLM v)
      have h0B : ((0:ℝ) • B) = 0 := by ext w i; simp
      rw [h0B, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero]
      rfl)
    ⟨neg_abs_le t, le_abs_self t⟩
  exact this

/-- **Exponential decay without symmetry.** If every complex eigenvalue of the real square matrix `A` has negative
real part, then `‖e^{tA}‖ ≤ C e^{−α t}` for some `C, α > 0` and all `t ≥ 0`. No symmetry or normality of `A` is
assumed. -/
theorem norm_exp_le_of_re_neg (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ μ, IsComplexEigenvalue A μ → μ.re < 0) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • matCLM A)‖ ≤ C * Real.exp (-α * t) := by
  set B := matCLMℂ A
  -- a rate `β < 0` above every real part of an eigenvalue
  obtain ⟨β, hβ0, hβ⟩ : ∃ β < 0, ∀ μ, Module.End.HasEigenvalue (B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ → μ.re < β := by
    set S := (Module.End.finite_hasEigenvalue (B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))).toFinset
    by_cases hS : S.Nonempty
    · set m := (S.image Complex.re).max' (hS.image _)
      have hm : m < 0 := by
        obtain ⟨μ, hμ, hμm⟩ := Finset.mem_image.1 ((S.image Complex.re).max'_mem (hS.image _))
        rw [show m = μ.re from hμm.symm]
        exact h μ (by simpa [S, IsComplexEigenvalue, B, matCLMℂ] using hμ)
      refine ⟨m / 2, by linarith, fun μ hμ => ?_⟩
      have : μ.re ≤ m := (S.image Complex.re).le_max' _ (Finset.mem_image.2 ⟨μ, by simpa [S] using hμ, rfl⟩)
      linarith
    · refine ⟨-1, by norm_num, fun μ hμ => absurd ⟨μ, by simpa [S] using hμ⟩ hS⟩
  obtain ⟨C, hC, hbound⟩ := exists_norm_exp_smul_le B hβ
  refine ⟨C + 1, by linarith, -β, by linarith, fun t ht => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [← norm_ofRealCLM, ofRealCLM_exp, neg_neg]
  refine ((NormedSpace.exp (t • B)).le_opNorm _).trans ?_
  rw [norm_ofRealCLM]
  refine mul_le_mul_of_nonneg_right ((hbound t ht).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Real

end Lightlike.ODE
