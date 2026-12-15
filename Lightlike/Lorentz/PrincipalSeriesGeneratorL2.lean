import Lightlike.Lorentz.Homogeneous
import Lightlike.Lorentz.Continuity
import Lightlike.Lorentz.SU2Decomposition
import Lightlike.Lorentz.SmoothVectors
import Lightlike.OperatorAlgebras.Spectral.Stone.Basic

/-!
# The Casimirs of the principal series from the Stone generators on `L²(ℂ)`

For `n = 2k ∈ ℤ` and `ρ ∈ ℝ` the unitary principal series `π_{n,ρ}` of `SL(2,ℂ)` acts on
`L²(ℂ)` (`principalSeries`). Along the one-parameter subgroups
`exp(t K_a) = cosh(t/2) + sinh(t/2) σ_a` and `exp(t J_a) = cos(t/2) + i sin(t/2) σ_a`
(`boostCurve`, `rotCurve`) it gives six strongly continuous one-parameter unitary groups `boostU`,
`rotU`. With the Stone generators `A_X` of these groups (Stone's convention `U(t) = e^{itA}`) and
`dπ(X) = i A_X` (`dpi`), the two Casimirs of the Lorentz algebra are the operators on `L²(ℂ)`

  `C₁ = Σ_a dπ(K_a)² - dπ(J_a)²`  (`casimir1L2`),   `C₂ = - Σ_a dπ(J_a) dπ(K_a)`  (`casimir2L2`).

## Main results

* `isOneParameterUnitaryGroup_boostU`, `isOneParameterUnitaryGroup_rotU`,
  `isStronglyContinuous_boostU`, `isStronglyContinuous_rotU`: `t ↦ π_{n,ρ}(exp(t K_a))` and
  `t ↦ π_{n,ρ}(exp(t J_a))` are strongly continuous one-parameter unitary groups on `L²(ℂ)`.
* `PSTest n ρ`: the **test vectors**, functions `F` on `ℂ²` that are homogeneous of degree
  `(-1+iρ+k, -1+iρ-k)` and `C^∞` on `ℂ² ∖ 0`. The chart `F(·, 1)` lies in `L²(ℂ)`
  (`PSTest.toL2`), because homogeneity gives `|F(z, 1)| ≤ M (1+|z|²)⁻¹`
  (`PSTest.exists_chart_bound`). The Lie algebra action `dπ(X) F (ζ) = DF_ζ(Xᵀ ζ)` maps test
  vectors to test vectors (`PSTest.lieT`).
* `PSTest.tendsto_generatorQuotient_toL2`: for a test vector `F`, the Stone difference quotient
  `(1/i)(π(γ(t)) ψ - ψ)/t` of `ψ = F(·, 1)` along a one-parameter subgroup `γ` with velocity `X`
  converges in `L²(ℂ)` to `-i` times the chart of `dπ(X) F`. Hence `ψ` lies in the domain of the
  Stone generator and `dπ(X) ψ` is the chart of `dπ(X) F` (`PSTest.exists_generator_toL2`,
  `PSTest.dpi_toL2`).
* `PSTest.casimir1L2_toL2`, `PSTest.casimir2L2_toL2`: **for every test vector `F`, with `ψ` the
  class of its chart, `C₁ ψ = (k² - ρ² - 1) ψ` and `C₂ ψ = k ρ ψ`**, where every intermediate
  vector lies in the domain of the next generator (`PSTest.inCasimirDomain_toL2`).
* `topologicalClosure_span_toL2`: the classes of the charts of test vectors span a dense subspace
  of `L²(ℂ)`. Consequently (`casimir_L2_dense_domain`) the Casimirs, defined by the Stone
  generators on the subspace `casimirDomain`, act by `k² - ρ² - 1` and `k ρ` on a dense subspace.
* `principalSeries_casimir_L2`: the two Casimir values on every test vector and the density of
  the test vectors.

## Implementation notes

The Casimirs `casimir1L2`, `casimir2L2` are total functions on `L²(ℂ)`: `dpi U ψ` is `i` times the
limit `limUnder` of the Stone difference quotient, which equals `i A_U ψ` on the domain of the
generator `A_U` and is a junk value elsewhere; they are only asserted on `casimirDomain`, the
subspace where every generator in the composition is applied inside its domain.

Proof. Along a one-parameter subgroup `γ`, the chart of `π(γ(t)) ψ` is, almost everywhere,
`Φ(t, z) = F(γ(t)ᵀ (z, 1))` (`PSTest.coeFn_psEquiv_toL2`), and
`∂_t Φ(t, z) = (dπ(X) F)(γ(t)ᵀ (z, 1))` (`hasDerivAt_orbit`), by the group law. Homogeneity
`|F(λ ζ)| = |λ|⁻² |F(ζ)|` and compactness of the unit sphere give
`|∂_t Φ(t, z)| ≤ M (1+|z|²)⁻¹` for `|t| ≤ 1` (`PSTest.exists_bound`). The mean value inequality
dominates the difference quotients by `2 M (1+|z|²)⁻¹`, which is square integrable on `ℂ`, and
dominated convergence gives the `L²` limit (`tendsto_eLpNorm_slope`,
`tendsto_generatorQuotient_of_slope`). The two Casimir values are then `chartCasimir1_eq` and
`chartCasimir2_eq`. Density: the vectors of the `SU(2)` decomposition
`suV n ρ ℓ` are multiples of the classes of the charts of the `C^∞` homogeneous functions
`hvec p q ρ x` (`suV_mem_span`), and their ranges span a dense subspace
(`iSup_range_suV_orthogonal`).

## Limits

The generators are computed on the span of the test vectors, which is not shown to be a core for
them; nothing is said about the full domains of the generators or about the closure of the
Casimirs. The parameter `ρ` is real (the unitary principal series).
-/

open MeasureTheory Matrix Complex Filter Topology Set
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff

namespace Lightlike.Lorentz

open Lightlike.OperatorAlgebras.Spectral.Stone Lightlike.SU2

/-! ## The one-parameter unitary groups -/

/-- The operator `π_{n,ρ}(g)` of the principal series as a unitary operator of `L²(ℂ)`. -/
noncomputable def psEquiv (n : ℤ) (ρ : ℝ) (g : SL2C) : L2C ≃ₗᵢ[ℂ] L2C :=
  LinearIsometryEquiv.ofSurjective (piIso n ρ g) fun f =>
    ⟨piIso n ρ g⁻¹ f, by rw [← piIso_mul, mul_inv_cancel, piIso_one]⟩

/-- `psEquiv` is the principal series on vectors. -/
lemma psEquiv_apply (n : ℤ) (ρ : ℝ) (g : SL2C) (f : L2C) :
    psEquiv n ρ g f = principalSeries n ρ g f := rfl

/-- A **continuous one-parameter subgroup** of `SL(2,ℂ)`: a continuous curve `γ` with `γ(0) = 1`
and `γ(s + t) = γ(s) γ(t)`. -/
structure IsOneParamSubgroup (γ : ℝ → SL2C) : Prop where
  /-- `γ(0) = 1`. -/
  map_zero : γ 0 = 1
  /-- `γ(s + t) = γ(s) γ(t)`. -/
  map_add : ∀ s t, γ (s + t) = γ s * γ t
  /-- `γ` is continuous. -/
  continuous : Continuous γ

/-- **A one-parameter subgroup acts on `L²(ℂ)` by a one-parameter unitary group.** -/
theorem isOneParameterUnitaryGroup_psEquiv {γ : ℝ → SL2C} (hγ : IsOneParamSubgroup γ) (n : ℤ)
    (ρ : ℝ) : IsOneParameterUnitaryGroup (fun t => psEquiv n ρ (γ t)) where
  map_zero ψ := by
    simp only [hγ.map_zero, psEquiv_apply, principalSeries_one, one_apply_eq_self]
  map_add s t ψ := by
    simp only [hγ.map_add, psEquiv_apply, principalSeries_mul, mul_apply_eq_comp]

/-- **The one-parameter unitary group of a one-parameter subgroup is strongly continuous**
(`continuous_principalSeries`). -/
theorem isStronglyContinuous_psEquiv {γ : ℝ → SL2C} (hγ : IsOneParamSubgroup γ) (n : ℤ)
    (ρ : ℝ) : IsStronglyContinuous (fun t => psEquiv n ρ (γ t)) :=
  fun ψ => (continuous_principalSeries n ρ ψ).comp hγ.continuous

/-- `exp(0 · K_a) = 1`. -/
lemma boostCurve_zero (a : Fin 3) : boostCurve a 0 = 1 := by
  apply Subtype.ext; simp [boostCurve, coe_pauliCurve]

/-- `exp(0 · J_a) = 1`. -/
lemma rotCurve_zero (a : Fin 3) : rotCurve a 0 = 1 := by
  apply Subtype.ext; simp [rotCurve, coe_pauliCurve]

/-- `t ↦ exp(t K_a)` is continuous. -/
lemma continuous_boostCurve (a : Fin 3) : Continuous (boostCurve a) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have e : ∀ t : ℝ, (Subtype.val ∘ boostCurve a) t i j =
      ((Real.cosh (t / 2) : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ((Real.sinh (t / 2) : ℝ) : ℂ) * pauli a i j := fun t => rfl
  refine Continuous.congr ?_ fun t => (e t).symm
  fun_prop

/-- `t ↦ exp(t J_a)` is continuous. -/
lemma continuous_rotCurve (a : Fin 3) : Continuous (rotCurve a) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have e : ∀ t : ℝ, (Subtype.val ∘ rotCurve a) t i j =
      ((Real.cos (t / 2) : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (I * ((Real.sin (t / 2) : ℝ) : ℂ)) * pauli a i j := fun t => rfl
  refine Continuous.congr ?_ fun t => (e t).symm
  fun_prop

/-- The boost curve `t ↦ exp(t K_a)` is a continuous one-parameter subgroup. -/
lemma isOneParamSubgroup_boostCurve (a : Fin 3) : IsOneParamSubgroup (boostCurve a) :=
  ⟨boostCurve_zero a, boostCurve_add a, continuous_boostCurve a⟩

/-- The rotation curve `t ↦ exp(t J_a)` is a continuous one-parameter subgroup. -/
lemma isOneParamSubgroup_rotCurve (a : Fin 3) : IsOneParamSubgroup (rotCurve a) :=
  ⟨rotCurve_zero a, rotCurve_add a, continuous_rotCurve a⟩

/-- The one-parameter unitary group `t ↦ π_{n,ρ}(exp(t K_a))` of the boost `K_a`. -/
noncomputable def boostU (n : ℤ) (ρ : ℝ) (a : Fin 3) : ℝ → (L2C ≃ₗᵢ[ℂ] L2C) :=
  fun t => psEquiv n ρ (boostCurve a t)

/-- The one-parameter unitary group `t ↦ π_{n,ρ}(exp(t J_a))` of the rotation `J_a`. -/
noncomputable def rotU (n : ℤ) (ρ : ℝ) (a : Fin 3) : ℝ → (L2C ≃ₗᵢ[ℂ] L2C) :=
  fun t => psEquiv n ρ (rotCurve a t)

/-- **`t ↦ π(exp(t K_a))` is a one-parameter unitary group.** -/
theorem isOneParameterUnitaryGroup_boostU (n : ℤ) (ρ : ℝ) (a : Fin 3) :
    IsOneParameterUnitaryGroup (boostU n ρ a) :=
  isOneParameterUnitaryGroup_psEquiv (isOneParamSubgroup_boostCurve a) n ρ

/-- **`t ↦ π(exp(t J_a))` is a one-parameter unitary group.** -/
theorem isOneParameterUnitaryGroup_rotU (n : ℤ) (ρ : ℝ) (a : Fin 3) :
    IsOneParameterUnitaryGroup (rotU n ρ a) :=
  isOneParameterUnitaryGroup_psEquiv (isOneParamSubgroup_rotCurve a) n ρ

/-- **`t ↦ π(exp(t K_a))` is strongly continuous.** -/
theorem isStronglyContinuous_boostU (n : ℤ) (ρ : ℝ) (a : Fin 3) :
    IsStronglyContinuous (boostU n ρ a) :=
  isStronglyContinuous_psEquiv (isOneParamSubgroup_boostCurve a) n ρ

/-- **`t ↦ π(exp(t J_a))` is strongly continuous.** -/
theorem isStronglyContinuous_rotU (n : ℤ) (ρ : ℝ) (a : Fin 3) :
    IsStronglyContinuous (rotU n ρ a) :=
  isStronglyContinuous_psEquiv (isOneParamSubgroup_rotCurve a) n ρ


/-! ## Test vectors -/

/-- A **test vector** of the principal series `(n, ρ)`: a function `F` on `ℂ²`, homogeneous of
degree `(-1+iρ+k, -1+iρ-k)` (`k = n/2`) and infinitely differentiable on `ℂ² ∖ 0`. Its chart
`F(·, 1)` is a vector of `L²(ℂ)` (`toL2`). -/
structure PSTest (n : ℤ) (ρ : ℝ) where
  /-- The underlying function on `ℂ²`. -/
  toFun : C2 → ℂ
  /-- It is homogeneous of the degree of the principal series. -/
  homog : IsHomog n (ρ : ℂ) toFun
  /-- It is infinitely differentiable off the origin. -/
  smooth : ∀ ζ : C2, ζ ≠ 0 → ContDiffAt ℝ ∞ toFun ζ

namespace PSTest

variable {n : ℤ} {ρ : ℝ} (F : PSTest n ρ)

/-- A test vector is continuous off the origin. -/
lemma continuousAt {ζ : C2} (hζ : ζ ≠ 0) : ContinuousAt F.toFun ζ :=
  (F.smooth ζ hζ).continuousAt

/-- A test vector is differentiable off the origin. -/
lemma differentiableAt {ζ : C2} (hζ : ζ ≠ 0) : DifferentiableAt ℝ F.toFun ζ :=
  (F.smooth ζ hζ).differentiableAt (by simp)

/-- The points `(z, 1)` are nonzero. -/
lemma chartVec_ne_zero (z : ℂ) : (![z, 1] : C2) ≠ 0 := fun h => by
  have := congrFun h 1; simp at this

/-- The chart `z ↦ F(z, 1)` of a test vector is continuous. -/
lemma continuous_chart : Continuous (chart F.toFun) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ContinuousAt.comp (f := fun z : ℂ => (![z, 1] : C2)) (x := z)
    (F.continuousAt (chartVec_ne_zero z)) continuous_chartVec.continuousAt

/-- **Uniform decay along a compact piece of a continuous curve in `SL(2,ℂ)`.** For a continuous
curve `γ` and `δ > 0` there is `M` with `|F(γ(s)ᵀ (z, 1))| ≤ M (1+|z|²)⁻¹` for `|s| ≤ δ`, `z ∈ ℂ`.
Proof: by homogeneity `|F(λ ζ)| = |λ|⁻² |F(ζ)|`, and `F(γ(s)ᵀ ζ₀)` is continuous, hence bounded,
for `s ∈ [-δ, δ]` and `ζ₀` on the unit sphere. -/
theorem exists_bound {γ : ℝ → SL2C} (hγ : Continuous γ) (δ : ℝ) :
    ∃ M : ℝ, ∀ s ∈ Icc (-δ) δ, ∀ z : ℂ,
      ‖F.toFun ((γ s : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1])‖ ≤ M * (1 + ‖z‖ ^ 2)⁻¹ := by
  set S : Set C2 := {ζ | nsq ζ = 1} with hS
  have hnsq : Continuous nsq := by unfold nsq; fun_prop
  have hSc : IsCompact S := by
    refine (isCompact_closedBall (0 : C2) 1).of_isClosed_subset (isClosed_eq hnsq continuous_const)
      fun ζ hζ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    refine (norm_le_sqrt_nsq ζ c).trans ?_
    rw [show nsq ζ = 1 from hζ, Real.sqrt_one]
  have hK : IsCompact (Icc (-δ) δ ×ˢ S) := isCompact_Icc.prod hSc
  have hmap : Continuous fun p : ℝ × C2 => (γ p.1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ p.2 :=
    (((continuous_subtype_val.comp (hγ.comp continuous_fst)).matrix_transpose).matrix_mulVec
      continuous_snd)
  have hcont : ContinuousOn (fun p : ℝ × C2 =>
      ‖F.toFun ((γ p.1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ p.2)‖) (Icc (-δ) δ ×ˢ S) := by
    intro p hp
    have hp0 : p.2 ≠ 0 := by
      intro h0
      have h1 : nsq p.2 = 1 := hp.2
      rw [h0] at h1
      simp [nsq] at h1
    have hne := transpose_mulVec_ne_zero (γ p.1) hp0
    exact (ContinuousAt.comp (f := fun p : ℝ × C2 => (γ p.1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ p.2)
      (x := p) (F.continuousAt hne) hmap.continuousAt).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun s hs z => ?_⟩
  set N : ℝ := 1 + ‖z‖ ^ 2 with hN
  have hNpos : 0 < N := one_add_pos z
  set r : ℝ := Real.sqrt N with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hNpos
  have hr2 : r ^ 2 = N := Real.sq_sqrt hNpos.le
  set ζ₀ : C2 := ((r⁻¹ : ℝ) : ℂ) • (![z, 1] : C2) with hζ₀
  have hζ₀S : ζ₀ ∈ S := by
    show nsq ζ₀ = 1
    rw [hζ₀, nsq_smul, nsq_chart, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrpos),
      inv_pow, hr2]
    exact inv_mul_cancel₀ hNpos.ne'
  have hζ₀0 : ζ₀ ≠ 0 := fun h0 => by
    have h1 : nsq ζ₀ = 1 := hζ₀S
    rw [h0] at h1
    simp [nsq] at h1
  have hv := transpose_mulVec_ne_zero (γ s) hζ₀0
  have hdecomp : (![z, 1] : C2) = ((r : ℝ) : ℂ) • ζ₀ := by
    rw [hζ₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne']
    simp
  have hrc : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have h1 : F.toFun ((γ s : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1]) =
      mult n (ρ : ℂ) ((r : ℝ) : ℂ) * F.toFun ((γ s : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ζ₀) := by
    rw [hdecomp, mulVec_smul]
    exact F.homog _ _ hrc hv
  have h2 := hM (s, ζ₀) ⟨hs, hζ₀S⟩
  rw [norm_norm] at h2
  rw [h1, norm_mul, norm_mult n ρ hrc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, hr2]
  rw [← hN] at *
  calc N⁻¹ * ‖F.toFun ((γ s : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ζ₀)‖ ≤ N⁻¹ * M := by gcongr
    _ = M * N⁻¹ := mul_comm _ _

/-- The chart of a test vector decays like `(1+|z|²)⁻¹`. -/
theorem exists_chart_bound : ∃ M : ℝ, ∀ z : ℂ, ‖chart F.toFun z‖ ≤ M * (1 + ‖z‖ ^ 2)⁻¹ := by
  obtain ⟨M, hM⟩ := F.exists_bound (γ := fun _ => (1 : SL2C)) continuous_const 0
  refine ⟨M, fun z => ?_⟩
  simpa [chart] using hM 0 (by simp) z

/-- The chart of a test vector lies in `L²(ℂ)`. -/
lemma memLp : MemLp (chart F.toFun) 2 volume := by
  obtain ⟨M, hM⟩ := F.exists_chart_bound
  exact memLp_of_bound F.continuous_chart M hM

/-- **The vector of `L²(ℂ)` represented by the chart `F(·, 1)` of a test vector.** -/
noncomputable def toL2 : L2C := F.memLp.toLp (chart F.toFun)

/-- The class `F.toL2` is represented by the chart of `F`. -/
lemma coeFn_toL2 : (F.toL2 : ℂ → ℂ) =ᵐ[volume] chart F.toFun := F.memLp.coeFn_toLp

end PSTest

namespace PSTest

variable {n : ℤ} {ρ : ℝ}

/-- **The Lie algebra action on test vectors**: `dπ(X) F (ζ) = DF_ζ(Xᵀ ζ)` is again a test
vector, homogeneous of the same degree and infinitely differentiable off the origin; `X` is a
velocity of a curve through `1` in `SL(2,ℂ)`. -/
noncomputable def lieT (F : PSTest n ρ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∃ γ : ℝ → SL2C, IsCurveThrough γ X) : PSTest n ρ where
  toFun := lie X F.toFun
  homog := by
    obtain ⟨γ, hγ⟩ := hX
    exact isHomog_lie hγ F.homog fun ζ hζ => F.differentiableAt hζ
  smooth := fun ζ hζ => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ F.toFun) ζ :=
      (F.smooth ζ hζ).fderiv_right (m := ∞) (by simp)
    exact h1.clm_apply (mulVecCLM X).contDiff.contDiffAt

/-- The boost generator `dπ(K_a)` on test vectors. -/
noncomputable def dK (a : Fin 3) (F : PSTest n ρ) : PSTest n ρ :=
  F.lieT (boostGen a) ⟨boostCurve a, isCurveThrough_boostCurve a⟩

/-- The rotation generator `dπ(J_a)` on test vectors. -/
noncomputable def dJ (a : Fin 3) (F : PSTest n ρ) : PSTest n ρ :=
  F.lieT (rotGen a) ⟨rotCurve a, isCurveThrough_rotCurve a⟩

/-- The function of `lieT` is `dπ(X) F`. -/
lemma lieT_toFun (F : PSTest n ρ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∃ γ : ℝ → SL2C, IsCurveThrough γ X) : (F.lieT X hX).toFun = lie X F.toFun := rfl

/-- The function of `dK a F` is `dπ(K_a) F`. -/
lemma dK_toFun (a : Fin 3) (F : PSTest n ρ) : (F.dK a).toFun = lie (boostGen a) F.toFun := rfl

/-- The function of `dJ a F` is `dπ(J_a) F`. -/
lemma dJ_toFun (a : Fin 3) (F : PSTest n ρ) : (F.dJ a).toFun = lie (rotGen a) F.toFun := rfl

end PSTest

/-! ## The orbit of a test vector and its derivative -/

/-- **The orbit** `(t, z) ↦ G(γ(t)ᵀ (z, 1))`, the chart of `γ(t) · G`. -/
def orbit (γ : ℝ → SL2C) (G : C2 → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  G ((γ t : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1])

/-- **The `t`-derivative of the orbit** along a one-parameter subgroup `γ` with velocity `X` is
the orbit of the generator: `d/dt G(γ(t)ᵀ (z,1)) = (dπ(X) G)(γ(t)ᵀ (z,1))`. -/
theorem hasDerivAt_orbit {γ : ℝ → SL2C} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : IsOneParamSubgroup γ) (hX : IsCurveThrough γ X) {n : ℤ} {ρ : ℝ} (G : PSTest n ρ)
    (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => orbit γ G.toFun s z) (orbit γ (lie X G.toFun) t z) t := by
  have hne := transpose_mulVec_ne_zero (γ t) (PSTest.chartVec_ne_zero z)
  have h0 := hasDerivAt_actH γ X hX.1 hX.2 (G.differentiableAt hne)
  have e : ∀ u : ℝ, orbit γ G.toFun (t + u) z =
      actH (γ u) G.toFun ((γ t : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1]) := fun u => by
    simp only [orbit, actH, hγ.map_add, Matrix.SpecialLinearGroup.coe_mul, transpose_mul,
      mulVec_mulVec]
  have h1 : HasDerivAt (fun u => orbit γ G.toFun (t + u) z)
      (lie X G.toFun ((γ t : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1])) 0 := by
    simpa only [e] using h0
  rw [← sub_self t] at h1
  have h2 := HasDerivAt.comp_sub_const t t h1
  have h3 : (fun s => orbit γ G.toFun (t + (s - t)) z) = fun s => orbit γ G.toFun s z := by
    funext s; rw [add_sub_cancel]
  simp only [h3] at h2
  exact h2

/-! ## `L²` convergence of difference quotients with an integrable envelope -/

/-- **`L²` convergence of difference quotients with the envelope `C (1+|z|²)⁻¹`.** Let `Φ t z` be
differentiable in `t` with derivative `Φ' s z` for `|s| ≤ δ`, and `|Φ' s z| ≤ C (1+|z|²)⁻¹`. Then
the difference quotients `t⁻¹ (Φ t - Φ 0)` converge to `Φ' 0` in `L²(ℂ)` as `t → 0`: by the mean
value inequality they are dominated by `2 C (1+|z|²)⁻¹`, which is square integrable on `ℂ`, and
they converge pointwise. -/
theorem tendsto_eLpNorm_slope {Φ Φ' : ℝ → ℂ → ℂ} {δ C : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ t, AEStronglyMeasurable (Φ t) volume)
    (hmeas' : AEStronglyMeasurable (Φ' 0) volume)
    (hderiv : ∀ z, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' s z) s)
    (hbound : ∀ z, ∀ s ∈ Icc (-δ) δ, ‖Φ' s z‖ ≤ C * (1 + ‖z‖ ^ 2)⁻¹) :
    Tendsto (fun t : ℝ => eLpNorm (fun z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z) 2 volume)
      (𝓝[≠] 0) (𝓝 0) := by
  have hδ0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hC : 0 ≤ C := by
    have := hbound 0 0 hδ0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      inv_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set Ft : ℝ → ℂ → ℂ := fun t z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z with hFt
  have hFt_meas : ∀ t, AEStronglyMeasurable (Ft t) volume := fun t =>
    (((hmeas t).sub (hmeas 0)).const_mul _).sub hmeas'
  have hbd : ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ z, ‖Ft t z‖ ≤ 2 * C * (1 + ‖z‖ ^ 2)⁻¹ := by
    intro t ht0 htδ z
    have ht' : t ∈ Icc (-δ) δ := ⟨by linarith [(abs_lt.1 htδ).1], (abs_lt.1 htδ).2.le⟩
    have hsub : uIcc 0 t ⊆ Icc (-δ) δ := uIcc_subset_Icc hδ0 ht'
    have hmv := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Φ s z) (f' := fun s => Φ' s z) (C := C * (1 + ‖z‖ ^ 2)⁻¹)
      (fun s hs => (hderiv z s (hsub hs)).hasDerivWithinAt)
      (fun s hs => hbound z s (hsub hs)) left_mem_uIcc right_mem_uIcc
    have h1 : ‖(t : ℂ)⁻¹ * (Φ t z - Φ 0 z)‖ ≤ C * (1 + ‖z‖ ^ 2)⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hmv' : ‖Φ t z - Φ 0 z‖ ≤ C * (1 + ‖z‖ ^ 2)⁻¹ * |t| := by
        simpa [Real.norm_eq_abs] using hmv
      calc |t|⁻¹ * ‖Φ t z - Φ 0 z‖ ≤ |t|⁻¹ * (C * (1 + ‖z‖ ^ 2)⁻¹ * |t|) := by gcongr
        _ = C * (1 + ‖z‖ ^ 2)⁻¹ := by field_simp
    calc ‖Ft t z‖ ≤ ‖(t : ℂ)⁻¹ * (Φ t z - Φ 0 z)‖ + ‖Φ' 0 z‖ := norm_sub_le _ _
      _ ≤ C * (1 + ‖z‖ ^ 2)⁻¹ + C * (1 + ‖z‖ ^ 2)⁻¹ :=
          add_le_add h1 (hbound z 0 hδ0)
      _ = 2 * C * (1 + ‖z‖ ^ 2)⁻¹ := by ring
  set g : ℂ → ℝ := fun z => (2 * C * (1 + ‖z‖ ^ 2)⁻¹) ^ 2 with hg
  have hg_int : Integrable g volume := by
    have hi := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
      (by rw [Complex.finrank_real_complex]; norm_num)
    refine (hi.const_mul ((2 * C) ^ 2)).congr (Eventually.of_forall fun z => ?_)
    have hpos := one_add_pos z
    simp only [hg]
    rw [show (-4 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg hpos.le, Real.rpow_two]
    field_simp
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| < δ := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      simpa [Real.dist_eq] using ht)
    filter_upwards [h1, h2] with t a b using ⟨a, b⟩
  have hlim : Tendsto (fun t => ∫⁻ z, ‖Ft t z‖ₑ ^ (2 : ℝ)) (𝓝[≠] 0) (𝓝 (∫⁻ _ : ℂ, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun z => ENNReal.ofReal (g z)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun t => (hFt_meas t).enorm.pow_const _
    · filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      have hb := hbd t ht.1 ht.2 z
      calc ‖Ft t z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖Ft t z‖ ^ 2) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two]
        _ ≤ ENNReal.ofReal (g z) := by
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [hg]
            exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    · exact hg_int.lintegral_lt_top.ne
    · refine Filter.Eventually.of_forall fun z => ?_
      have hlimz : Tendsto (fun t => Ft t z) (𝓝[≠] 0) (𝓝 0) := by
        have h := ((hderiv z 0 hδ0).tendsto_slope_zero).sub_const (Φ' 0 z)
        rw [sub_self] at h
        refine h.congr fun t => ?_
        simp only [zero_add, hFt, Complex.real_smul, Complex.ofReal_inv]
      have h' := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hlimz)
      rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h'
      exact h'
  rw [lintegral_zero] at hlim
  have hlim2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim2
  refine hlim2.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hFt_meas t)]
  norm_num

/-- **The Stone difference quotient of a family of unitaries converges in `L²(ℂ)`** to `-i` times
the `t`-derivative at `0`. Let `Φ t` represent `U(t) ψ`, be differentiable in `t` with derivative
`Φ' s z` of size at most `C (1+|z|²)⁻¹` for `|s| ≤ δ`, and let `χ` be represented by `-i Φ' 0`.
Then `(1/i)(U(t) ψ - ψ)/t → χ` as `t → 0` (Stone's convention `U(t) = e^{itA}`, `A = -i d/dt`). -/
theorem tendsto_generatorQuotient_of_slope (U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)) (ψ χ : L2C)
    (Φ Φ' : ℝ → ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hψ : (ψ : ℂ → ℂ) =ᵐ[volume] Φ 0)
    (hU : ∀ t, (U t ψ : ℂ → ℂ) =ᵐ[volume] Φ t)
    (hχ : (χ : ℂ → ℂ) =ᵐ[volume] fun z => -Complex.I * Φ' 0 z)
    (hmeas' : AEStronglyMeasurable (Φ' 0) volume)
    (hderiv : ∀ z, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' s z) s)
    (hbound : ∀ z, ∀ s ∈ Icc (-δ) δ, ‖Φ' s z‖ ≤ C * (1 + ‖z‖ ^ 2)⁻¹) :
    Tendsto (generatorQuotient U ψ) (𝓝[≠] 0) (𝓝 χ) := by
  have hmeas : ∀ t, AEStronglyMeasurable (Φ t) volume := fun t =>
    (Lp.aestronglyMeasurable (U t ψ)).congr (hU t)
  have key := tendsto_eLpNorm_slope hδ hmeas hmeas' hderiv hbound
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine key.congr fun t => ?_
  have hrep : (((generatorQuotient U ψ t : L2C) : ℂ → ℂ) - (χ : ℂ → ℂ))
      =ᵐ[volume] (-Complex.I) • fun z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z := by
    filter_upwards [Lp.coeFn_smul (Complex.I * (t : ℂ))⁻¹ (U t ψ - ψ),
      Lp.coeFn_sub (U t ψ) ψ, hU t, hψ, hχ] with z e2 e3 e4 e5 e6
    rw [Pi.sub_apply]
    simp only [generatorQuotient]
    rw [e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, e6, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_inv, Complex.inv_I]
    ring
  rw [eLpNorm_congr_ae hrep, eLpNorm_const_smul, enorm_neg, ← ofReal_norm, Complex.norm_I]
  simp

/-! ## The Stone generators on test vectors -/

namespace PSTest

variable {n : ℤ} {ρ : ℝ}

/-- **`π(g)` of the class of a test vector is represented by `F(gᵀ (z, 1))`.** -/
lemma coeFn_psEquiv_toL2 (g : SL2C) (F : PSTest n ρ) :
    (psEquiv n ρ g F.toL2 : ℂ → ℂ) =ᵐ[volume]
      fun z => F.toFun ((g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1]) := by
  have h1 := principalSeries_chart n ρ g F.toFun F.toL2 F.coeFn_toL2
  filter_upwards [h1, ae_den_ne_zero g] with z hz hden
  rw [psEquiv_apply, hz]
  exact (chart_actH F.homog g hden).symm

/-- **The Stone difference quotients of a test vector converge in `L²(ℂ)`.** For a continuous
one-parameter subgroup `γ` of `SL(2,ℂ)` with velocity `X` at `1`, the Stone difference quotient
`(1/i)(π(γ(t)) ψ - ψ)/t` of `ψ = F(·, 1)` converges, as `t → 0`, to `-i` times the chart of
`dπ(X) F` (Stone's convention `U(t) = e^{itA}`, `A = -i d/dt`). -/
theorem tendsto_generatorQuotient_toL2 {γ : ℝ → SL2C} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : IsOneParamSubgroup γ) (hX : IsCurveThrough γ X) (F : PSTest n ρ) :
    Tendsto (generatorQuotient (fun t => psEquiv n ρ (γ t)) F.toL2) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • (F.lieT X ⟨γ, hX⟩).toL2)) := by
  obtain ⟨M, hM⟩ := (F.lieT X ⟨γ, hX⟩).exists_bound hγ.continuous 1
  have h0 : orbit γ F.toFun 0 = chart F.toFun := by
    funext z; simp [orbit, chart, hγ.map_zero]
  have hΦ'0 : orbit γ (lie X F.toFun) 0 = chart (F.lieT X ⟨γ, hX⟩).toFun := by
    funext z; simp [orbit, chart, hγ.map_zero, lieT_toFun]
  refine tendsto_generatorQuotient_of_slope (fun t => psEquiv n ρ (γ t)) _ _ (orbit γ F.toFun)
    (orbit γ (lie X F.toFun)) one_pos (C := M) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h0]; exact F.coeFn_toL2
  · exact fun t => coeFn_psEquiv_toL2 (γ t) F
  · filter_upwards [Lp.coeFn_smul (-Complex.I) (F.lieT X ⟨γ, hX⟩).toL2,
      (F.lieT X ⟨γ, hX⟩).coeFn_toL2] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, hΦ'0]
  · rw [hΦ'0]; exact (F.lieT X ⟨γ, hX⟩).continuous_chart.aestronglyMeasurable
  · exact fun z s _ => hasDerivAt_orbit hγ hX F s z
  · exact fun z s hs => hM s hs z

end PSTest

/-- **The `i`-multiple of the Stone generator on its domain**: `dπ(U) ψ = i · A ψ`, where `A` is
the limit of the Stone difference quotient `(1/i)(U(t) ψ - ψ)/t`, `t → 0`. It is the derivative
`d/dt U(t) ψ` at `0` and the value of the Lie algebra action `dπ`; it is only meaningful on the
domain `(generator U).domain`. -/
noncomputable def dpi (U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)) (ψ : L2C) : L2C :=
  Complex.I • limUnder (𝓝[≠] (0 : ℝ)) (generatorQuotient U ψ)

/-- On the domain of the generator, `dπ(U) ψ = i A ψ`. -/
lemma dpi_eq_of_tendsto {U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)} {ψ χ : L2C}
    (h : Tendsto (generatorQuotient U ψ) (𝓝[≠] 0) (𝓝 χ)) : dpi U ψ = Complex.I • χ := by
  rw [dpi, h.limUnder_eq]

namespace PSTest

variable {n : ℤ} {ρ : ℝ}

/-- **The class of a test vector lies in the domain of the Stone generator of `γ`, with
`A ψ = -i · chart(dπ(X) F)`.** -/
theorem exists_generator_toL2 {γ : ℝ → SL2C} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : IsOneParamSubgroup γ) (hX : IsCurveThrough γ X) (F : PSTest n ρ) :
    ∃ h : F.toL2 ∈ (generator (fun t => psEquiv n ρ (γ t))).domain,
      generator (fun t => psEquiv n ρ (γ t)) ⟨F.toL2, h⟩ =
        (-Complex.I) • (F.lieT X ⟨γ, hX⟩).toL2 :=
  (exists_generator_eq_iff _ _ _).2 (tendsto_generatorQuotient_toL2 hγ hX F)

/-- **`dπ(X)` of the class of a test vector is the class of `dπ(X) F`**:
`i A ψ = chart(dπ(X) F)`. -/
theorem dpi_toL2 {γ : ℝ → SL2C} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : IsOneParamSubgroup γ) (hX : IsCurveThrough γ X) (F : PSTest n ρ) :
    dpi (fun t => psEquiv n ρ (γ t)) F.toL2 = (F.lieT X ⟨γ, hX⟩).toL2 := by
  rw [dpi_eq_of_tendsto (tendsto_generatorQuotient_toL2 hγ hX F), smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- A test vector lies in the domain of the boost generator `A_{K_a}`, with
`A_{K_a} ψ = -i · (dπ(K_a) F)(·,1)`. -/
theorem exists_generator_boostU (a : Fin 3) (F : PSTest n ρ) :
    ∃ h : F.toL2 ∈ (generator (boostU n ρ a)).domain,
      generator (boostU n ρ a) ⟨F.toL2, h⟩ = (-Complex.I) • (F.dK a).toL2 :=
  exists_generator_toL2 (isOneParamSubgroup_boostCurve a) (isCurveThrough_boostCurve a) F

/-- A test vector lies in the domain of the rotation generator `A_{J_a}`, with
`A_{J_a} ψ = -i · (dπ(J_a) F)(·,1)`. -/
theorem exists_generator_rotU (a : Fin 3) (F : PSTest n ρ) :
    ∃ h : F.toL2 ∈ (generator (rotU n ρ a)).domain,
      generator (rotU n ρ a) ⟨F.toL2, h⟩ = (-Complex.I) • (F.dJ a).toL2 :=
  exists_generator_toL2 (isOneParamSubgroup_rotCurve a) (isCurveThrough_rotCurve a) F

/-- `dπ(K_a)` of the class of a test vector is the class of `dπ(K_a) F`. -/
theorem dpi_boostU_toL2 (a : Fin 3) (F : PSTest n ρ) :
    dpi (boostU n ρ a) F.toL2 = (F.dK a).toL2 :=
  dpi_toL2 (isOneParamSubgroup_boostCurve a) (isCurveThrough_boostCurve a) F

/-- `dπ(J_a)` of the class of a test vector is the class of `dπ(J_a) F`. -/
theorem dpi_rotU_toL2 (a : Fin 3) (F : PSTest n ρ) :
    dpi (rotU n ρ a) F.toL2 = (F.dJ a).toL2 :=
  dpi_toL2 (isOneParamSubgroup_rotCurve a) (isCurveThrough_rotCurve a) F

end PSTest

/-! ## The Casimirs from the Stone generators -/

/-- **The first Casimir from the Stone generators**,
`C₁ = Σ_a dπ(K_a)² - dπ(J_a)²` with `dπ(X) = i A_X`, where `A_X` is the Stone generator of
`t ↦ π_{n,ρ}(exp(t X))`. A total function on `L²(ℂ)`; it is meaningful on the vectors of
`InCasimirDomain`. -/
noncomputable def casimir1L2 (n : ℤ) (ρ : ℝ) (ψ : L2C) : L2C :=
  ∑ a, (dpi (boostU n ρ a) (dpi (boostU n ρ a) ψ) - dpi (rotU n ρ a) (dpi (rotU n ρ a) ψ))

/-- **The second Casimir from the Stone generators**, `C₂ = - Σ_a dπ(J_a) dπ(K_a)`. -/
noncomputable def casimir2L2 (n : ℤ) (ρ : ℝ) (ψ : L2C) : L2C :=
  -∑ a, dpi (rotU n ρ a) (dpi (boostU n ρ a) ψ)

/-- **The vectors on which the Casimirs are defined by the Stone generators**: for each
`a`, `ψ` and `dπ(K_a) ψ` lie in the domain of `A_{K_a}`, `ψ` and `dπ(J_a) ψ` lie in the domain of
`A_{J_a}`, and `dπ(K_a) ψ` lies in the domain of `A_{J_a}`. -/
def InCasimirDomain (n : ℤ) (ρ : ℝ) (ψ : L2C) : Prop :=
  ∀ a : Fin 3, ψ ∈ (generator (boostU n ρ a)).domain ∧
    dpi (boostU n ρ a) ψ ∈ (generator (boostU n ρ a)).domain ∧
    ψ ∈ (generator (rotU n ρ a)).domain ∧
    dpi (rotU n ρ a) ψ ∈ (generator (rotU n ρ a)).domain ∧
    dpi (boostU n ρ a) ψ ∈ (generator (rotU n ρ a)).domain

/-- The class of an almost everywhere finite sum is the sum of the classes. -/
lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2C) :
    ((∑ i ∈ s, f i : L2C) : ℂ → ℂ) =ᵐ[volume] fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z _
    simp
  | insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with z h1 h2
    simp only [Finset.sum_insert hi, h1, Pi.add_apply, h2]

namespace PSTest

variable {n : ℤ} {ρ : ℝ}

/-- A test vector is `C²` off the origin. -/
lemma contDiffAt_two (F : PSTest n ρ) : ∀ ζ : C2, ζ ≠ 0 → ContDiffAt ℝ 2 F.toFun ζ :=
  fun ζ hζ => (F.smooth ζ hζ).of_le (by simp)

/-- **Test vectors lie in the domain of the Casimirs.** -/
theorem inCasimirDomain_toL2 (F : PSTest n ρ) : InCasimirDomain n ρ F.toL2 := by
  intro a
  rw [dpi_boostU_toL2, dpi_rotU_toL2]
  exact ⟨(exists_generator_boostU a F).choose, (exists_generator_boostU a (F.dK a)).choose,
    (exists_generator_rotU a F).choose, (exists_generator_rotU a (F.dJ a)).choose,
    (exists_generator_rotU a (F.dK a)).choose⟩

/-- **The first Casimir from the Stone generators acts on a test vector by `k² - ρ² - 1`**
(`k = n/2`). -/
theorem casimir1L2_toL2 (F : PSTest n ρ) :
    casimir1L2 n ρ F.toL2 = ((n / 2 : ℂ) ^ 2 - (ρ : ℂ) ^ 2 - 1) • F.toL2 := by
  have e1 : ∀ a, dpi (boostU n ρ a) (dpi (boostU n ρ a) F.toL2) = ((F.dK a).dK a).toL2 := by
    intro a; rw [dpi_boostU_toL2, dpi_boostU_toL2]
  have e2 : ∀ a, dpi (rotU n ρ a) (dpi (rotU n ρ a) F.toL2) = ((F.dJ a).dJ a).toL2 := by
    intro a; rw [dpi_rotU_toL2, dpi_rotU_toL2]
  unfold casimir1L2
  simp only [e1, e2]
  have key : ∀ z, ∑ a, (chart ((F.dK a).dK a).toFun z - chart ((F.dJ a).dJ a).toFun z) =
      chartCasimir1 n (ρ : ℂ) (chart F.toFun) z := by
    intro z
    simp only [chartCasimir1, chartLie_chartLie (isCurveThrough_boostCurve _)
      (isCurveThrough_boostCurve _) F.homog F.contDiffAt_two,
      chartLie_chartLie (isCurveThrough_rotCurve _) (isCurveThrough_rotCurve _) F.homog
      F.contDiffAt_two]
    rfl
  have hterm : ∀ᵐ z ∂(volume : Measure ℂ), ∀ a : Fin 3,
      ((((F.dK a).dK a).toL2 - ((F.dJ a).dJ a).toL2 : L2C) : ℂ → ℂ) z =
        chart ((F.dK a).dK a).toFun z - chart ((F.dJ a).dJ a).toFun z := by
    rw [ae_all_iff]
    intro a
    filter_upwards [Lp.coeFn_sub ((F.dK a).dK a).toL2 ((F.dJ a).dJ a).toL2,
      ((F.dK a).dK a).coeFn_toL2, ((F.dJ a).dJ a).coeFn_toL2] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine Lp.ext ?_
  filter_upwards [coeFn_finset_sum Finset.univ
    (fun a => ((F.dK a).dK a).toL2 - ((F.dJ a).dJ a).toL2),
    Lp.coeFn_smul ((n / 2 : ℂ) ^ 2 - (ρ : ℂ) ^ 2 - 1) F.toL2, F.coeFn_toL2, hterm]
    with z h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  simp only [h4]
  rw [key z, chartCasimir1_eq F.homog F.contDiffAt_two z]

/-- **The second Casimir from the Stone generators acts on a test vector by `k ρ`**
(`k = n/2`). -/
theorem casimir2L2_toL2 (F : PSTest n ρ) :
    casimir2L2 n ρ F.toL2 = ((n / 2 : ℂ) * (ρ : ℂ)) • F.toL2 := by
  have e1 : ∀ a, dpi (rotU n ρ a) (dpi (boostU n ρ a) F.toL2) = ((F.dK a).dJ a).toL2 := by
    intro a; rw [dpi_boostU_toL2, dpi_rotU_toL2]
  unfold casimir2L2
  simp only [e1]
  have key : ∀ z, -∑ a, chart ((F.dK a).dJ a).toFun z =
      chartCasimir2 n (ρ : ℂ) (chart F.toFun) z := by
    intro z
    simp only [chartCasimir2, chartLie_chartLie (isCurveThrough_rotCurve _)
      (isCurveThrough_boostCurve _) F.homog F.contDiffAt_two]
    rfl
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_neg (∑ a, ((F.dK a).dJ a).toL2),
    coeFn_finset_sum Finset.univ (fun a => ((F.dK a).dJ a).toL2),
    Lp.coeFn_smul ((n / 2 : ℂ) * (ρ : ℂ)) F.toL2, F.coeFn_toL2,
    (ae_all_iff (ι := Fin 3)).2 (fun a => ((F.dK a).dJ a).coeFn_toL2)]
    with z h1 h2 h3 h4 h5
  rw [h1, Pi.neg_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  simp only [h5]
  rw [key z, chartCasimir2_eq F.homog F.contDiffAt_two z]

end PSTest

/-! ## Density of the test vectors -/

/-- A coordinate of `ζ ∈ ℂ²` is `C^∞`. -/
lemma contDiff_coord_inf (c : Fin 2) : ContDiff ℝ ∞ fun ζ : C2 => ζ c :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) c).contDiff

/-- `ζ ↦ |ζ₀|² + |ζ₁|²` is `C^∞`. -/
lemma contDiff_nsq_inf : ContDiff ℝ ∞ nsq := by
  unfold nsq
  exact ((contDiff_norm_sq ℝ).comp (contDiff_coord_inf 0)).add
    ((contDiff_norm_sq ℝ).comp (contDiff_coord_inf 1))

/-- `ζ ↦ (|ζ₀|² + |ζ₁|²)^c` is `C^∞` off the origin. -/
lemma contDiffAt_cpow_nsq_inf (c : ℂ) {ζ : C2} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ => ((nsq ζ : ℝ) : ℂ) ^ c) ζ := by
  have heq : (fun ζ => ((nsq ζ : ℝ) : ℂ) ^ c) =ᶠ[𝓝 ζ]
      fun ζ => cexp (((Real.log (nsq ζ) : ℝ) : ℂ) * c) := by
    filter_upwards [eventually_nsq_pos hζ] with ζ' h'
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h'.ne'), ← Complex.ofReal_log h'.le]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  refine ContDiffAt.cexp (ContDiffAt.mul ?_ contDiffAt_const)
  have hlog : ContDiffAt ℝ ∞ (fun ζ => Real.log (nsq ζ)) ζ :=
    (Real.contDiffAt_log.mpr (nsq_pos hζ).ne').comp ζ contDiff_nsq_inf.contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ζ hlog

/-- `ζ ↦ (|ζ₀|² + |ζ₁|²)^{-m/2}` is `C^∞` off the origin. -/
lemma contDiffAt_sqrt_inv_pow_inf (m : ℕ) {ζ : C2} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ => (((Real.sqrt (nsq ζ))⁻¹ ^ m : ℝ) : ℂ)) ζ := by
  have hs : ContDiffAt ℝ ∞ (fun ζ => Real.sqrt (nsq ζ)) ζ :=
    (Real.contDiffAt_sqrt (nsq_pos hζ).ne').comp ζ contDiff_nsq_inf.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun ζ => (Real.sqrt (nsq ζ))⁻¹) ζ :=
    (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (nsq_pos hζ)).ne').comp ζ hs
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (hi.pow m)

/-- The linear forms `ζ ↦ lform p q i ζ c` are `C^∞`. -/
lemma contDiff_lform_apply_inf (p q : ℕ) (i : Fin (p + q)) (c : Fin 2) :
    ContDiff ℝ ∞ fun ζ : C2 => lform p q i ζ c := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [lform] using contDiff_coord_inf c
  · simp only [lform, Fin.addCases_right]
    have hc : ∀ d : Fin 2, ContDiff ℝ ∞ fun ζ : C2 => conj (ζ d) := fun d =>
      Complex.conjCLE.contDiff.comp (contDiff_coord_inf d)
    fin_cases c
    · simpa [epsConj] using hc 1
    · simpa [epsConj] using (hc 0).neg

/-- The contractions `Λ(v)` are `C^∞`. -/
lemma contDiff_lam_inf (p q : ℕ) (v : Str (p + q) → ℂ) : ContDiff ℝ ∞ (lam p q v) := by
  unfold lam
  exact ContDiff.sum fun t _ =>
    contDiff_const.mul (contDiff_prod fun i _ => contDiff_lform_apply_inf p q i (t i))

/-- **The SU(2)-finite vectors are `C^∞`** on `ℂ² ∖ 0`. -/
theorem contDiffAt_hvec_inf (p q : ℕ) (ρ : ℝ) (x : Fin (p + q + 1) → ℂ) {ζ : C2} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (hvec p q ρ x) ζ :=
  ((contDiffAt_cpow_nsq_inf _ hζ).mul (contDiffAt_sqrt_inv_pow_inf _ hζ)).mul
    (contDiff_lam_inf p q _).contDiffAt

/-- **The SU(2)-finite vector `hvec p q ρ x` as a test vector**, for `p - q = n`. -/
noncomputable def hvecTest {n : ℤ} {p q : ℕ} (hpq : (p : ℤ) - q = n) (ρ : ℝ)
    (x : Fin (p + q + 1) → ℂ) : PSTest n ρ where
  toFun := hvec p q ρ x
  homog := isHomog_hvec hpq ρ x
  smooth := fun _ hζ => contDiffAt_hvec_inf p q ρ x hζ

/-- **The vectors `suV n ρ ℓ x` of the SU(2) decomposition are multiples of classes of test
vectors.** -/
theorem suV_mem_span (n : ℤ) (ρ : ℝ) (ℓ : ℕ) (x : Espace (dsp n ℓ)) :
    suV n ρ ℓ x ∈ Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2) := by
  have hpq : ((ℓ + p0 n : ℕ) : ℤ) - ((ℓ + q0 n : ℕ) : ℤ) = n := by
    have := p0_sub_q0 n; push_cast; omega
  have h : suV n ρ ℓ x = ((nrmA (tlin (ℓ + p0 n) (ℓ + q0 n) ρ))⁻¹ : ℂ) •
      (hvecTest hpq ρ x.ofLp).toL2 := rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hvecTest hpq ρ x.ofLp, rfl⟩)

/-- **The test vectors are dense in `L²(ℂ)`**: the classes of the charts of test vectors span a
dense subspace. By the SU(2) decomposition (`iSup_range_suV_orthogonal`) the ranges of the
isometries `suV n ρ ℓ` span a dense subspace, and each of them is spanned by test vectors. -/
theorem topologicalClosure_span_toL2 (n : ℤ) (ρ : ℝ) :
    (Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2)).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← Submodule.topologicalClosure_eq_top_iff.mpr (iSup_range_suV_orthogonal n ρ)]
  refine Submodule.topologicalClosure_mono (iSup_le fun ℓ => ?_)
  rintro _ ⟨x, rfl⟩
  exact suV_mem_span n ρ ℓ x

/-! ## The Casimirs of the principal series on `L²(ℂ)` -/

/-- **The Casimir values of the principal series `(k, ρ)` as operators on `L²(ℂ)`**
(`n = 2k`, `ρ ∈ ℝ`). For every test vector `F` (a function on `ℂ²` that is homogeneous of degree
`(-1+iρ+k, -1+iρ-k)` and `C^∞` off the origin), the class `ψ` of its chart `F(·, 1)` lies in the
domain of the Casimirs built from the Stone generators `A_X` of the strongly continuous
one-parameter unitary groups `t ↦ π_{n,ρ}(exp(t K_a))`, `t ↦ π_{n,ρ}(exp(t J_a))`, and, with
`dπ(X) = i A_X`,

  `Σ_a (dπ(K_a)² - dπ(J_a)²) ψ = (k² - ρ² - 1) ψ`,   `- Σ_a dπ(J_a) dπ(K_a) ψ = k ρ ψ`.

The classes of the charts of test vectors span a dense subspace of `L²(ℂ)`. -/
theorem principalSeries_casimir_L2 (n : ℤ) (ρ : ℝ) :
    (∀ F : PSTest n ρ, InCasimirDomain n ρ F.toL2 ∧
      casimir1L2 n ρ F.toL2 = ((n / 2 : ℂ) ^ 2 - (ρ : ℂ) ^ 2 - 1) • F.toL2 ∧
      casimir2L2 n ρ F.toL2 = ((n / 2 : ℂ) * (ρ : ℂ)) • F.toL2) ∧
    (Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2)).topologicalClosure = ⊤ :=
  ⟨fun F => ⟨F.inCasimirDomain_toL2, F.casimir1L2_toL2, F.casimir2L2_toL2⟩,
    topologicalClosure_span_toL2 n ρ⟩

/-! ## The domain of the Casimirs and their values on the span of the test vectors -/

/-- On the domain of the generator, `dπ(U) ψ = i A ψ`. -/
lemma dpi_eq_generator {U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)} {ψ : L2C}
    (h : ψ ∈ (generator U).domain) : dpi U ψ = Complex.I • generator U ⟨ψ, h⟩ := rfl

/-- `dπ(U)` is additive on the domain of the generator. -/
lemma dpi_add {U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)} {ψ φ : L2C} (hψ : ψ ∈ (generator U).domain)
    (hφ : φ ∈ (generator U).domain) : dpi U (ψ + φ) = dpi U ψ + dpi U φ := by
  have h := (generator U).map_add ⟨ψ, hψ⟩ ⟨φ, hφ⟩
  rw [dpi_eq_generator (add_mem hψ hφ), dpi_eq_generator hψ, dpi_eq_generator hφ, ← smul_add, ← h]
  rfl

/-- `dπ(U)` is homogeneous on the domain of the generator. -/
lemma dpi_smul {U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)} {ψ : L2C} (c : ℂ) (hψ : ψ ∈ (generator U).domain) :
    dpi U (c • ψ) = c • dpi U ψ := by
  have h := (generator U).map_smul c ⟨ψ, hψ⟩
  rw [dpi_eq_generator ((generator U).domain.smul_mem c hψ), dpi_eq_generator hψ, smul_comm,
    ← h]
  rfl

/-- `dπ(U) 0 = 0`. -/
lemma dpi_zero (U : ℝ → (L2C ≃ₗᵢ[ℂ] L2C)) : dpi U 0 = 0 := by
  have : generatorQuotient U 0 = fun _ => 0 := funext fun t => by simp [generatorQuotient]
  rw [dpi, this, tendsto_const_nhds.limUnder_eq, smul_zero]

/-- **The domain of the Casimirs** from the Stone generators: the subspace of `InCasimirDomain`
vectors. -/
def casimirDomain (n : ℤ) (ρ : ℝ) : Submodule ℂ L2C where
  carrier := {ψ | InCasimirDomain n ρ ψ}
  add_mem' := by
    intro ψ φ hψ hφ a
    obtain ⟨h1ψ, h2ψ, h3ψ, h4ψ, h5ψ⟩ := hψ a
    obtain ⟨h1φ, h2φ, h3φ, h4φ, h5φ⟩ := hφ a
    refine ⟨add_mem h1ψ h1φ, ?_, add_mem h3ψ h3φ, ?_, ?_⟩
    · rw [dpi_add h1ψ h1φ]; exact add_mem h2ψ h2φ
    · rw [dpi_add h3ψ h3φ]; exact add_mem h4ψ h4φ
    · rw [dpi_add h1ψ h1φ]; exact add_mem h5ψ h5φ
  zero_mem' := by
    intro a
    simp only [dpi_zero]
    exact ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
  smul_mem' := by
    intro c ψ hψ a
    obtain ⟨h1, h2, h3, h4, h5⟩ := hψ a
    refine ⟨Submodule.smul_mem _ c h1, ?_, Submodule.smul_mem _ c h3, ?_, ?_⟩
    · rw [dpi_smul c h1]; exact Submodule.smul_mem _ c h2
    · rw [dpi_smul c h3]; exact Submodule.smul_mem _ c h4
    · rw [dpi_smul c h1]; exact Submodule.smul_mem _ c h5

/-- `C₁` is additive on its domain. -/
lemma casimir1L2_add {n : ℤ} {ρ : ℝ} {ψ φ : L2C} (hψ : ψ ∈ casimirDomain n ρ)
    (hφ : φ ∈ casimirDomain n ρ) :
    casimir1L2 n ρ (ψ + φ) = casimir1L2 n ρ ψ + casimir1L2 n ρ φ := by
  unfold casimir1L2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h1ψ, h2ψ, h3ψ, h4ψ, -⟩ := hψ a
  obtain ⟨h1φ, h2φ, h3φ, h4φ, -⟩ := hφ a
  rw [dpi_add h1ψ h1φ, dpi_add h2ψ h2φ, dpi_add h3ψ h3φ, dpi_add h4ψ h4φ]
  abel

/-- `C₂` is additive on its domain. -/
lemma casimir2L2_add {n : ℤ} {ρ : ℝ} {ψ φ : L2C} (hψ : ψ ∈ casimirDomain n ρ)
    (hφ : φ ∈ casimirDomain n ρ) :
    casimir2L2 n ρ (ψ + φ) = casimir2L2 n ρ ψ + casimir2L2 n ρ φ := by
  unfold casimir2L2
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h1ψ, -, -, -, h5ψ⟩ := hψ a
  obtain ⟨h1φ, -, -, -, h5φ⟩ := hφ a
  rw [dpi_add h1ψ h1φ, dpi_add h5ψ h5φ]

/-- `C₁` is homogeneous on its domain. -/
lemma casimir1L2_smul {n : ℤ} {ρ : ℝ} (c : ℂ) {ψ : L2C} (hψ : ψ ∈ casimirDomain n ρ) :
    casimir1L2 n ρ (c • ψ) = c • casimir1L2 n ρ ψ := by
  unfold casimir1L2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h1, h2, h3, h4, -⟩ := hψ a
  rw [dpi_smul c h1, dpi_smul c h2, dpi_smul c h3, dpi_smul c h4, smul_sub]

/-- `C₂` is homogeneous on its domain. -/
lemma casimir2L2_smul {n : ℤ} {ρ : ℝ} (c : ℂ) {ψ : L2C} (hψ : ψ ∈ casimirDomain n ρ) :
    casimir2L2 n ρ (c • ψ) = c • casimir2L2 n ρ ψ := by
  unfold casimir2L2
  rw [smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h1, -, -, -, h5⟩ := hψ a
  rw [dpi_smul c h1, dpi_smul c h5]

/-- **The span of the test vectors lies in the domain of the Casimirs.** -/
theorem span_toL2_le_casimirDomain (n : ℤ) (ρ : ℝ) :
    Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2) ≤ casimirDomain n ρ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨F, rfl⟩
  exact F.inCasimirDomain_toL2

/-- **The first Casimir acts by `k² - ρ² - 1` on the span of the test vectors.** -/
theorem casimir1L2_eq_of_mem_span {n : ℤ} {ρ : ℝ} {ψ : L2C}
    (hψ : ψ ∈ Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2)) :
    casimir1L2 n ρ ψ = ((n / 2 : ℂ) ^ 2 - (ρ : ℂ) ^ 2 - 1) • ψ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact F.casimir1L2_toL2
  | zero =>
    simp [casimir1L2, dpi_zero]
  | add x y hx hy ihx ihy =>
    rw [casimir1L2_add (span_toL2_le_casimirDomain n ρ hx) (span_toL2_le_casimirDomain n ρ hy),
      ihx, ihy, smul_add]
  | smul c x hx ihx =>
    rw [casimir1L2_smul c (span_toL2_le_casimirDomain n ρ hx), ihx, smul_comm]

/-- **The second Casimir acts by `k ρ` on the span of the test vectors.** -/
theorem casimir2L2_eq_of_mem_span {n : ℤ} {ρ : ℝ} {ψ : L2C}
    (hψ : ψ ∈ Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2)) :
    casimir2L2 n ρ ψ = ((n / 2 : ℂ) * (ρ : ℂ)) • ψ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact F.casimir2L2_toL2
  | zero => simp [casimir2L2, dpi_zero]
  | add x y hx hy ihx ihy =>
    rw [casimir2L2_add (span_toL2_le_casimirDomain n ρ hx) (span_toL2_le_casimirDomain n ρ hy),
      ihx, ihy, smul_add]
  | smul c x hx ihx =>
    rw [casimir2L2_smul c (span_toL2_le_casimirDomain n ρ hx), ihx, smul_comm]

/-- **The Casimirs act by scalars on a dense subspace of their domain.** The span of the classes of
the test vectors is dense in `L²(ℂ)`, lies in the domain of the Casimirs, and there
`C₁ = k² - ρ² - 1` and `C₂ = k ρ`. -/
theorem casimir_L2_dense_domain (n : ℤ) (ρ : ℝ) :
    ∃ D : Submodule ℂ L2C, D.topologicalClosure = ⊤ ∧ D ≤ casimirDomain n ρ ∧
      (∀ ψ ∈ D, casimir1L2 n ρ ψ = ((n / 2 : ℂ) ^ 2 - (ρ : ℂ) ^ 2 - 1) • ψ ∧
        casimir2L2 n ρ ψ = ((n / 2 : ℂ) * (ρ : ℂ)) • ψ) :=
  ⟨Submodule.span ℂ (Set.range fun F : PSTest n ρ => F.toL2), topologicalClosure_span_toL2 n ρ,
    span_toL2_le_casimirDomain n ρ, fun _ hψ =>
      ⟨casimir1L2_eq_of_mem_span hψ, casimir2L2_eq_of_mem_span hψ⟩⟩

end Lightlike.Lorentz
