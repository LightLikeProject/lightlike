import Lightlike.Lorentz.PlancherelOperator
import Lightlike.OperatorAlgebras.HilbertSchmidtBasis

/-!
# Integral operators with square-integrable kernels are Hilbert–Schmidt

For a map `T` of `L²(ℂ)` given by an integral kernel `K` that is jointly measurable and
square integrable on `ℂ × ℂ`, `Σᵢ ‖T bᵢ‖² = ∫∫ |K(z, w)|² d²w d²z` for every Hilbert basis `(bᵢ)`
(`hasSum_norm_sq_kernel`).

## Main results

* `hasSum_norm_sq_kernel`: the Hilbert–Schmidt square sum of an integral operator is the integral
  of the squared kernel.
* `plancherel_hilbertSchmidt`: the Plancherel formula of `SL(2,ℂ)` with the Hilbert–Schmidt square sums of
  `π_{n,ρ}(f)` in any Hilbert basis.
* `inner_piOp_selfConv`, `plancherel_trace_operator`: `⟪φ, π(f* ∗ f) φ⟫ = ‖π(f) φ‖²`, so the trace
  sums of `π(f* ∗ f)` in any Hilbert basis are `∫ K(z, z) d²z`, and the trace form of the formula
  holds with operator traces for functions `f* ∗ f`.
* `plancherel_hilbertSchmidt_perezRovelli`, `plancherel_hilbertSchmidt_ruhl`: the Hilbert–Schmidt
  form in the variables of Perez–Rovelli and of Rühl.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff

namespace Lightlike.Lorentz

/-- An orthonormal family in a second countable inner product space is countable: the balls of
radius `1/2` about its members are pairwise disjoint, and a countable basis separates them. -/
lemma countable_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SecondCountableTopology H] {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) :
    Countable ι := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis H
  have h : ∀ i, ∃ u ∈ B, v i ∈ u ∧ u ⊆ Metric.ball (v i) (1 / 2) := fun i =>
    hB.exists_subset_of_mem_open (Metric.mem_ball_self (by norm_num)) Metric.isOpen_ball
  choose u hu hvu hsub using h
  have hinj : Function.Injective (fun i => (⟨u i, hu i⟩ : B)) := by
    intro i j hij
    by_contra hne
    have heq : u i = u j := congrArg Subtype.val hij
    have h1 : dist (v j) (v i) < 1 / 2 := hsub i (heq ▸ hvu j)
    have h2 : ‖v j - v i‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv.inner_eq_zero (Ne.symm hne), hv.1 i, hv.1 j]
      norm_num
    rw [dist_eq_norm] at h1
    nlinarith [norm_nonneg (v j - v i)]
  have : Countable B := hBc.to_subtype
  exact hinj.countable

/-- `‖φ‖² = ∫ |φ|²` in `L²(ℂ)`. -/
lemma norm_sq_L2C (φ : L2C) : ‖φ‖ ^ 2 = ∫ z, ‖φ z‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner φ φ)]
  congr 1
  funext x
  exact inner_self_eq_norm_sq (φ x)

open scoped Classical in
/-- The conjugated row `w ↦ conj (K z w)` of a kernel as an element of `L²(ℂ)` (`0` if the row
is not square integrable). -/
noncomputable def kernelRow (K : ℂ → ℂ → ℂ) (z : ℂ) : L2C :=
  if h : MemLp (fun w => conj (K z w)) 2 volume then h.toLp _ else 0

/-- The row element agrees almost everywhere with `w ↦ conj (K z w)`. -/
lemma kernelRow_ae {K : ℂ → ℂ → ℂ} {z : ℂ} (h : MemLp (fun w => conj (K z w)) 2 volume) :
    kernelRow K z =ᵐ[volume] fun w => conj (K z w) := by
  simp only [kernelRow, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- `⟪conj K(z, ·), φ⟫ = ∫ K(z, w) φ(w) d²w`. -/
lemma inner_kernelRow {K : ℂ → ℂ → ℂ} {z : ℂ} (h : MemLp (fun w => conj (K z w)) 2 volume)
    (φ : L2C) : ⟪kernelRow K z, φ⟫_ℂ = ∫ w, K z w * φ w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kernelRow_ae h] with w hw
  rw [RCLike.inner_apply', hw, Complex.conj_conj]

/-- `‖conj K(z, ·)‖² = ∫ |K(z, w)|² d²w` for a square integrable row. -/
lemma norm_sq_kernelRow {K : ℂ → ℂ → ℂ} {z : ℂ} (h : MemLp (fun w => conj (K z w)) 2 volume) :
    ‖kernelRow K z‖ ^ 2 = ∫ w, ‖K z w‖ ^ 2 := by
  rw [norm_sq_L2C]
  refine integral_congr_ae ?_
  filter_upwards [kernelRow_ae h] with w hw
  rw [hw, Complex.norm_conj]

/-- **The Hilbert–Schmidt square sum of an integral operator on `L²(ℂ)`**: if `T φ = ∫ K(·, w) φ(w) d²w`
almost everywhere for every `φ ∈ L²(ℂ)`, with `K` jointly measurable and `|K|²` integrable on
`ℂ × ℂ`, then for every Hilbert basis `(bᵢ)` of `L²(ℂ)`,
`Σᵢ ‖T bᵢ‖² = ∫ ∫ |K(z, w)|² d²w d²z`. -/
theorem hasSum_norm_sq_kernel (K : ℂ → ℂ → ℂ) (T : L2C → L2C)
    (hKm : AEStronglyMeasurable (fun p : ℂ × ℂ => K p.1 p.2)
      ((volume : Measure ℂ).prod volume))
    (hKi : Integrable (fun p : ℂ × ℂ => ‖K p.1 p.2‖ ^ 2) ((volume : Measure ℂ).prod volume))
    (hT : ∀ φ : L2C, T φ =ᵐ[volume] fun z => ∫ w, K z w * φ w)
    {ι : Type*} (b : HilbertBasis ι ℂ L2C) :
    HasSum (fun i => ‖T (b i)‖ ^ 2) (∫ z, ∫ w, ‖K z w‖ ^ 2) := by
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  have : Countable ι := countable_of_orthonormal b.orthonormal
  have hG : ∀ᵐ z : ℂ, MemLp (fun w => conj (K z w)) 2 volume := by
    filter_upwards [hKm.prodMk_left, hKi.prod_right_ae] with z h1 h2
    exact (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable h1)).2 (by simpa using h2)
  have hall : ∀ᵐ z : ℂ, MemLp (fun w => conj (K z w)) 2 volume ∧
      ∀ i, T (b i) z = ∫ w, K z w * b i w := by
    filter_upwards [hG, ae_all_iff.2 fun i => hT (b i)] with z h1 h2 using ⟨h1, h2⟩
  have hsq : ∀ i, Integrable (fun z => ‖T (b i) z‖ ^ 2) volume := fun i =>
    (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable (T (b i))).aestronglyMeasurable).1
      (Lp.memLp (T (b i)))
  have hI : Integrable (fun z => ∫ w, ‖K z w‖ ^ 2) volume := hKi.integral_prod_left
  have hpt : ∀ᵐ z : ℂ, ∑' i, ENNReal.ofReal (‖T (b i) z‖ ^ 2) =
      ENNReal.ofReal (∫ w, ‖K z w‖ ^ 2) := by
    filter_upwards [hall] with z ⟨hz, hzi⟩
    have hs : HasSum (fun i => ‖T (b i) z‖ ^ 2) (‖kernelRow K z‖ ^ 2) := by
      have := Lightlike.OperatorAlgebras.hasSum_norm_sq_inner_basis b (kernelRow K z)
      convert this using 2 with i
      rw [hzi i, ← inner_kernelRow hz, norm_inner_symm]
    rw [← norm_sq_kernelRow hz, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => sq_nonneg _) hs.summable]
  have hmeas : ∀ i, AEMeasurable (fun z => ENNReal.ofReal (‖T (b i) z‖ ^ 2)) volume := fun i =>
    ((Lp.stronglyMeasurable (T (b i))).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
  have hsum : ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ENNReal.ofReal (∫ z, ∫ w, ‖K z w‖ ^ 2) := by
    have e1 : ∀ i, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
        ∫⁻ z, ENNReal.ofReal (‖T (b i) z‖ ^ 2) := fun i => by
      rw [norm_sq_L2C, ofReal_integral_eq_lintegral_ofReal (hsq i)
        (Eventually.of_forall fun z => sq_nonneg _)]
    simp_rw [e1]
    rw [← lintegral_tsum hmeas, lintegral_congr_ae hpt,
      ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z =>
        integral_nonneg fun w => sq_nonneg _)]
  have hne : ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) ≠ (⊤ : ℝ≥0∞) := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.hasSum_toReal hne
  have h2 : ∑' i, (ENNReal.ofReal (‖T (b i)‖ ^ 2)).toReal = ∫ z, ∫ w, ‖K z w‖ ^ 2 := by
    rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top), hsum,
      ENNReal.toReal_ofReal (integral_nonneg fun z => integral_nonneg fun w => sq_nonneg _)]
  rw [h2] at h1
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h1

/-- The kernel `psKernel n ρ f` is jointly a.e. strongly measurable on `ℂ × ℂ` for continuous `f`. -/
lemma aestronglyMeasurable_psKernel (n : ℤ) (ρ : ℝ) {f : SL2C → ℂ} (hf : Continuous f) :
    AEStronglyMeasurable (fun p : ℂ × ℂ => psKernel n ρ f p.1 p.2) ((volume : Measure ℂ).prod volume) := by
  have hG : StronglyMeasurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) =>
      f (chartPt x.1.1 x.1.2 x.2) * mult n ρ x.2.2) := by
    refine Measurable.stronglyMeasurable ?_
    refine (hf.measurable.comp ?_).mul ((measurable_mult n ρ).comp (measurable_snd.comp measurable_snd))
    exact measurable_fixChart_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk
      ((continuous_fst.comp continuous_snd).matrixVecCons ((continuous_snd.comp continuous_fst).matrixVecCons
        ((continuous_snd.comp continuous_snd).matrixVecCons continuous_const))).measurable)
  exact (hG.integral_prod_right' (ν := (volume : Measure (ℂ × ℂ)))).aestronglyMeasurable

/-- **The Plancherel formula with Hilbert–Schmidt norms.** For `f` the restriction of a smooth compactly
supported function on `2 × 2` arrays and every Hilbert basis `(bᵢ)` of `L²(ℂ)`: the Hilbert–Schmidt square sum
`Σᵢ ‖π_{n,ρ}(f) bᵢ‖²` of `π_{n,ρ}(f) = ∫ f(g) π_{n,ρ}(g) dg` converges to `∫∫ |K_f|²` for every `(n, ρ)`, and
`Σ_n ∫ (n² + 4ρ²) ‖π_{n,ρ}(f)‖²_HS dρ = 16 π⁴ ∫ |f|² dg`. -/
theorem plancherel_hilbertSchmidt {f : SL2C → ℂ} {F : (Fin 2 → Fin 2 → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) (hfF : ∀ g : SL2C, f g = F (toArr g)) {ι : Type*} (b : HilbertBasis ι ℂ L2C) :
    (∀ (n : ℤ) (ρ : ℝ), HasSum (fun i => ‖piOp n ρ f (b i)‖ ^ 2) (∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2)) ∧
    HasSum (fun n : ℤ => ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∑' i, ‖piOp n ρ f (b i)‖ ^ 2)
      (16 * Real.pi ^ 4 * ∫ g, ‖f g‖ ^ 2 ∂haarC) := by
  have hf : Continuous f := by
    rw [funext hfF]; exact hF.continuous.comp isClosedEmbedding_toArr.continuous
  obtain ⟨h1, h2, -, h4⟩ := plancherel hF hs hfF
  have hT := (plancherel_piOp hF hs hfF).1
  have hKi : ∀ (n : ℤ) (ρ : ℝ), Integrable (fun p : ℂ × ℂ => ‖psKernel n ρ f p.1 p.2‖ ^ 2)
      ((volume : Measure ℂ).prod volume) := fun n ρ => by
    have hm := ((aestronglyMeasurable_psKernel n ρ hf).norm.pow 2)
    refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall fun z => h1 n ρ z, ?_⟩
    refine (h2 n ρ).congr (Filter.Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp
  have hswap : ∀ (n : ℤ) (ρ : ℝ), ∫ z, ∫ w, ‖psKernel n ρ f z w‖ ^ 2 =
      ∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2 := fun n ρ =>
    integral_integral_swap (f := fun z w => ‖psKernel n ρ f z w‖ ^ 2) (hKi n ρ)
  have hHS : ∀ (n : ℤ) (ρ : ℝ), HasSum (fun i => ‖piOp n ρ f (b i)‖ ^ 2)
      (∫ z, ∫ w, ‖psKernel n ρ f z w‖ ^ 2) := fun n ρ =>
    hasSum_norm_sq_kernel (psKernel n ρ f) (piOp n ρ f) (aestronglyMeasurable_psKernel n ρ hf) (hKi n ρ)
      (hT n ρ) b
  refine ⟨fun n ρ => hswap n ρ ▸ hHS n ρ, ?_⟩
  have e : (fun n : ℤ => ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∑' i, ‖piOp n ρ f (b i)‖ ^ 2) =
      fun n : ℤ => ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2 := by
    funext n
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    simp only
    rw [(hHS n ρ).tsum_eq, hswap]
  rw [e]
  exact h4

/-- The integrand of `π_{n,ρ}(f* ∗ f) φ` as a function of the pair `(h, g)`,
`(h, g) ↦ conj f(h) f(h g) π(g) φ`, is integrable for `f` continuous with compact support: it is
continuous and vanishes off `K × K⁻¹K`, `K` the support of `f`. -/
lemma integrable_selfConv_smul (n : ℤ) (ρ : ℝ) {f : SL2C → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (φ : L2C) :
    Integrable (Function.uncurry fun (h g : SL2C) =>
      (conj (f h) * f (h * g)) • principalSeries n ρ g φ) (haarC.prod haarC) := by
  have hK : IsCompact (tsupport f) := hfc
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact ((Complex.continuous_conj.comp (hf.comp continuous_fst)).mul
      (hf.comp (continuous_fst.mul continuous_snd))).smul
      ((continuous_principalSeries n ρ φ).comp continuous_snd)
  · refine HasCompactSupport.intro (hK.prod (hK.inv.mul hK)) fun p hp => ?_
    obtain ⟨h, g⟩ := p
    simp only [Function.uncurry_apply_pair]
    by_cases h1 : f h = 0
    · simp [h1]
    by_cases h2 : f (h * g) = 0
    · simp [h2]
    refine absurd ⟨subset_tsupport f h1, ?_⟩ hp
    have hg : g = h⁻¹ * (h * g) := by group
    rw [hg]
    exact Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport f h1)) (subset_tsupport f h2)

/-- **`π_{n,ρ}(f* ∗ f)` is `π(f)* π(f)` on the diagonal**: for `f` continuous with compact support,
`⟪φ, π(f* ∗ f) φ⟫ = ‖π(f) φ‖²`. The proof writes `π(f* ∗ f) φ = ∫ conj f(h) π(h⁻¹) π(f) φ dh` by Fubini
and the left invariance of the Haar measure, and uses the unitarity of `π(h)`. -/
theorem inner_piOp_selfConv (n : ℤ) (ρ : ℝ) {f : SL2C → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (φ : L2C) :
    ⟪φ, piOp n ρ (selfConv f) φ⟫_ℂ = ((‖piOp n ρ f φ‖ ^ 2 : ℝ) : ℂ) := by
  set ψ := piOp n ρ f φ with hψ
  have hΦ := integrable_selfConv_smul n ρ hf hfc φ
  have hrow : ∀ h : SL2C, ∫ g, (conj (f h) * f (h * g)) • principalSeries n ρ g φ ∂haarC =
      conj (f h) • principalSeries n ρ h⁻¹ ψ := by
    intro h
    simp_rw [mul_smul]
    rw [integral_smul]
    congr 1
    have hG : ∀ g : SL2C, f (h * g) • principalSeries n ρ g φ =
        (fun k => principalSeries n ρ h⁻¹ (f k • principalSeries n ρ k φ)) (h * g) := by
      intro g
      simp only [map_smul]
      congr 1
      rw [show principalSeries n ρ h⁻¹ (principalSeries n ρ (h * g) φ) =
          (principalSeries n ρ h⁻¹ * principalSeries n ρ (h * g)) φ from rfl,
        ← principalSeries_mul, inv_mul_cancel_left]
    simp_rw [hG]
    rw [integral_mul_left_eq_self (fun k => principalSeries n ρ h⁻¹ (f k • principalSeries n ρ k φ)) h,
      ContinuousLinearMap.integral_comp_comm _ (integrable_piOp_integrand n ρ hf hfc φ)]
    rfl
  have hop : piOp n ρ (selfConv f) φ = ∫ h, conj (f h) • principalSeries n ρ h⁻¹ ψ ∂haarC := by
    have e1 : piOp n ρ (selfConv f) φ =
        ∫ g, ∫ h, (conj (f h) * f (h * g)) • principalSeries n ρ g φ ∂haarC ∂haarC := by
      simp only [piOp, selfConv]
      congr 1
      funext g
      exact (integral_smul_const _ _).symm
    rw [e1, ← integral_integral_swap hΦ]
    exact integral_congr_ae (Eventually.of_forall hrow)
  have hint : Integrable (fun h => conj (f h) • principalSeries n ρ h⁻¹ ψ) haarC :=
    hΦ.integral_prod_left.congr (Eventually.of_forall hrow)
  have hpt : ∀ h : SL2C, ⟪φ, conj (f h) • principalSeries n ρ h⁻¹ ψ⟫_ℂ =
      conj ⟪ψ, f h • principalSeries n ρ h φ⟫_ℂ := by
    intro h
    have hu : principalSeries n ρ h (principalSeries n ρ h⁻¹ ψ) = ψ := by
      rw [show principalSeries n ρ h (principalSeries n ρ h⁻¹ ψ) =
          (principalSeries n ρ h * principalSeries n ρ h⁻¹) ψ from rfl,
        ← principalSeries_mul, mul_inv_cancel, principalSeries_one]
      rfl
    rw [inner_smul_right, inner_smul_right, map_mul, ← principalSeries_inner n ρ h, hu,
      inner_conj_symm]
  rw [hop, ← integral_inner hint, integral_congr_ae (Eventually.of_forall hpt), integral_conj,
    integral_inner (integrable_piOp_integrand n ρ hf hfc φ),
    show (∫ g, f g • principalSeries n ρ g φ ∂haarC) = ψ from rfl, inner_self_eq_norm_sq_to_K]
  simp [map_pow]

/-- **The operator trace of `π_{n,ρ}(f* ∗ f)`**: for `f` smooth with compact support on `SL(2, ℂ)` and
every Hilbert basis `(bᵢ)` of `L²(ℂ)`, `Σᵢ ⟪bᵢ, π(f* ∗ f) bᵢ⟫ = ∫ K_{f*∗f}(z, z) d²z`. The trace
sum is `Σᵢ ‖π(f) bᵢ‖²` (`inner_piOp_selfConv`), the Hilbert–Schmidt square sum of `π(f)`, and the
diagonal of the kernel is `∫ |K_f(z', z)|² d²z'` (`psKernel_selfConv_diag`). Together with
`plancherel_trace` this gives the trace form of the Plancherel formula with operator traces,
for functions of the form `f* ∗ f`. -/
theorem plancherel_trace_operator {F : (Fin 2 → Fin 2 → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {ι : Type*} (b : HilbertBasis ι ℂ L2C) :
    (∀ (n : ℤ) (ρ : ℝ), HasSum
      (fun i => ⟪b i, piOp n ρ (selfConv fun g => F (toArr g)) (b i)⟫_ℂ)
      (∫ z, psKernel n ρ (selfConv fun g => F (toArr g)) z z)) ∧
    HasSum (fun n : ℤ => ∫ ρ : ℝ, ((n : ℂ) ^ 2 + 4 * (ρ : ℂ) ^ 2) *
        ∑' i, ⟪b i, piOp n ρ (selfConv fun g => F (toArr g)) (b i)⟫_ℂ)
      (16 * Real.pi ^ 4 * selfConv (fun g => F (toArr g)) 1) := by
  set f : SL2C → ℂ := fun g => F (toArr g) with hfdef
  have hf : Continuous f := hF.continuous.comp isClosedEmbedding_toArr.continuous
  have hfc : HasCompactSupport f := hs.comp_isClosedEmbedding isClosedEmbedding_toArr
  have hHS := (plancherel_hilbertSchmidt hF hs (fun g => rfl) b).1
  have htr : ∀ (n : ℤ) (ρ : ℝ), HasSum (fun i => ⟪b i, piOp n ρ (selfConv f) (b i)⟫_ℂ)
      (∫ z, psKernel n ρ (selfConv f) z z) := by
    intro n ρ
    simp_rw [inner_piOp_selfConv n ρ hf hfc, psKernel_selfConv_diag n ρ hf hfc]
    rw [integral_complex_ofReal]
    exact Complex.hasSum_ofReal.2 (hHS n ρ)
  refine ⟨htr, ?_⟩
  obtain ⟨-, h2⟩ := plancherel_trace (contDiff_selfConvExt hF hs) (hasCompactSupport_selfConvExt hs)
  simp_rw [selfConvExt_toArr] at h2
  rw [← toArr_one, selfConvExt_toArr] at h2
  convert h2 using 4 with n ρ
  rw [(htr n ρ).tsum_eq]

/-- **The Plancherel formula with Hilbert–Schmidt norms in the variables of Perez–Rovelli**
(gr-qc/0011037, App. A, `σ = 2ρ`, `T_{n,σ} = π_{n,σ/2}`, see `prKernel_eq_psKernel`): for `f` smooth
with compact support and every Hilbert basis `(bᵢ)` of `L²(ℂ)`,
`Σ_n ∫_ℝ (n² + σ²) ‖T_{n,σ}(f)‖²_HS dσ = 32 π⁴ ∫ |f|² dg`. -/
theorem plancherel_hilbertSchmidt_perezRovelli {f : SL2C → ℂ} {F : (Fin 2 → Fin 2 → ℂ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (hfF : ∀ g : SL2C, f g = F (toArr g))
    {ι : Type*} (b : HilbertBasis ι ℂ L2C) :
    HasSum (fun n : ℤ => ∫ σ : ℝ, ((n : ℝ) ^ 2 + σ ^ 2) * ∑' i, ‖piOp n (σ / 2) f (b i)‖ ^ 2)
      (32 * Real.pi ^ 4 * ∫ g, ‖f g‖ ^ 2 ∂haarC) := by
  have hP := (plancherel_hilbertSchmidt hF hs hfF b).2
  have hint : ∀ n : ℤ, ∫ σ : ℝ, ((n : ℝ) ^ 2 + σ ^ 2) * ∑' i, ‖piOp n (σ / 2) f (b i)‖ ^ 2 =
      2 * ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∑' i, ‖piOp n ρ f (b i)‖ ^ 2 := fun n => by
    have e : (fun σ : ℝ => ((n : ℝ) ^ 2 + σ ^ 2) * ∑' i, ‖piOp n (σ / 2) f (b i)‖ ^ 2) =
        fun σ => (fun ρ : ℝ => ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∑' i, ‖piOp n ρ f (b i)‖ ^ 2) (σ / 2) := by
      funext σ
      dsimp only
      congr 1
      ring
    rw [e]
    refine (Measure.integral_comp_div (fun ρ : ℝ => ((n : ℝ) ^ 2 + 4 * ρ ^ 2) *
      ∑' i, ‖piOp n ρ f (b i)‖ ^ 2) 2).trans ?_
    rw [abs_two, smul_eq_mul]
  simp_rw [hint]
  convert hP.mul_left 2 using 1
  ring

/-- **The Plancherel formula with Hilbert–Schmidt norms in the conventions of Rühl**, as quoted by
Simão (arXiv:2405.01360, App. B.3): with `dg_R = (2π)⁻⁴ dg`, `ρ_R = σ`, `ν = -n`, the operator
`D^χ(f) = ∫ f(g) D^χ(g) dg_R` is `(2π)⁻⁴ π_{-ν,σ/2}(f)`, and
`Σ_ν ∫_ℝ (ν² + ρ_R²) ‖D^χ(f)‖²_HS dρ_R = 2 ∫ |f|² dg_R`, i.e. `‖f‖² = ½ Σ_ν ∫ (ν² + ρ_R²) ‖D^χ(f)‖²_HS dρ_R`
in `L²(dg_R)`. -/
theorem plancherel_hilbertSchmidt_ruhl {f : SL2C → ℂ} {F : (Fin 2 → Fin 2 → ℂ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (hfF : ∀ g : SL2C, f g = F (toArr g))
    {ι : Type*} (b : HilbertBasis ι ℂ L2C) :
    HasSum (fun ν : ℤ => ∫ σ : ℝ, ((ν : ℝ) ^ 2 + σ ^ 2) *
        ∑' i, ‖((2 * Real.pi) ^ 4)⁻¹ • piOp (-ν) (σ / 2) f (b i)‖ ^ 2)
      (2 * (((2 * Real.pi) ^ 4)⁻¹ * ∫ g, ‖f g‖ ^ 2 ∂haarC)) := by
  have hP := (Equiv.neg ℤ).hasSum_iff.2 (plancherel_hilbertSchmidt_perezRovelli hF hs hfF b)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert hP.mul_left ((((2 * Real.pi) ^ 4)⁻¹) ^ 2) using 1
  · funext ν
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, neg_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, tsum_mul_left]
    rw [← integral_const_mul]
    congr 1
    funext σ
    ring
  · field_simp
    ring

end Lightlike.Lorentz
