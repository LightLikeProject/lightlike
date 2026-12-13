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
    (∀ (n : ℤ) (ρ : ℝ), HasSum (fun i => ‖piOp n ρ f (b i)‖ ^ 2) (∫ z, ∫ w, ‖psKernel n ρ f z w‖ ^ 2)) ∧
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
  refine ⟨hHS, ?_⟩
  have e : (fun n : ℤ => ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∑' i, ‖piOp n ρ f (b i)‖ ^ 2) =
      fun n : ℤ => ∫ ρ : ℝ, ((n : ℝ) ^ 2 + 4 * ρ ^ 2) * ∫ z, ∫ z', ‖psKernel n ρ f z' z‖ ^ 2 := by
    funext n
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    simp only
    rw [(hHS n ρ).tsum_eq, hswap]
  rw [e]
  exact h4


end Lightlike.Lorentz
