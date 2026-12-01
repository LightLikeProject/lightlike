import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSemigroup
import Lightlike.OperatorAlgebras.KernelManifold

/-!
# The heat operator on `L²(M)`

For a parametrix atlas of order `N ≥ n/2 + 2` on a compact Riemannian manifold and `t ∈ (0, 1)`, the Levi kernel
`K(t, x, y)` is continuous on `M × M` (`ParametrixAtlas.continuous_leviKernel`) and symmetric
(`ParametrixAtlas.leviKernel_symm`), so the heat operator `P_t f(x) = ∫ K(t, x, y) f(y) dvol_g(y)` on `L²(M, vol_g)`
(`Lightlike.ParametrixAtlas.heatOp`) is an integral operator with a continuous Hermitian kernel
(`Lightlike/OperatorAlgebras/KernelManifold.lean`).

## Main results

* `Lightlike.ParametrixAtlas.heatOp_comp`: the semigroup law `P_t ∘ P_s = P_{t+s}`, from
  `ParametrixAtlas.leviKernel_semigroup` and Fubini.
* `Lightlike.ParametrixAtlas.heatOp_props`: `P_t` is compact and self-adjoint, positive (`P_t = P_{t/2}²`), and its
  trace in every Hilbert basis is `∫_M K(t, x, x) dvol_g` (Mercer).

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel, its symmetry and semigroup law).
* P. Garrett, *Compact operators* (notes 09b, 2020), §§1–3 (integral operators with continuous kernels are compact;
  Hermitian kernels give self-adjoint operators).
* A. Gheondea, *Mercer's theorem* (arXiv:2512.06475), Theorem 4.16 (the trace of a positive integral operator with
  continuous kernel is the integral of the kernel on the diagonal).
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- The Levi kernel `K(t, ·, ·)` as a continuous complex kernel on `M × M`, for `t ∈ (0, 1]` and `N ≥ n/2 + 2`
(zero otherwise). -/
def heatKerC (t : ℝ) : C(M × M, ℂ) :=
  if h : t ∈ Ioc (0 : ℝ) 1 ∧ (n : ℝ) / 2 + 2 ≤ N then
    ⟨fun p => (A.leviKernel t p.1 p.2 : ℂ), Complex.continuous_ofReal.comp (A.continuous_leviKernel h.2 h.1)⟩
  else 0

theorem heatKerC_apply (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (p : M × M) :
    A.heatKerC t p = (A.leviKernel t p.1 p.2 : ℂ) := by
  rw [heatKerC, dite_eq_left_of_eq_true (eq_true ⟨ht, hN⟩)]; rfl

/-- The heat operator `P_t f(x) = ∫ K(t, x, y) f(y) dvol_g(y)` on `L²(M, vol_g)`. -/
def heatOp (t : ℝ) :
    Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure →L[ℂ] Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure :=
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  OperatorAlgebras.kernelOp (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t)

/-- The kernel of `P_t` is Hermitian. -/
theorem heatKerC_symm (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x y : M) :
    A.heatKerC t (y, x) = starRingEnd ℂ (A.heatKerC t (x, y)) := by
  rw [A.heatKerC_apply hN ⟨ht.1, ht.2.le⟩, A.heatKerC_apply hN ⟨ht.1, ht.2.le⟩, Complex.conj_ofReal,
    A.leviKernel_symm hN ht]

/-- **The semigroup law** `P_t ∘ P_s = P_{t+s}` for `s, t > 0`, `t + s < 1`. -/
theorem heatOp_comp (hN : (n : ℝ) / 2 + 2 ≤ N) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : t + s < 1) :
    A.heatOp t ∘L A.heatOp s = A.heatOp (t + s) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hts1 : t + s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hst.le⟩
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, heatOp, OperatorAlgebras.kernelOp_eq_toLp]
  congr 1
  ext x
  set g := OperatorAlgebras.kernelToC μ (A.heatKerC s) f with hg
  have hgx : ∀ z, g z = ∫ y, A.heatKerC s (z, y) * f y ∂μ := fun z => by
    rw [hg, OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf]
  rw [OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf,
    OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf]
  have h1 : ∫ z, A.heatKerC t (x, z) * (ContinuousMap.toLp (E := ℂ) 2 μ ℂ g) z ∂μ =
      ∫ z, A.heatKerC t (x, z) * g z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) g] with z hz
    rw [hz]
  rw [h1]
  simp_rw [hgx, ← MeasureTheory.integral_const_mul]
  have hf1 : Integrable (fun y => f y) μ := (Lp.memLp f).integrable one_le_two
  have hint : Integrable (Function.uncurry fun z y =>
      A.heatKerC t (x, z) * (A.heatKerC s (z, y) * f y)) (μ.prod μ) := by
    refine Integrable.mono' ((integrable_const (‖A.heatKerC t‖ * ‖A.heatKerC s‖)).mul_prod hf1.norm) ?_
      (Eventually.of_forall fun p => ?_)
    · refine ((A.heatKerC t).continuous.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
        (((A.heatKerC s).continuous.aestronglyMeasurable).mul hf1.aestronglyMeasurable.comp_snd)
    · simp only [Function.uncurry, norm_mul]
      have h1 := (A.heatKerC t).norm_coe_le_norm (x, p.1)
      have h2 := (A.heatKerC s).norm_coe_le_norm (p.1, p.2)
      have h3 := norm_nonneg (f p.2)
      calc ‖A.heatKerC t (x, p.1)‖ * (‖A.heatKerC s (p.1, p.2)‖ * ‖f p.2‖)
          ≤ ‖A.heatKerC t‖ * (‖A.heatKerC s‖ * ‖f p.2‖) := by gcongr
        _ = ‖A.heatKerC t‖ * ‖A.heatKerC s‖ * ‖f p.2‖ := by ring
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [A.heatKerC_apply hN hts1, A.leviKernel_semigroup hN hs ht hst, ← integral_complex_ofReal,
    ← MeasureTheory.integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [A.heatKerC_apply hN ht1, A.heatKerC_apply hN hs1, Complex.ofReal_mul]
  ring

/-- **The heat operator** `P_t`, `t ∈ (0, 1)`, is the integral operator of the Levi kernel; it is compact,
self-adjoint and positive, and its trace in every Hilbert basis is `∫_M K(t, x, x) dvol_g`. -/
theorem heatOp_props (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let μ := (NondegMetric.ofRiemannian hR).volumeMeasure
    (∀ f : Lp ℂ 2 μ, (A.heatOp t f : M → ℂ) =ᵐ[μ] fun x => ∫ y, (A.leviKernel t x y : ℂ) * f y ∂μ) ∧
    IsCompactOperator (A.heatOp t) ∧ IsSelfAdjoint (A.heatOp t) ∧
    (∀ f : Lp ℂ 2 μ, 0 ≤ RCLike.re (inner ℂ (A.heatOp t f) f)) ∧
    ∀ {κ : Type} (e : HilbertBasis κ ℂ (Lp ℂ 2 μ)),
      HasSum (fun i => inner ℂ (A.heatOp t (e i)) (e i)) (∫ x, (A.leviKernel t x x : ℂ) ∂μ) := by
  intro μ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hK := A.heatKerC_symm hN ht
  obtain ⟨hae, -, hcpt, hsa, -, -, -⟩ := OperatorAlgebras.riemannian_integralOperator.{0, 0, 0} (hR := hR) (A.heatKerC t) hK
  have hpos : OperatorAlgebras.IsPositiveKernel μ (A.heatKerC t) := fun f => by
    have h2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hS := OperatorAlgebras.isSymmetric_kernelOp μ (A.heatKerC (t / 2)) (A.heatKerC_symm hN h2)
    have hc := A.heatOp_comp hN h2.1 h2.1 (by linarith [ht.2])
    rw [add_halves] at hc
    have : OperatorAlgebras.kernelOp μ (A.heatKerC t) f = A.heatOp (t / 2) (A.heatOp (t / 2) f) := by
      rw [← ContinuousLinearMap.comp_apply, hc]; rfl
    rw [this]
    have h3 : inner ℂ (A.heatOp (t / 2) (A.heatOp (t / 2) f)) f =
        inner ℂ (A.heatOp (t / 2) f) (A.heatOp (t / 2) f) := hS _ _
    rw [h3, inner_self_eq_norm_sq_to_K]
    norm_cast
    positivity
  refine ⟨fun f => ?_, hcpt, hsa, hpos, fun {κ} e => ?_⟩
  · filter_upwards [hae f] with x hx
    rw [show A.heatOp t f = OperatorAlgebras.kernelOp μ (A.heatKerC t) f from rfl, hx]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [A.heatKerC_apply hN ht1]
  · have h := OperatorAlgebras.hasSum_inner_basis_eq_integral_diag μ (A.heatKerC t) hK hpos e
    rw [show (∫ x, (A.leviKernel t x x : ℂ) ∂μ) = ∫ x, A.heatKerC t (x, x) ∂μ from
      integral_congr_ae (Eventually.of_forall fun x => (A.heatKerC_apply hN ht1 (x, x)).symm)]
    exact h

end ParametrixAtlas

end Lightlike
