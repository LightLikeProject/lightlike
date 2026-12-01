import Mathlib
import Lightlike.Geometry.HeatKernel.HeatEigenfunction

/-!
# The heat trace in an eigenbasis

For a parametrix atlas of order `N ≥ n/2 + 2` on a compact Riemannian manifold, `L²(M, vol_g)` has a Hilbert basis
`(b_i)` of eigenfunctions of the Laplace–Beltrami operator with eigenvalues `λ_i ≥ 0`. Each `b_i` has a continuous
representative whose real and imaginary parts are `C²` with `Δ φ_i = λ_i φ_i`, and `P_t b_i = e^{-tλ_i} b_i`. The
heat trace is the integral of the kernel on the diagonal:
`∑_i e^{-tλ_i} = ∫_M K(t, x, x) dvol_g` for `t ∈ (0, 1)` (`Lightlike.ParametrixAtlas.exists_heat_eigenbasis`). Each
sublevel set `{i | λ_i ≤ c}` is finite (`Lightlike.ParametrixAtlas.exists_heat_eigenbasis`), so the eigenvalues have
finite multiplicities and accumulate only at `∞`.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel).
* A. Gheondea, *Mercer's theorem* (arXiv:2512.06475), Theorem 4.16 (the trace of a positive integral operator with
  continuous kernel).
-/

open Set Filter MeasureTheory Manifold Topology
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

/-- **An orthonormal eigenbasis of the heat semigroup and the heat trace**: `L²(M, vol_g)` has a Hilbert basis
`(b_i)` with `P_t b_i = e^{-tλ_i} b_i` for `t ∈ (0, 1)`, `λ_i ≥ 0`. Each `b_i` has a continuous representative whose
real and imaginary parts are `C²` eigenfunctions of the Laplace–Beltrami operator with eigenvalue `λ_i`. Every
sublevel set `{i | λ_i ≤ c}` is finite, and `∑_i e^{-tλ_i} = ∫_M K(t, x, x) dvol_g`. -/
theorem exists_heat_eigenbasis (hN : (n : ℝ) / 2 + 2 ≤ N) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t (b i) = ((Real.exp (-t * lam i) : ℝ) : ℂ) • b i) ∧
      (∀ i, ∃ φ : C(M, ℂ), (b i : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).re) x = lam i * (φ x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).im) x = lam i * (φ x).im) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun i => Real.exp (-t * lam i))
        (∫ x, A.leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure)) ∧
      ∀ c : ℝ, {i | lam i ≤ c}.Finite := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ι, b, mu, hb⟩ := OperatorAlgebras.exists_hilbertBasis_eigenvectors_kernelOp
    (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC (1 / 2)) (A.heatKerC_symm hN h12)
  have hb0 : ∀ i, b i ≠ 0 := fun i h => by simpa [h] using b.orthonormal.1 i
  have hE := fun i => A.heatOp_eigenfunction hN (hb i) (hb0 i)
  choose lam hlam0 hmu hPt hφ using hE
  have hinner : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have htr : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun i => Real.exp (-t * lam i))
      (∫ x, A.leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) := by
    intro t ht
    have h := (A.heatOp_props hN ht).2.2.2.2 b
    rw [integral_complex_ofReal] at h
    refine Complex.hasSum_ofReal.1 (h.congr_fun fun i => ?_)
    rw [hPt i t ht, inner_smul_left, Complex.conj_ofReal, hinner, mul_one]
  refine ⟨ι, b, lam, hlam0, hPt, hφ, htr, fun c => ?_⟩
  have hs := (htr (1 / 2) h12).summable
  have hε : 0 < Real.exp (-(1 / 2) * c) := Real.exp_pos _
  have hfin := Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hε))
  refine hfin.subset fun i hi => ?_
  simp only [mem_ofPred_eq, not_lt] at hi ⊢
  exact Real.exp_le_exp.2 (by nlinarith)

end ParametrixAtlas

end Lightlike
