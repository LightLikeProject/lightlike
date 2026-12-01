import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceZero
import Lightlike.Geometry.HeatKernel.HeatTraceIntegral
import Lightlike.Geometry.HeatKernel.SortedEnum
import Lightlike.Geometry.HeatKernel.DiagCoeffOne
import Lightlike.Geometry.HeatKernel.LeviKernelJointSmooth

/-!
# The Laplace spectrum and the small-time expansion of its heat trace

On a compact Riemannian manifold `M` of dimension `n > 0`, `M` non-empty, the eigenvalues of the Laplace–Beltrami
operator form a sequence `0 = λ₀ ≤ λ₁ ≤ … → ∞`, counted with multiplicity by an orthonormal eigenbasis of
`L²(M, vol_g)`. The heat trace `Θ(t) = ∑_k e^{-tλ_k}` converges for every `t > 0`, and it has the expansion
`Θ(t) = ∑_{k<K} a_k t^{k - n/2} + O(t^{K - n/2})` as `t → 0⁺` for every `K`, with `a_0 = (4π)^{-n/2} vol_g(M)`
and `a_1 = (4π)^{-n/2} ∫_M R/6 dvol_g`, `R` the scalar curvature of the Levi-Civita connection
(`Lightlike.Riemannian.exists_laplace_spectrum_heatExpansion`). Here `a_k = (4π)^{-n/2} ∫ u_k(x, x)` for the
Minakshisundaram–Pleijel coefficients of any parametrix atlas of order `≥ k`, and `u_1(x, x) = R(x)/6`
(`ParametrixAtlas.diagCoeff_one`).

**The hypotheses `0 < n` and `[Nonempty M]` are needed and are the only additions to the GE8 m1 statement.**
- For `n = 0`, a compact `0`-dimensional manifold is a finite set, so `L²(M)` is finite-dimensional and the
  eigenvalues form no infinite sequence `→ ∞`.
- For `M = ∅`, `L²(M) = 0` has no eigenvalue, so there is no `λ₀ = 0`.

## Proof

- The eigenbasis and the trace formula are `ParametrixAtlas.exists_heat_eigenbasis`, and the eigenvalue `0` is
  `ParametrixAtlas.exists_lam_eq_zero`.
- The index type is infinite. Otherwise `Θ ≤ #ι` would be bounded, while `Θ(t) ~ (4πt)^{-n/2} vol_g(M) → ∞`
  (`ParametrixAtlas.hasHeatExpansion_integral_leviKernel`, `n > 0`).
- The sorted enumeration is `Lightlike.exists_sorted_enum`.
- The expansion to order `K` uses a parametrix atlas of order `≥ K`. The Levi kernel does not depend on the atlas
  (`ParametrixAtlas.leviKernel_unique`), and the coefficients agree across atlases by uniqueness
  (`HasHeatExpansion.coeff_unique`).

## References

* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256.
* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 and (3.2.16).
-/

open Set Filter MeasureTheory Manifold Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace Lightlike

namespace Geometry.HeatTraceExpansion

/-- `t^p = O(t^q)` as `t → 0⁺` for `q ≤ p`. -/
theorem rpow_isBigO_rpow {p q : ℝ} (h : q ≤ p) :
    (fun t : ℝ => t ^ p) =O[𝓝[>] 0] fun t => t ^ q := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
    abs_of_pos (Real.rpow_pos_of_pos ht.1 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

/-- **An expansion to order `K'` is one to every lower order `K ≤ K'`.** -/
theorem HasHeatExpansion.mono {Z : ℝ → ℝ} {d : ℕ} {a : ℕ → ℝ} {K K' : ℕ} (h : HasHeatExpansion Z d a K')
    (hK : K ≤ K') : HasHeatExpansion Z d a K := by
  unfold HasHeatExpansion at h ⊢
  have hKK : (K : ℝ) - d / 2 ≤ (K' : ℝ) - d / 2 := by
    have : (K : ℝ) ≤ K' := by exact_mod_cast hK
    linarith
  have h1 := h.trans (rpow_isBigO_rpow (p := (K' : ℝ) - d / 2) (q := (K : ℝ) - d / 2) hKK)
  have h2 : (fun t : ℝ => ∑ k ∈ Finset.Ico K K', a k * t ^ ((k : ℝ) - d / 2)) =O[𝓝[>] 0]
      fun t => t ^ ((K : ℝ) - d / 2) := by
    have := IsBigO.sum (s := Finset.Ico K K') (l := 𝓝[>] (0 : ℝ))
      (A := fun k (t : ℝ) => a k * t ^ ((k : ℝ) - d / 2)) (g := fun t : ℝ => t ^ ((K : ℝ) - d / 2))
      fun k hk => by
        refine (rpow_isBigO_rpow ?_).const_mul_left (a k)
        have : (K : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
        linarith
    refine this.congr_left fun t => ?_
    simp only [Finset.sum_apply]
  refine (h1.add h2).congr_left fun t => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hK]
  ring

/-- **Expansions transfer along eventual equality and equal coefficients.** -/
theorem HasHeatExpansion.congr {Z Z' : ℝ → ℝ} {d : ℕ} {a a' : ℕ → ℝ} {K : ℕ} (h : HasHeatExpansion Z d a K)
    (hZ : Z =ᶠ[𝓝[>] 0] Z') (ha : ∀ k < K, a k = a' k) : HasHeatExpansion Z' d a' K := by
  unfold HasHeatExpansion at h ⊢
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hZ] with t ht
  rw [ht]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [ha k (Finset.mem_range.1 hk)]

end Geometry.HeatTraceExpansion

open Geometry.HeatTraceExpansion


namespace Riemannian

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- **The Laplace spectrum and its heat-trace expansion** on a non-empty compact Riemannian manifold of dimension
`n > 0`:
- there is a Hilbert basis `(b_k)_{k ∈ ℕ}` of `L²(M, vol_g)` of Laplace eigenfunctions, each with a continuous
  representative whose real and imaginary parts are `C²` with `Δ φ_k = λ_k φ_k`;
- the eigenvalues satisfy `0 = λ₀ ≤ λ₁ ≤ … → ∞`;
- `Θ(t) = ∑ e^{-tλ_k}` converges for every `t > 0`;
- `Θ` has the heat expansion to every order, with `a_0 = (4π)^{-n/2} vol_g(M)` and
  `a_1 = (4π)^{-n/2} ∫_M R/6 dvol_g`. -/
theorem exists_laplace_spectrum_heatExpansion [Nonempty M] (hn : 0 < n) :
    ∃ (ev : ℕ → ℝ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)),
      ev 0 = 0 ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧
      (∀ k, ∃ φ : C(M, ℂ), (b k : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => (φ x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).re) x = ev k * (φ x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ x).im) x = ev k * (φ x).im) ∧
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      (∀ (N' : ℕ) (A' : ParametrixAtlas hR N'), (n : ℝ) / 2 + 2 ≤ N' → ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1,
        A'.heatOp t (b k) = ((Real.exp (-t * ev k) : ℝ) : ℂ) • b k) ∧
      ∃ a : ℕ → ℝ, a 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ ∧
        a 1 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, (leviCivita (NondegMetric.ofRiemannian hR)).scalarCurvatureAt
          (NondegMetric.ofRiemannian hR) x / 6 ∂(NondegMetric.ofRiemannian hR).volumeMeasure ∧
        (∀ (N' : ℕ) (A' : ParametrixAtlas hR N'), (n : ℝ) / 2 + 2 ≤ N' → ∀ k ≤ N', a k = A'.traceCoeff k) ∧
        ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hNm : ∀ m : ℕ, (n : ℝ) / 2 + 2 ≤ ((m + n + 3 : ℕ) : ℝ) := fun m => by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- atlases of every order
  let A : ∀ m : ℕ, ParametrixAtlas hR (m + n + 3) := fun m => Classical.choice (exists_parametrixAtlas hR _)
  obtain ⟨ι, b, lam, hlam0, hPt, hφ, htr, hfin⟩ := (A 0).exists_heat_eigenbasis (hNm 0)
  -- the trace is `∫ K(t, x, x)` for every atlas
  have hK : ∀ m, ∀ t ∈ Ioo (0 : ℝ) 1, (∫ x, (A m).leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) =
      ∫ x, (A 0).leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure := fun m t ht =>
    integral_congr_ae (Eventually.of_forall fun x => (A m).leviKernel_unique (A 0) (hNm m) (hNm 0) ht x x)
  have hexp : ∀ m, HasHeatExpansion
      (fun t => ∫ x, (A 0).leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) n (A m).traceCoeff
      (m + n + 3 + 1) := fun m =>
    ((A m).hasHeatExpansion_integral_leviKernel (hNm m)).congr
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht using hK m t ht) fun _ _ => rfl
  -- `a_0 > 0`
  have hvol : 0 < (NondegMetric.ofRiemannian hR).volumeMeasure.real univ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    exact (isOpen_univ.measure_pos _ univ_nonempty).ne'
  have ha0 : 0 < (A 0).traceCoeff 0 := by
    rw [ParametrixAtlas.traceCoeff_zero]; positivity
  -- the index type is infinite
  have hinf : Infinite ι := by
    by_contra hfι
    rw [not_infinite_iff_finite] at hfι
    have := Fintype.ofFinite ι
    have h1 := (hexp 0).mono (by omega : 1 ≤ 0 + n + 3 + 1)
    unfold HasHeatExpansion at h1
    obtain ⟨C, hC⟩ := isBigO_iff.1 h1
    set c : ℝ := (Fintype.card ι : ℝ) with hc
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), (A 0).traceCoeff 0 ≤ c * t ^ ((n : ℝ) / 2) + C * t := by
      filter_upwards [hC, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht ht1
      have hT : 0 < t ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos ht1.1 _
      have hsum : (∫ x, (A 0).leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) ≤ c := by
        rw [← (htr t ht1).tsum_eq, tsum_fintype, hc, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [Nat.cast_one, Real.exp_le_one_iff]; nlinarith [hlam0 i, ht1.1]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, zero_sub] at ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht1.1 _),
        show (1 : ℝ) - n / 2 = 1 + (-(n : ℝ) / 2) by ring, Real.rpow_add ht1.1, Real.rpow_one,
        show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring] at ht
      have h2 : (A 0).traceCoeff 0 * t ^ (-(n : ℝ) / 2) ≤ c + C * (t * t ^ (-(n : ℝ) / 2)) := by
        have := (abs_le.1 ht).1; linarith
      have hinv : t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add ht1.1, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos ht1.1 ((n : ℝ) / 2)).le
      have e1 : t ^ ((n : ℝ) / 2) * ((A 0).traceCoeff 0 * t ^ (-(n : ℝ) / 2)) = (A 0).traceCoeff 0 := by
        rw [mul_left_comm, hinv, mul_one]
      have e2 : t ^ ((n : ℝ) / 2) * (c + C * (t * t ^ (-(n : ℝ) / 2))) = c * t ^ ((n : ℝ) / 2) + C * t := by
        rw [mul_add, show t ^ ((n : ℝ) / 2) * (C * (t * t ^ (-(n : ℝ) / 2))) =
          C * t * (t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) by ring, hinv]; ring
      linarith
    have hlim : Tendsto (fun t : ℝ => c * t ^ ((n : ℝ) / 2) + C * t) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => c * t ^ ((n : ℝ) / 2) + C * t :=
        (continuous_const.mul (Real.continuous_rpow_const (by positivity))).add (continuous_const.mul continuous_id)
      have h0 : c * (0 : ℝ) ^ ((n : ℝ) / 2) + C * 0 = 0 := by
        rw [Real.zero_rpow (by positivity)]; ring
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      exact h0.symm
    have := ge_of_tendsto hlim hbound
    linarith
  obtain ⟨e, hmono, htend⟩ := exists_sorted_enum lam hfin
  set ev : ℕ → ℝ := lam ∘ e with hev
  have hon : Orthonormal ℂ (b ∘ e) := b.orthonormal.comp e e.injective
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e))).topologicalClosure := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ, b.dense_span]
  set b' := HilbertBasis.mk hon hsp with hb'
  have hb'e : ⇑b' = b ∘ e := HilbertBasis.coe_mk hon hsp
  -- `ev 0 = 0`
  obtain ⟨i₀, hi₀⟩ := (A 0).exists_lam_eq_zero (hNm 0) b lam fun i => hPt i _ h12
  have hev0 : ev 0 = 0 := by
    refine le_antisymm ?_ (hlam0 _)
    have := hmono (Nat.zero_le (e.symm i₀))
    simp only [hev, Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [hi₀] at this; exact this
  -- the trace
  have hΘ : ∀ t ∈ Ioo (0 : ℝ) 1, heatTrace ev (fun _ => 1) t =
      ∫ x, (A 0).leviKernel t x x ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
    intro t ht
    rw [heatTrace, ← (htr t ht).tsum_eq, ← e.tsum_eq]
    simp [hev]
  -- the coefficients
  set a : ℕ → ℝ := fun k => (A k).traceCoeff k with ha
  have hcoeff : ∀ K, ∀ k < K, a k = (A K).traceCoeff k := by
    intro K k hk
    have h1 := (hexp k).mono (by omega : k + 1 ≤ k + n + 3 + 1)
    have h2 := (hexp K).mono (by omega : k + 1 ≤ K + n + 3 + 1)
    exact h1.coeff_unique h2 k (Nat.lt_succ_self k)
  have hfinal : ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K := fun K =>
    ((hexp K).mono (by omega)).congr
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht using (hΘ t ht).symm)
      fun k hk => (hcoeff K k hk).symm
  have hatlas : ∀ (N' : ℕ) (A' : ParametrixAtlas hR N'), (n : ℝ) / 2 + 2 ≤ N' → ∀ k ≤ N',
      a k = A'.traceCoeff k := by
    intro N' A' hN' k hk
    have hA' : HasHeatExpansion (heatTrace ev fun _ => 1) n A'.traceCoeff (N' + 1) :=
      (A'.hasHeatExpansion_integral_leviKernel hN').congr
        (by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
          rw [hΘ t ht]
          exact integral_congr_ae (Eventually.of_forall fun x => A'.leviKernel_unique (A 0) hN' (hNm 0) ht x x))
        fun _ _ => rfl
    exact (hfinal (k + 1)).coeff_unique (hA'.mono (by omega)) k (Nat.lt_succ_self k)
  refine ⟨ev, b', hev0, hmono, htend, fun k => by rw [hb'e]; exact hφ (e k), fun t ht => ?_,
    fun N' A' hN' k t ht => ?_,
    a, by simp only [ha]; exact (A 0).traceCoeff_zero, by
      simp only [ha, ParametrixAtlas.traceCoeff]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => (A 1).diagCoeff_one x), hatlas, hfinal⟩
  · have ht' : min t (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min ht (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hs := (e.summable_iff.2 (htr _ ht').summable)
    refine hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.2 ?_
    have := hlam0 (e k)
    have hmin := min_le_left t (1 / 2)
    simp only [hev, Function.comp_apply]
    nlinarith
  · rw [hb'e, Function.comp_apply, ParametrixAtlas.heatOp_congr A' (A 0) hN' (hNm 0) ht]
    exact hPt (e k) t ht

end Riemannian

end Lightlike
