import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelJoint

/-!
# The heat semigroup is smoothing

For `t ∈ (0, 1)` and a continuous function `f` on a compact Riemannian manifold, `S_t f = ∫ K(t, ·, y) f(y) dvol_g(y)`
is `C^ℓ`. Its chart derivatives of order `≤ ℓ` are bounded by `C ∫ |f|`, with `C` independent of `f`
(`Lightlike.ParametrixAtlas.solOp_isCBound`, for an atlas of order `N ≥ n/2 + ℓ + 2`). Hence `S_t f` is smooth
(`Lightlike.ParametrixAtlas.contMDiff_solOp`), because the Levi kernel does not depend on the order of the atlas
(`ParametrixAtlas.leviKernel_unique`). The bounds come from the chart bounds of the kernel, uniform in `y`
(`ParametrixAtlas.leviKernel_chart_bounds`), by differentiation under the integral.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel is smooth).
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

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

/-- **`S_t f` is `C^ℓ` with chart bounds `C ∫ |f|`**, for an atlas of order `N ≥ n/2 + ℓ + 2`. -/
theorem solOp_isCBound (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, Continuous f →
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (A.solOp t f) ∧
      A.IsCBound ℓ (A.solOp t f) (C * ∫ y, |f y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure) := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hN2 : (n : ℝ) / 2 + 2 ≤ N := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hcb := fun i => A.leviKernel_chart_bounds ℓ hN ht i
  choose C hC using hcb
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun f hf => ?_⟩
  have hfi : Integrable (fun y => |f y|) (NondegMetric.ofRiemannian hR).volumeMeasure :=
    (hf.abs).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hI0 : 0 ≤ ∫ y, |f y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure := integral_nonneg fun _ => abs_nonneg _
  have hchart : ∀ i : A.ι,
      ContDiffOn ℝ ℓ (A.solOp t f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm)
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (A.solOp t f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) a‖ ≤
          (∑ i, |C i|) * ∫ y, |f y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    set V := ball (κ (A.z i)) (A.ρ i) with hV
    have hVo : IsOpen V := isOpen_ball
    have hVt : V ⊆ κ.target := fun a ha => A.mem_target_of_lt i (by
      rw [hV, mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r i])
    set F : (Fin n → ℝ) → M → ℝ := fun a y => A.leviKernel t (κ.symm a) y * f y with hFdef
    have hKs : ∀ y, ContDiffOn ℝ ∞ (fun a => A.leviKernel t (κ.symm a) y) κ.target := fun y =>
      contDiffOn_comp_chart_symm (k := ⊤) (A.contMDiff_leviKernel_fst hN2 ht y) (A.z i)
    have hFs : ∀ y, ContDiffOn ℝ ℓ (fun a => F a y) V := fun y =>
      (((hKs y).mono hVt).mul contDiffOn_const).of_le (by exact_mod_cast le_top)
    have hder : ∀ m ≤ ℓ, ∀ a ∈ V, ∀ y, iteratedFDerivWithin ℝ m (fun a => F a y) V a =
        f y • iteratedFDeriv ℝ m (fun a => A.leviKernel t (κ.symm a) y) a := fun m hm a ha y => by
      rw [iteratedFDerivWithin_of_isOpen m hVo ha]
      have hca : ContDiffAt ℝ m (fun a => A.leviKernel t (κ.symm a) y) a :=
        ((hKs y).contDiffAt ((isOpen_extChartAt_target (A.z i)).mem_nhds (hVt ha))).of_le
          (by exact_mod_cast le_top)
      have : (fun a => F a y) = f y • fun a => A.leviKernel t (κ.symm a) y := funext fun a => by
        simp only [hFdef, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, iteratedFDeriv_const_smul_apply hca]
    have hmeas : ∀ m ≤ ℓ, ∀ a ∈ V, AEStronglyMeasurable
        (fun y => iteratedFDerivWithin ℝ m (fun a => F a y) V a) (NondegMetric.ofRiemannian hR).volumeMeasure :=
      fun m hm a ha => by
        have hc : Continuous fun y => f y • iteratedFDeriv ℝ m (fun a => A.leviKernel t (κ.symm a) y) a :=
          hf.smul ((hC i m hm a ha).2)
        exact (hc.congr fun y => (hder m hm a ha y).symm).aestronglyMeasurable
    have hb : ∀ m ≤ ℓ, ∀ᵐ y ∂(NondegMetric.ofRiemannian hR).volumeMeasure, ∀ a ∈ V,
        ‖iteratedFDerivWithin ℝ m (fun a => F a y) V a‖ ≤ (∑ i, |C i|) * |f y| :=
      fun m hm => Eventually.of_forall fun y a ha => by
        rw [hder m hm a ha y, norm_smul, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact ((hC i m hm a ha).1 y).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have hint : Integrable (fun y => (∑ i, |C i|) * |f y|) (NondegMetric.ofRiemannian hR).volumeMeasure :=
      hfi.const_mul _
    have hfun : A.solOp t f ∘ κ.symm = fun a => ∫ y, F a y ∂(NondegMetric.ofRiemannian hR).volumeMeasure := rfl
    refine ⟨hfun ▸ contDiffOn_integral_of_dominated hVo (Eventually.of_forall hFs) hmeas hint hb,
      fun m hm a ha => ?_⟩
    rw [hfun, ← iteratedFDerivWithin_of_isOpen m hVo ha]
    refine (norm_iteratedFDerivWithin_integral_le hVo (Eventually.of_forall hFs) hmeas hint hb hm ha).trans ?_
    rw [MeasureTheory.integral_const_mul]
  exact A.contMDiff_isCBound_of_ball (fun i => (hchart i).1) (fun i => (hchart i).2)

/-- **The heat semigroup is smoothing**: `S_t f` is `C^∞` for continuous `f` and `t ∈ (0, 1)`. -/
theorem contMDiff_solOp (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {f : M → ℝ}
    (hf : Continuous f) : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (A.solOp t f) := by
  refine contMDiff_infty.2 fun ℓ => ?_
  obtain ⟨A'⟩ := exists_parametrixAtlas hR (ℓ + n + 3)
  have hN' : (n : ℝ) / 2 + ℓ + 2 ≤ ((ℓ + n + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN'2 : (n : ℝ) / 2 + 2 ≤ ((ℓ + n + 3 : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have heq : A.solOp t f = A'.solOp t f := funext fun x => by
    simp only [solOp]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      show A.leviKernel t x y * f y = A'.leviKernel t x y * f y
      rw [A.leviKernel_unique A' hN hN'2 ht x y])
  rw [heq]
  obtain ⟨C, -, hC⟩ := A'.solOp_isCBound ℓ hN' ht
  exact (hC f hf).1

end ParametrixAtlas

end Lightlike
