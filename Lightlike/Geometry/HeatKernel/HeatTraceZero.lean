import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceBasis

/-!
# The zero eigenvalue

The heat semigroup preserves constants: `S_t 1 = ∫ K(t, ·, y) dvol_g(y) = 1` for `t ∈ (0, 1)`
(`Lightlike.ParametrixAtlas.solOp_one`). Both `S_t 1` and `1` solve the heat equation with initial value `1`, so
heat uniqueness (`Lightlike.heat_unique`) applies. On a non-empty manifold, every eigenbasis of the heat semigroup
therefore contains an eigenvalue `0` (`Lightlike.ParametrixAtlas.exists_lam_eq_zero`). As all eigenvalues are `≥ 0`,
`0` is the smallest eigenvalue.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel and uniqueness).
-/

open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

omit [T2Space M] in
/-- **The Laplace–Beltrami operator kills constants.** -/
theorem laplaceBeltrami_const_ofRiemannian (c : ℝ) (x : M) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun _ => c) x = 0 := by
  unfold NondegMetric.laplaceBeltrami
  rw [NondegMetric.laplaceCoord_eq_coordLaplacian]
  have hflux : ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      coordFlux G (fun _ => c) i = fun _ => 0 := fun G i => by
    funext z; simp [coordFlux, pd_const]
  simp [coordLaplacian, Function.comp_def, hflux, pd_const]

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- **The heat semigroup preserves constants**: `∫ K(t, x, y) dvol_g(y) = 1` for `t ∈ (0, 1)`. -/
theorem solOp_one (hN : (n : ℝ) / 2 + 2 ≤ N) : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, A.solOp t (fun _ => 1) x = 1 := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set g := NondegMetric.ofRiemannian hR with hg
  set f : M → ℝ := fun _ => 1 with hf
  have hf2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f := contMDiff_const
  have hfc : Continuous f := continuous_const
  set u : ℝ → M → ℝ := fun t x => if t = 0 then 0 else A.solOp t f x - f x with hu
  set u' : ℝ → M → ℝ := fun t x => -g.laplaceBeltrami (u t) x with hu'
  have huS : ∀ t, t ≠ 0 → u t = fun x => A.solOp t f x - f x := fun t ht0 =>
    funext fun x => by simp only [hu, ht0, ↓reduceIte]
  have hΔu : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, g.laplaceBeltrami (u t) x = g.laplaceBeltrami (A.solOp t f) x := by
    intro t ht x
    rw [huS t ht.1.ne', laplaceBeltrami_sub_ofRiemannian (A.solOp_heat hN hfc ht).1 hf2 x, hf,
      laplaceBeltrami_const_ofRiemannian, sub_zero]
  have hC2 : ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (u t) := fun t ht => by
    rw [huS t ht.1.ne']
    exact (A.solOp_heat hN hfc ht).1.sub hf2
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t := by
    intro t ht x
    obtain ⟨D, hD, hDeq⟩ := (A.solOp_heat hN hfc ht).2 x
    have hev : (fun s => u s x) =ᶠ[𝓝 t] fun s => A.solOp s f x - f x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht.1) fun s hs => by
        simp only [hu, (show (0 : ℝ) < s from hs).ne', ↓reduceIte]
    have hΔ : u' t x = D - 0 := by
      simp only [hu']
      rw [hΔu t ht x]
      linarith
    rw [hΔ]; exact (hD.sub (hasDerivAt_const t (f x))).congr_of_eventuallyEq hev
  obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf2
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  have hu0 := fun ε (hε : (0 : ℝ) < ε) => A.leviKernel_delta hN hfc ε hε
  have hres := heat_unique hR (u := u) (u' := u') (T := 1)
    (fun t ht => by
      by_cases ht0 : t = 0
      · simp only [hu, ht0, ↓reduceIte]; exact continuous_const
      · rw [huS t ht0]
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        exact (A.solOp_heat hN hfc ht').1.continuous.sub hfc)
    (fun x t ht => by
      by_cases ht0 : t = 0
      · subst ht0
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨a, ha, haδ⟩ := hu0 (ε / 2) (by linarith)
        refine ⟨a, ha, fun s hs hds => ?_⟩
        rw [Real.dist_eq, sub_zero] at hds
        simp only [hu, ↓reduceIte, Real.dist_eq, sub_zero]
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte, abs_zero]; exact hε
        · simp only [hs0, ↓reduceIte]
          have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          rw [abs_of_pos hspos] at hds
          have h1 := haδ s ⟨hspos, hds⟩ x
          simp only [solOp]
          linarith
      · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        exact (hd t ht' x).continuousAt.continuousWithinAt)
    (fun t₁ _ => ⟨CS + 1, fun t ht x => by
      by_cases ht0 : t = 0
      · simp only [hu, ht0, ↓reduceIte, abs_zero]; positivity
      · simp only [hu, ht0, ↓reduceIte]
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), by linarith [ht.2]⟩
        refine (abs_sub _ _).trans (add_le_add ((hCS t ht1).1 x) ?_)
        simp [hf]⟩)
    (fun t ht => (g.continuous_laplaceBeltrami (hC2 t ht)).neg)
    (fun a b ha hb => ⟨CL * CS, fun t ht x => by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.le⟩
      simp only [hu', abs_neg]
      rw [hΔu t ht' x]
      exact hCL _ (A.solOp_heat hN hfc ht').1 _ (hCS t ht1).2 x⟩)
    (fun x => by simp only [hu, ↓reduceIte])
    hC2 hd (fun t _ x => by simp only [hu']; ring)
  intro t ht x
  have h := hres t ⟨ht.1.le, ht.2⟩ x
  simp only [hu, ht.1.ne', ↓reduceIte, hf] at h
  linarith

/-- **Every eigenbasis of the heat semigroup contains the eigenvalue `0`** on a non-empty manifold: if
`P_{1/2} b_i = e^{-λ_i/2} b_i` for a Hilbert basis `(b_i)`, then `λ_i = 0` for some `i`. -/
theorem exists_lam_eq_zero [Nonempty M] (hN : (n : ℝ) / 2 + 2 ≤ N) {ι : Type}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (lam : ι → ℝ)
    (hb : ∀ i, A.heatOp (1 / 2) (b i) = ((Real.exp (-(1 / 2) * lam i) : ℝ) : ℂ) • b i) : ∃ i, lam i = 0 := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set one := ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ (1 : C(M, ℂ)) with hone
  have hcoe := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
    (μ := (NondegMetric.ofRiemannian hR).volumeMeasure) (1 : C(M, ℂ))
  have hone0 : one ≠ 0 := by
    intro h0
    have h1 : ((1 : C(M, ℂ)) : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] (0 : M → ℂ) := by
      refine hcoe.symm.trans ?_
      rw [← hone, h0]; exact Lp.coeFn_zero _ _ _
    have h2 := (Continuous.ae_eq_iff_eq _ (1 : C(M, ℂ)).continuous continuous_const).1 h1
    have h3 : (1 : ℂ) = 0 := congr_fun h2 (Classical.arbitrary M)
    exact one_ne_zero h3
  have hPone : A.heatOp (1 / 2) one = one := by
    rw [show A.heatOp (1 / 2) one = ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ
      (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC (1 / 2)) one) from rfl,
      hone]
    congr 1
    ext x
    have hri := A.re_im_kernelToC hN ⟨h12.1, h12.2.le⟩ (1 : C(M, ℂ)).continuous hcoe x
    apply Complex.ext
    · rw [hri.1]; simpa using A.solOp_one hN _ h12 x
    · rw [hri.2]; simp [solOp]
  obtain ⟨i, hi⟩ : ∃ i, inner ℂ (b i) one ≠ 0 := by
    by_contra h
    push Not at h
    apply hone0
    have hs := b.hasSum_repr one
    simp only [HilbertBasis.repr_apply_apply, h, zero_smul] at hs
    exact (hasSum_zero.unique hs).symm
  refine ⟨i, ?_⟩
  have h1 : inner ℂ (b i) (A.heatOp (1 / 2) one) = ((Real.exp (-(1 / 2) * lam i) : ℝ) : ℂ) * inner ℂ (b i) one := by
    rw [← A.heatOp_symm hN h12, hb i, inner_smul_left, Complex.conj_ofReal]
  rw [hPone] at h1
  have h2 : ((Real.exp (-(1 / 2) * lam i) : ℝ) : ℂ) = 1 := by
    have := mul_right_cancel₀ hi (h1.symm.trans (one_mul _).symm)
    exact this
  have h3 : Real.exp (-(1 / 2) * lam i) = 1 := by exact_mod_cast h2
  have := Real.exp_eq_one_iff _ |>.1 h3
  linarith

end ParametrixAtlas

end Lightlike
