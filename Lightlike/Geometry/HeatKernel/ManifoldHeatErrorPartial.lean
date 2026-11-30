import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorDeriv

/-!
# Derivatives of the heat error in the first variable

For every `y ∈ M` and every atlas chart `κ_i`, the heat error `x ↦ R(t, x, y)` of the manifold parametrix is smooth near
every point of the closed chart ball of radius `ρ_i`, and its derivatives of order `≤ ℓ` in the chart are
`O(t^{N − n/2 − ℓ})` uniformly in `y` and `t ∈ (0, 1]` (`Lightlike.ParametrixAtlas.heatErr_partial_le`). This is the
`C^ℓ` regularity in the first slot that the Levi iterates inherit (Liu Bo, *Note on Global Analysis on Manifolds*,
Lemma 3.2.5, p. 115, read). The slice bound `‖D^m f(·, b)(a)‖ ≤ ‖D^m f(a, b)‖` is `Lightlike.norm_iteratedFDeriv_slice_le`.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Slice

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A slice of a `C^k` function on an open set is `C^k` on the slice. -/
theorem contDiffOn_slice {f : E × F → G} {V : Set (E × F)} {k : WithTop ℕ∞} (hf : ContDiffOn ℝ k f V) (b : F) :
    ContDiffOn ℝ k (fun a => f (a, b)) {a | (a, b) ∈ V} :=
  hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ha => ha

/-- **The derivatives of a slice are bounded by the full derivatives**: `‖D^m f(·, b)(a)‖ ≤ ‖D^m f(a, b)‖`. -/
theorem norm_iteratedFDeriv_slice_le {f : E × F → G} {V : Set (E × F)} (hV : IsOpen V) {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f V) {a : E} {b : F} (hab : (a, b) ∈ V) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ k) :
    ‖iteratedFDeriv ℝ m (fun a' => f (a', b)) a‖ ≤ ‖iteratedFDeriv ℝ m f (a, b)‖ := by
  set f₂ : E × F → G := fun z => f (z + (0, b)) with hf₂
  set V₂ := (fun z : E × F => z + (0, b)) ⁻¹' V with hV₂
  have hV₂o : IsOpen V₂ := hV.preimage (continuous_id.add continuous_const)
  have hf₂s : ContDiffOn ℝ k f₂ V₂ := hf.comp (contDiffOn_id.add contDiffOn_const) fun _ hz => hz
  have hS : (ContinuousLinearMap.inl ℝ E F) ⁻¹' V₂ = {a' | (a', b) ∈ V} := by
    ext a'; simp [hV₂]
  have hSo : IsOpen {a' | (a', b) ∈ V} := hV.preimage (continuous_id.prodMk continuous_const)
  have haS : a ∈ {a' | (a', b) ∈ V} := hab
  have hinl : ContinuousLinearMap.inl ℝ E F a ∈ V₂ := by simpa [hV₂] using hab
  have hg : (fun a' => f (a', b)) = f₂ ∘ ContinuousLinearMap.inl ℝ E F := funext fun a' => by simp [hf₂]
  rw [← iteratedFDerivWithin_of_isOpen m hSo haS, hg, ← hS,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right _ hf₂s hV₂o.uniqueDiffOn (hS ▸ hSo.uniqueDiffOn) hinl hm,
    iteratedFDerivWithin_of_isOpen m hV₂o hinl]
  have h2 : iteratedFDeriv ℝ m f₂ (ContinuousLinearMap.inl ℝ E F a) = iteratedFDeriv ℝ m f (a, b) := by
    rw [hf₂, iteratedFDeriv_comp_add_right]; simp
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E F)
  calc _ ≤ ‖iteratedFDeriv ℝ m f (a, b)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _

end Slice

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- Every point lies in the open chart ball of radius `ρ_i` of some atlas chart. -/
theorem exists_mem_ball (y : M) : ∃ i, y ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source ∧
    extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) y ∈
      ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i) := by
  have hsum : ∑ i, A.φ i y = 1 := by
    have := A.φ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, A.φ i y ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero fun i hi => h i hi] at hsum
    exact zero_ne_one hsum
  have := A.subordinate i (subset_tsupport _ hi)
  exact ⟨i, this.1, this.2⟩

/-- **The heat error in the first variable**: near every point `a` of the closed chart ball of radius `ρ_i`, the
function `a' ↦ R(t, κ_i⁻¹ a', y)` is smooth on an open set, and its derivatives of order `≤ ℓ` at `a` are
`≤ C t^{N − n/2 − ℓ}`, uniformly in `y ∈ M` and `t ∈ (0, 1]`. -/
theorem heatErr_partial_le [CompactSpace M] (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i : A.ι, ∀ y : M,
      ∀ a ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ∃ V : Set (Fin n → ℝ), IsOpen V ∧ a ∈ V ∧
          ContDiffOn ℝ ∞ (fun a' => A.heatErr t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) V ∧
          ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (fun a' => A.heatErr t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) a‖ ≤
            C * t ^ ((N : ℝ) - n / 2 - ℓ) := by
  have hb := fun ijk : A.ι × A.ι × A.ι => A.exists_errTerm_bound ijk.1 ijk.2.1 ijk.2.2 ℓ
  choose Cb hCb0 hCb using hb
  refine ⟨∑ i, ∑ i', ∑ j, Cb (i, i', j), Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hCb0 _, fun t ht i y a ha => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow0 : 0 ≤ t ^ ((N : ℝ) - n / 2 - ℓ) := (Real.rpow_pos_of_pos ht0 _).le
  obtain ⟨i', hyi', hyb⟩ := A.exists_mem_ball y
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set b := κi' y with hb'
  have hbB : b ∈ closedBall (κi' (A.z i')) (A.ρ i') := ball_subset_closedBall hyb
  have hyb' : κi'.symm b = y := κi'.left_inv hyi'
  have hloc := fun j => hCb (i, i', j) t ht a ha b hbB
  choose V hVo hmV hVs hVb using hloc
  set W := ⋂ j, V j with hW
  have hWo : IsOpen W := isOpen_iInter_of_finite hVo
  have hmW : (a, b) ∈ W := mem_iInter.2 hmV
  have hWs : ∀ j, ContDiffOn ℝ ∞ (A.errTerm i i' j t) W := fun j => (hVs j).mono (iInter_subset _ j)
  set S := {a' | (a', b) ∈ W} with hS
  have hSo : IsOpen S := hWo.preimage (continuous_id.prodMk continuous_const)
  have haS : a ∈ S := hmW
  have hfun : (fun a' => A.heatErr t ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') y) =
      ∑ j, fun a' => A.errTerm i i' j t (a', b) := funext fun a' => by
    rw [Finset.sum_apply, A.heatErr_eq ht0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [errTerm]
    rw [hyb']
  have hSs : ∀ j, ContDiffOn ℝ ∞ (fun a' => A.errTerm i i' j t (a', b)) S := fun j => contDiffOn_slice (hWs j) b
  refine ⟨S, hSo, haS, ?_, fun m hm => ?_⟩
  · rw [hfun]
    have := ContDiffOn.sum (s := Finset.univ) fun j _ => hSs j
    convert this using 1
    funext a'; simp [Finset.sum_apply]
  rw [hfun, ← iteratedFDerivWithin_of_isOpen m hSo haS,
    iteratedFDerivWithin_sum_apply hSo.uniqueDiffOn haS
      (fun j _ => ((hSs j).of_le (by exact_mod_cast le_top)) a haS)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖iteratedFDerivWithin ℝ m (fun a' => A.errTerm i i' j t (a', b)) S a‖
      ≤ ∑ j, Cb (i, i', j) * t ^ ((N : ℝ) - n / 2 - ℓ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [iteratedFDerivWithin_of_isOpen m hSo haS]
        exact (norm_iteratedFDeriv_slice_le hWo (hWs j) hmW (by exact_mod_cast le_top)).trans (hVb j m hm)
    _ = (∑ j, Cb (i, i', j)) * t ^ ((N : ℝ) - n / 2 - ℓ) := by rw [Finset.sum_mul]
    _ ≤ (∑ i₁, ∑ i₂, ∑ j, Cb (i₁, i₂, j)) * t ^ ((N : ℝ) - n / 2 - ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have h1 : ∑ j, Cb (i, i', j) ≤ ∑ i₂, ∑ j, Cb (i, i₂, j) :=
          Finset.single_le_sum (f := fun i₂ => ∑ j, Cb (i, i₂, j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hCb0 _) (Finset.mem_univ i')
        have h2 : ∑ i₂, ∑ j, Cb (i, i₂, j) ≤ ∑ i₁, ∑ i₂, ∑ j, Cb (i₁, i₂, j) :=
          Finset.single_le_sum (f := fun i₁ => ∑ i₂, ∑ j, Cb (i₁, i₂, j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCb0 _) (Finset.mem_univ i)
        linarith

end ParametrixAtlas

end Lightlike
