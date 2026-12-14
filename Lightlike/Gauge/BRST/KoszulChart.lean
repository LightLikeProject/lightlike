import Lightlike.Gauge.BRST.KoszulLocal

/-!
# Submersion charts

Near a point where the derivative of a smooth `φ : E → ℝᵏ` is onto, `φ` is the first coordinate of a smooth chart
`ψ = (φ, π) : E → ℝᵏ × ℝᵐ`, with `π` a linear coordinate system on a complement of the kernel. The chart has a smooth
inverse `θ` on a ball `B` (inverse function theorem). On a manifold, composing with `extChartAt` gives a chart
`κ` of a neighbourhood `W` of a regular zero of `Φ : M → ℝᵏ` onto a ball, in which `Φ` is the first coordinate.
-/

namespace Lightlike.Gauge.BRST

open Set Filter Topology Metric
open scoped ContDiff Manifold

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flat submersion chart.** -/
theorem exists_submersion_chart {φ : E → Fin k → ℝ} {U : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hsurj : Function.Surjective (fderiv ℝ φ z₀)) :
    ∃ (m : ℕ) (ψ : E → (Fin k → ℝ) × (Fin m → ℝ)) (θ : (Fin k → ℝ) × (Fin m → ℝ) → E) (N : Set E) (r : ℝ),
      0 < r ∧ (∀ z, (ψ z).1 = φ z) ∧ ContDiffOn ℝ ∞ ψ U ∧ IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧
      (∀ z ∈ N, θ (ψ z) = z) ∧ (∀ y ∈ ball (ψ z₀) r, θ y ∈ N ∧ ψ (θ y) = y) ∧
      ContDiffOn ℝ ∞ θ (ball (ψ z₀) r) := by
  set L := fderiv ℝ φ z₀ with hL
  set K := LinearMap.ker (L : E →ₗ[ℝ] Fin k → ℝ)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  set m := Module.finrank ℝ K
  let bK := Module.finBasis ℝ K
  let π₀ : E →ₗ[ℝ] (Fin m → ℝ) := bK.equivFun.toLinearMap ∘ₗ K.projectionOnto C hC
  let π : E →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap π₀
  set ψ : E → (Fin k → ℝ) × (Fin m → ℝ) := fun z => (φ z, π z) with hψ
  -- the derivative `(L, π)` is an isomorphism
  set Lm : E →L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) := L.prod π
  have hinj : Function.Injective Lm := by
    intro v w hvw
    have h0 : Lm (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hL0 : L (v - w) = 0 := congrArg Prod.fst h0
    have hπ0 : π (v - w) = 0 := congrArg Prod.snd h0
    have hK : v - w ∈ K := hL0
    have hP : K.projectionOnto C hC (v - w) = ⟨v - w, hK⟩ := Submodule.projectionOnto_apply_left hC ⟨_, hK⟩
    have : bK.equivFun ⟨v - w, hK⟩ = 0 := by
      have := hπ0; simp only [π, π₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
        Function.comp_apply, hP] at this; exact this
    have := bK.equivFun.injective (this.trans (map_zero _).symm)
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  have hrank : Module.finrank ℝ E = Module.finrank ℝ ((Fin k → ℝ) × (Fin m → ℝ)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] Fin k → ℝ)
    have hr : LinearMap.range (L : E →ₗ[ℝ] Fin k → ℝ) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun] at h
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, ← h]
  have hsurjLm : Function.Surjective Lm :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (Lm : E →ₗ[ℝ] _)) hrank).1 hinj
  let G : E ≃L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
    (LinearEquiv.ofBijective (Lm : E →ₗ[ℝ] _) ⟨hinj, hsurjLm⟩).toContinuousLinearEquiv
  have hG : (G : E →L[ℝ] _) = Lm := by ext v <;> rfl
  -- `ψ` is smooth on `U`, with strict derivative `G` at `z₀`
  have hψU : ContDiffOn ℝ ∞ ψ U := hφ.prodMk π.contDiff.contDiffOn
  have hφa : ContDiffAt ℝ ∞ φ z₀ := hφ.contDiffAt (hU.mem_nhds hz₀)
  have hstrict : HasStrictFDerivAt ψ (G : E →L[ℝ] _) z₀ := by
    rw [hG]
    exact (hφa.hasStrictFDerivAt (by simp)).prodMk π.hasStrictFDerivAt
  set PH := hstrict.toOpenPartialHomeomorph ψ
  have hPH : (PH : E → _) = ψ := hstrict.toOpenPartialHomeomorph_coe
  -- near `z₀` the derivative of `ψ` stays an isomorphism
  have hfd : ContinuousAt (fderiv ℝ ψ) z₀ :=
    ((hψU.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hz₀))
  have hfdz₀ : fderiv ℝ ψ z₀ = (G : E →L[ℝ] _) := hstrict.hasFDerivAt.fderiv
  have hN₀ : fderiv ℝ ψ ⁻¹' range (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (R₂ := ℝ)
      (σ₁₂ := RingHom.id ℝ) (M₁ := E) (M₂ := (Fin k → ℝ) × (Fin m → ℝ))) ∈ 𝓝 z₀ :=
    hfd.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨G, hfdz₀.symm⟩)
  obtain ⟨N₀, hN₀s, hN₀o, hz₀N₀⟩ := _root_.mem_nhds_iff.1 hN₀
  set N := PH.source ∩ U ∩ N₀ with hN
  have hNo : IsOpen N := (PH.open_source.inter hU).inter hN₀o
  have hz₀N : z₀ ∈ N := ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, hz₀⟩, hz₀N₀⟩
  -- a ball around `ψ z₀` in the target whose preimage lies in `N`
  have hy₀ : ψ z₀ ∈ PH.target := by rw [← hPH]; exact hstrict.image_mem_toOpenPartialHomeomorph_target
  have hsymm₀ : PH.symm (ψ z₀) = z₀ := by
    rw [← hPH]; exact PH.left_inv hstrict.mem_toOpenPartialHomeomorph_source
  have hB : PH.target ∩ PH.symm ⁻¹' N ∈ 𝓝 (ψ z₀) :=
    inter_mem (PH.open_target.mem_nhds hy₀)
      ((PH.continuousAt_symm hy₀).preimage_mem_nhds (by rw [hsymm₀]; exact hNo.mem_nhds hz₀N))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨m, ψ, PH.symm, N, r, hr, fun z => rfl, hψU, hNo, hz₀N, fun z hz => hz.1.2,
    fun z hz => ?_, fun y hy => ⟨(hball hy).2, ?_⟩, fun y hy => ?_⟩
  · have := PH.left_inv hz.1.1; rwa [hPH] at this
  · have := PH.right_inv (hball hy).1; rwa [hPH] at this
  · -- the inverse is smooth at every point of the ball
    have hyT := (hball hy).1
    have hyN : PH.symm y ∈ N := (hball hy).2
    obtain ⟨G', hG'⟩ := hN₀s hyN.2
    have hψa : ContDiffAt ℝ ∞ ψ (PH.symm y) := hψU.contDiffAt (hU.mem_nhds hyN.1.2)
    have hder : HasFDerivAt PH (G' : E →L[ℝ] _) (PH.symm y) := by
      rw [hPH, hG']; exact (hψa.differentiableAt (by simp)).hasFDerivAt
    rw [← hPH] at hψa
    exact (PH.contDiffAt_symm hyT hder hψa).contDiffWithinAt

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A chart at a regular zero** in which `Φ` is the first coordinate: `κ : W → ball y₀ r` with smooth inverse `λ`. -/
theorem exists_regular_chart {Φ : M → Fin k → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Φ) {x₀ : M}
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) Φ x₀)) :
    ∃ (m : ℕ) (κ : M → (Fin k → ℝ) × (Fin m → ℝ)) (lam : (Fin k → ℝ) × (Fin m → ℝ) → M) (W : Set M)
      (y₀ : (Fin k → ℝ) × (Fin m → ℝ)) (r : ℝ), 0 < r ∧ y₀.1 = Φ x₀ ∧ κ x₀ = y₀ ∧ IsOpen W ∧ x₀ ∈ W ∧
      (∀ x ∈ W, κ x ∈ ball y₀ r ∧ lam (κ x) = x) ∧ (∀ y ∈ ball y₀ r, lam y ∈ W ∧ κ (lam y) = y) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ) × (Fin m → ℝ)) ∞ κ W ∧
      ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin m → ℝ)) 𝓘(ℝ, E) ∞ lam (ball y₀ r) ∧ ∀ x ∈ W, Φ x = (κ x).1 := by
  set e := extChartAt 𝓘(ℝ, E) x₀ with he
  have hUo : IsOpen e.target := isOpen_extChartAt_target x₀
  have hφ : ContDiffOn ℝ ∞ (Φ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hΦ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hz₀ : e x₀ ∈ e.target := mem_extChartAt_target x₀
  -- the differential of `Φ` at `x₀` is the derivative of `Φ ∘ e⁻¹` at `e x₀`
  have hsurj : Function.Surjective (fderiv ℝ (Φ ∘ e.symm) (e x₀)) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) Φ x₀ := hΦ.mdifferentiableAt (by simp)
    have hw : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) x₀ Φ = Φ ∘ e.symm := by
      simp [writtenInExtChartAt, he]
    intro w
    obtain ⟨v, hv⟩ := hreg w
    rw [hmd.mfderiv, hw, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hv
    exact ⟨v, hv⟩
  obtain ⟨m, ψ, θ, N, r, hr, hψ1, hψU, hNo, hz₀N, hNU, hθψ, hball, hθ⟩ :=
    exists_submersion_chart hUo hφ hz₀ hsurj
  have hψc : ContinuousOn ψ N := hψU.continuousOn.mono hNU
  have hWo : IsOpen (e.source ∩ e ⁻¹' (N ∩ ψ ⁻¹' ball (ψ (e x₀)) r)) :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      (hψc.isOpen_inter_preimage hNo isOpen_ball)
  refine ⟨m, ψ ∘ e, e.symm ∘ θ, e.source ∩ e ⁻¹' (N ∩ ψ ⁻¹' ball (ψ (e x₀)) r), ψ (e x₀), r, hr, ?_, rfl, hWo,
    ⟨mem_extChartAt_source x₀, hz₀N, mem_ball_self hr⟩, fun x hx => ⟨hx.2.2, ?_⟩, fun y hy => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · rw [hψ1]; simp [he]
  · simp only [Function.comp_apply, hθψ _ hx.2.1, e.left_inv hx.1]
  · have hθN := (hball y hy).1
    have hθT : θ y ∈ e.target := hNU hθN
    have hr' : e (e.symm (θ y)) = θ y := e.right_inv hθT
    refine ⟨⟨e.map_target hθT, ?_⟩, ?_⟩
    · show e (e.symm (θ y)) ∈ N ∩ ψ ⁻¹' ball (ψ (e x₀)) r
      rw [hr']; exact ⟨hθN, by show ψ (θ y) ∈ ball (ψ (e x₀)) r; rw [(hball y hy).2]; exact hy⟩
    · simp only [Function.comp_apply, hr', (hball y hy).2]
  · refine (contMDiffOn_iff_contDiffOn.2 hψU).comp ((contMDiffOn_extChartAt (x := x₀)).mono ?_) ?_
    · intro x hx; rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hx.1
    · intro x hx; exact hNU hx.2.1
  · exact (contMDiffOn_extChartAt_symm x₀).comp (contMDiffOn_iff_contDiffOn.2 hθ)
      (fun y hy => hNU (hball y hy).1)
  · simp only [Function.comp_apply, hψ1, e.left_inv hx.1]

end Lightlike.Gauge.BRST
