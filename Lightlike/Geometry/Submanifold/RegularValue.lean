import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Regular values: the submersion normal form

The local step of the regular value theorem, for maps between finite-dimensional real normed spaces.
If `g : E → W` is smooth on an open set `U` and its derivative at `a ∈ U` is surjective, choose a
continuous projection `P` of `E` onto `K = ker (g' a)`. Then `x ↦ (g x, P (x - a))` restricts to a
smooth chart near `a` with smooth inverse, in which `g` is the first coordinate. Each level set of `g`
near `a` is then a slice `{w} × K` of the chart.
-/

open scoped ContDiff
open Set

namespace Lightlike.Geometry.Submanifold

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Submersion normal form.** A map smooth on an open set with surjective derivative at `a` is the
first coordinate of a smooth chart near `a` with smooth inverse, whose second coordinate is a
continuous projection onto the kernel of the derivative at `a`. -/
theorem exists_submersionChart {g : E → W} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {a : E} (ha : a ∈ U) (hsurj : Function.Surjective (fderiv ℝ g a)) :
    ∃ (P : E →L[ℝ] (fderiv ℝ g a).ker)
      (φ : OpenPartialHomeomorph E (W × (fderiv ℝ g a).ker)),
      (∀ k : (fderiv ℝ g a).ker, P (k : E) = k) ∧
      a ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ x ∈ φ.source, φ x = (g x, P (x - a))) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set g' := fderiv ℝ g a with hg'
  set K := g'.ker
  obtain ⟨P, hP⟩ := g'.ker_closedComplemented_of_finiteDimensional_range
  let Φ : E → W × K := fun x => (g x, P x - P a)
  have hΦc : ContDiffOn ℝ ∞ Φ U := hg.prodMk (P.contDiff.sub contDiff_const).contDiffOn
  have hΦd : ∀ x ∈ U, HasFDerivAt Φ ((fderiv ℝ g x).prod P) x := fun x hx =>
    (((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).prodMk
      (P.hasFDerivAt.sub_const (P a))
  -- the derivative at `a` is invertible
  set L : E →L[ℝ] W × K := g'.prod P with hL
  have hinj : Function.Injective L := by
    intro v w hvw
    rw [← sub_eq_zero]
    have h0 : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    simp only [hL, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h0
    have hk : v - w ∈ K := h0.1
    have := hP ⟨v - w, hk⟩
    rw [h0.2] at this
    exact congrArg Subtype.val this.symm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (W × K) := by
    rw [Module.finrank_prod]
    have hr := LinearMap.finrank_range_add_finrank_ker (g' : E →ₗ[ℝ] W)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
    exact hr.symm
  let Le : E ≃L[ℝ] W × K :=
    (LinearMap.linearEquivOfInjective (L : E →ₗ[ℝ] W × K) hinj hdim).toContinuousLinearEquiv
  have hLe : (Le : E →L[ℝ] W × K) = L := by ext1 v; rfl
  have hΦa : HasFDerivAt Φ (Le : E →L[ℝ] W × K) a := by rw [hLe]; exact hΦd a ha
  set φ₀ := (hΦc.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph Φ hΦa (by simp)
  -- restrict to the open set where the derivative stays invertible
  set S := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] W × K) → E →L[ℝ] W × K)
  have hS : IsOpen S :=
    (hΦc.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  refine ⟨P, φ₀.restrOpen S hS, fun k => hP k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨(hΦc.contDiffAt (hU.mem_nhds ha)).mem_toOpenPartialHomeomorph_source hΦa (by simp), ha, ?_⟩
    exact ⟨Le, by rw [(hΦd a ha).fderiv, hLe]⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hx.2.1
  · intro x _
    simp [φ₀, Φ, map_sub]
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact hΦc.mono fun x hx => hx.2.1
  · intro b hb
    have hs := (φ₀.restrOpen S hS).map_target hb
    rw [OpenPartialHomeomorph.restrOpen_source] at hs
    obtain ⟨e, he⟩ := hs.2.2
    have hx : (φ₀.restrOpen S hS).symm b ∈ U := hs.2.1
    refine ((φ₀.restrOpen S hS).contDiffAt_symm hb (f₀' := e) ?_ ?_).contDiffWithinAt
    · rw [he]
      exact ((hΦc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    · exact hΦc.contDiffAt (hU.mem_nhds hx)

/-- **Inverse function theorem, injective form.** A map smooth on an open set whose derivative at `a` is
injective, between spaces of the same dimension, restricts near `a` to a chart with smooth inverse. -/
theorem exists_localDiffeo_of_injective {Φ : E → W} {U : Set E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) {a : E} (ha : a ∈ U) (hinj : Function.Injective (fderiv ℝ Φ a))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ W) :
    ∃ φ : OpenPartialHomeomorph E W, a ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ x ∈ φ.source, φ x = Φ x) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hΦd : ∀ x ∈ U, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x hx =>
    ((hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let Le : E ≃L[ℝ] W :=
    (LinearMap.linearEquivOfInjective ((fderiv ℝ Φ a : E →L[ℝ] W) : E →ₗ[ℝ] W) hinj
      hdim).toContinuousLinearEquiv
  have hLe : (Le : E →L[ℝ] W) = fderiv ℝ Φ a := by ext1 v; rfl
  have hΦa : HasFDerivAt Φ (Le : E →L[ℝ] W) a := by rw [hLe]; exact hΦd a ha
  set φ₀ := (hΦ.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph Φ hΦa (by simp)
  set S := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] W) → E →L[ℝ] W)
  have hS : IsOpen S :=
    (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  refine ⟨φ₀.restrOpen S hS, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hΦ.contDiffAt (hU.mem_nhds ha)).mem_toOpenPartialHomeomorph_source hΦa (by simp), ha, Le, hLe⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hx.2.1
  · intro x _
    simp [φ₀]
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact hΦ.mono fun x hx => hx.2.1
  · intro b hb
    have hs := (φ₀.restrOpen S hS).map_target hb
    rw [OpenPartialHomeomorph.restrOpen_source] at hs
    obtain ⟨e, he⟩ := hs.2.2
    have hx : (φ₀.restrOpen S hS).symm b ∈ U := hs.2.1
    refine ((φ₀.restrOpen S hS).contDiffAt_symm hb (f₀' := e) ?_ ?_).contDiffWithinAt
    · rw [he]
      exact ((hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    · exact hΦ.contDiffAt (hU.mem_nhds hx)

section Slice

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

open Classical in
/-- **Slice chart.** If a chart `e : X → A × B` carries the points of a subset `L` in its source exactly onto
the slice `{a₀} × B`, its second coordinate is a chart of `L` (with the subspace topology) with values in
`B`. The point `z` only serves as a value of the inverse off the target. -/
noncomputable def sliceChart (e : OpenPartialHomeomorph X (A × B)) (L : Set X) (a₀ : A) (z : L)
    (hL : ∀ x ∈ e.source, x ∈ L ↔ (e x).1 = a₀) : OpenPartialHomeomorph L B where
  toFun y := (e y).2
  invFun b := if h : (a₀, b) ∈ e.target then
      ⟨e.symm (a₀, b), (hL _ (e.map_target h)).2 (by rw [e.right_inv h])⟩ else z
  source := Subtype.val ⁻¹' e.source
  target := {b | (a₀, b) ∈ e.target}
  map_source' := fun y hy => by
    have he : (a₀, (e y).2) = e y := Prod.ext ((hL y hy).1 y.2).symm rfl
    show (a₀, (e y).2) ∈ e.target
    rw [he]
    exact e.map_source hy
  map_target' := fun b hb => by
    show ((if h : (a₀, b) ∈ e.target then _ else z : L) : X) ∈ e.source
    rw [dif_pos (show (a₀, b) ∈ e.target from hb)]
    exact e.map_target hb
  left_inv' := fun y hy => by
    have he : (a₀, (e y).2) = e y := Prod.ext ((hL y hy).1 y.2).symm rfl
    have ht : (a₀, (e y).2) ∈ e.target := he ▸ e.map_source hy
    show (if h : (a₀, (e y).2) ∈ e.target then _ else z) = y
    rw [dif_pos ht]
    apply Subtype.ext
    show e.symm (a₀, (e y).2) = y
    rw [he, e.left_inv hy]
  right_inv' := fun b hb => by
    show (e ((if h : (a₀, b) ∈ e.target then _ else z : L) : X)).2 = b
    rw [dif_pos (show (a₀, b) ∈ e.target from hb)]
    show (e (e.symm (a₀, b))).2 = b
    rw [e.right_inv hb]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous fun t : {b | (a₀, b) ∈ e.target} => e.symm (a₀, (t : B)) :=
      e.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun t => t.2
    convert hc.subtype_mk (fun t => (hL _ (e.map_target t.2)).2 (by rw [e.right_inv t.2])) using 1
    funext t
    exact dif_pos t.2

theorem sliceChart_apply (e : OpenPartialHomeomorph X (A × B)) (L : Set X) (a₀ : A) (z : L)
    (hL : ∀ x ∈ e.source, x ∈ L ↔ (e x).1 = a₀) (y : L) : sliceChart e L a₀ z hL y = (e y).2 := rfl

theorem sliceChart_source (e : OpenPartialHomeomorph X (A × B)) (L : Set X) (a₀ : A) (z : L)
    (hL : ∀ x ∈ e.source, x ∈ L ↔ (e x).1 = a₀) :
    (sliceChart e L a₀ z hL).source = Subtype.val ⁻¹' e.source := rfl

theorem sliceChart_target (e : OpenPartialHomeomorph X (A × B)) (L : Set X) (a₀ : A) (z : L)
    (hL : ∀ x ∈ e.source, x ∈ L ↔ (e x).1 = a₀) :
    (sliceChart e L a₀ z hL).target = {b | (a₀, b) ∈ e.target} := rfl

open Classical in
theorem sliceChart_symm_apply (e : OpenPartialHomeomorph X (A × B)) (L : Set X) (a₀ : A) (z : L)
    (hL : ∀ x ∈ e.source, x ∈ L ↔ (e x).1 = a₀) {b : B} (hb : (a₀, b) ∈ e.target) :
    ((sliceChart e L a₀ z hL).symm b : X) = e.symm (a₀, b) := by
  show ((if h : (a₀, b) ∈ e.target then _ else z : L) : X) = _
  rw [dif_pos hb]

end Slice

section Level

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {N : Type} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

/-- The model fibre of a level set: `ℝ^(dim E - dim N)`. -/
abbrev LevelModel (E EN : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ EN))

/-- **Level-set slice chart in the chart of `M`.** At a point `z` of a level set `f⁻¹{c}` of a smooth map whose
differential at `z` is onto, there is a chart `ψ` of the model space `E`, smooth with smooth inverse, defined
inside the chart of `M` at `z`, whose first coordinate after the chart of `M` is `f` read in the chart of `N`
at `c`: the points of `M` in its domain lie on the level set exactly when that coordinate is the value of
`c` in its chart. -/
theorem exists_levelSlice {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f) {c : N} {z : M} (hz : f z = c)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f z)) :
    ∃ ψ : OpenPartialHomeomorph E (EN × LevelModel E EN),
      chartAt E z z ∈ ψ.source ∧ ψ.source ⊆ (chartAt E z).target ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x ∈ (chartAt E z).source, chartAt E z x ∈ ψ.source →
        (f x = c ↔ (ψ (chartAt E z x)).1 = chartAt EN c c) := by
  set eM := chartAt E z with heM
  set eN := chartAt EN c with heN
  set g : E → EN := eN ∘ f ∘ eM.symm with hg
  set U := eM.target ∩ eM.symm ⁻¹' (f ⁻¹' eN.source) with hU
  have hfc : Continuous f := hf.continuous
  have hUo : IsOpen U :=
    (hfc.comp_continuousOn eM.continuousOn_symm).isOpen_inter_preimage eM.open_target eN.open_source
  have hzs : z ∈ eM.source := mem_chart_source E z
  have hcs : c ∈ eN.source := mem_chart_source EN c
  have haU : eM z ∈ U := ⟨eM.map_source hzs, by simp [eM.left_inv hzs, hz, hcs]⟩
  -- `g` is smooth on `U`
  have hgU : ContDiffOn ℝ ∞ g U := by
    have hsub : eM.source ∩ f ⁻¹' eN.source ⊆ (chartAt E z).source := inter_subset_left
    have hmaps : MapsTo f (eM.source ∩ f ⁻¹' eN.source) (chartAt EN c).source := fun x hx => hx.2
    have h := ((contMDiffOn_iff_of_subset_source (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, EN)) (n := ∞) hsub hmaps).mp
      hf.contMDiffOn).2
    have himg : extChartAt 𝓘(ℝ, E) z '' (eM.source ∩ f ⁻¹' eN.source) = U := by
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
      exact eM.image_source_inter_eq' _
    rw [himg] at h
    convert h using 1
    funext y
    simp only [g, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, Function.comp_apply,
      modelWithCornersSelf_coe_symm, id_eq]
    rfl
  -- its derivative at `eM z` is the differential of `f` at `z`, hence onto
  have hgs : Function.Surjective (fderiv ℝ g (eM z)) := by
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EN) f z := hf.mdifferentiableAt (by simp)
    have h := hd.mfderiv
    have hw : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, EN) z f = g := by
      funext y
      simp only [writtenInExtChartAt, g, extChartAt_coe, extChartAt_coe_symm, hz, modelWithCornersSelf_coe,
        Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq]
      rfl
    rw [hw, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    intro w
    obtain ⟨v, hv⟩ := hsurj w
    refine ⟨v, ?_⟩
    have := congrArg (fun L => L v) h
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply] at this
    rw [← hv, this]
    rfl
  obtain ⟨P, φ, hP, haφ, hφU, hφ, hφc, hφs⟩ := exists_submersionChart hUo hgU haU hgs
  -- identify the kernel with the model fibre
  have hdim : Module.finrank ℝ ((fderiv ℝ g (eM z)).ker) =
      Module.finrank ℝ (LevelModel E EN) := by
    rw [finrank_euclideanSpace_fin]
    have hr := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g (eM z) : E →ₗ[ℝ] EN)
    rw [LinearMap.range_eq_top.mpr hgs, finrank_top] at hr
    omega
  let σ := ContinuousLinearEquiv.ofFinrankEq hdim
  let τ : (EN × (fderiv ℝ g (eM z)).ker) ≃L[ℝ] (EN × LevelModel E EN) :=
    (ContinuousLinearEquiv.refl ℝ EN).prodCongr σ
  refine ⟨φ.trans τ.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using haφ
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hy
    exact (hφU hy).1
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact τ.contDiff.comp_contDiffOn hφc
  · have ht : (φ.trans τ.toHomeomorph.toOpenPartialHomeomorph).target = τ.symm ⁻¹' φ.target := by
      ext y; simp [OpenPartialHomeomorph.trans_target]
    rw [ht]
    exact hφs.comp τ.symm.contDiff.contDiffOn fun y hy => hy
  · intro x hx hxs
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hxs
    have hfx : f x ∈ eN.source := by
      have := (hφU hxs).2
      simpa [eM.left_inv hx] using this
    have h1 : (φ.trans τ.toHomeomorph.toOpenPartialHomeomorph (eM x)).1 = eN (f x) := by
      simp [τ, hφ _ hxs, g, eM.left_inv hx]
    rw [h1]
    constructor
    · intro h; rw [h]
    · intro h; exact eN.injOn hfx hcs h

end Level

section Atlas

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {N : Type} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
  {f : M → N} {c : N}

/-- The straightening chart of `E` at a point of the level set (a choice from `exists_levelSlice`). -/
noncomputable def levelStraight (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    OpenPartialHomeomorph E (EN × LevelModel E EN) :=
  Classical.choose (exists_levelSlice hf z.2 (hreg z z.2))

theorem levelStraight_spec (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    let ψ := levelStraight hf hreg z
    chartAt E (z : M) z ∈ ψ.source ∧ ψ.source ⊆ (chartAt E (z : M)).target ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x ∈ (chartAt E (z : M)).source, chartAt E (z : M) x ∈ ψ.source →
        (f x = c ↔ (ψ (chartAt E (z : M) x)).1 = chartAt EN c c) :=
  Classical.choose_spec (exists_levelSlice hf z.2 (hreg z z.2))

/-- The slice chart of `M` at a point of the level set: the chart of `M` followed by the straightening chart. -/
noncomputable def levelSliceChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    OpenPartialHomeomorph M (EN × LevelModel E EN) :=
  (chartAt E (z : M)).trans (levelStraight hf hreg z)

theorem levelSliceChart_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    ∀ x ∈ (levelSliceChart hf hreg z).source,
      x ∈ f ⁻¹' {c} ↔ (levelSliceChart hf hreg z x).1 = chartAt EN c c := by
  intro x hx
  rw [levelSliceChart, OpenPartialHomeomorph.trans_source] at hx
  rw [levelSliceChart, OpenPartialHomeomorph.trans_apply, mem_preimage, mem_singleton_iff]
  exact (levelStraight_spec hf hreg z).2.2.2.2 x hx.1 hx.2

/-- The chart of the level set at `z`: the second coordinate of the slice chart. -/
noncomputable def levelChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    OpenPartialHomeomorph (f ⁻¹' {c}) (LevelModel E EN) :=
  sliceChart (levelSliceChart hf hreg z) (f ⁻¹' {c}) (chartAt EN c c) z (levelSliceChart_mem hf hreg z)

theorem mem_levelChart_source (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    z ∈ (levelChart hf hreg z).source := by
  rw [levelChart, sliceChart_source, mem_preimage, levelSliceChart, OpenPartialHomeomorph.trans_source]
  exact ⟨mem_chart_source E (z : M), (levelStraight_spec hf hreg z).1⟩

/-- The level set as a charted space over `ℝ^(dim E - dim N)`, with the slice charts. -/
noncomputable def levelChartedSpace (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) :
    ChartedSpace (LevelModel E EN) (f ⁻¹' {c}) where
  atlas := range (levelChart hf hreg)
  chartAt := levelChart hf hreg
  mem_chart_source := mem_levelChart_source hf hreg
  chart_mem_atlas z := mem_range_self z

/-- The transition maps of the slice charts are smooth. -/
theorem contDiffOn_levelChart_trans (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z z' : f ⁻¹' {c}) :
    ContDiffOn ℝ ∞ ((levelChart hf hreg z).symm.trans (levelChart hf hreg z'))
      ((levelChart hf hreg z).symm.trans (levelChart hf hreg z')).source := by
  set ψ := levelStraight hf hreg z
  set ψ' := levelStraight hf hreg z'
  set eM := chartAt E (z : M)
  set eM' := chartAt E (z' : M)
  set a₀ := chartAt EN c c
  obtain ⟨-, -, -, hψs, -⟩ := levelStraight_spec hf hreg z
  obtain ⟨-, -, hψ', -, -⟩ := levelStraight_spec hf hreg z'
  -- the coordinate change of `M`
  have hcc : ContDiffOn ℝ ∞ (eM' ∘ eM.symm) (eM.target ∩ eM.symm ⁻¹' eM'.source) := by
    have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, E)) (n := ∞) (z' : M) (z : M)
    simpa [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
      PartialEquiv.trans_source] using h
  -- the transition through the slice charts
  set T : EN × LevelModel E EN → EN × LevelModel E EN := ψ' ∘ (eM' ∘ eM.symm) ∘ ψ.symm
  set S := ((levelSliceChart hf hreg z).symm.trans (levelSliceChart hf hreg z')).source
  have hS : ∀ w ∈ S, w ∈ ψ.target ∧ ψ.symm w ∈ eM.target ∧ eM.symm (ψ.symm w) ∈ eM'.source ∧
      eM' (eM.symm (ψ.symm w)) ∈ ψ'.source := by
    intro w hw
    simp only [S, levelSliceChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.coe_trans, mem_inter_iff, mem_preimage, Function.comp_apply] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
  have hT : ContDiffOn ℝ ∞ T S :=
    hψ'.comp (hcc.comp (hψs.mono fun w hw => (hS w hw).1) fun w hw => ⟨(hS w hw).2.1, (hS w hw).2.2.1⟩)
      fun w hw => (hS w hw).2.2.2
  have hT1 : ContDiffOn ℝ ∞ (fun b : LevelModel E EN => (T (a₀, b)).2)
      ((levelChart hf hreg z).symm.trans (levelChart hf hreg z')).source := by
    refine contDiff_snd.comp_contDiffOn (hT.comp (contDiff_const.prodMk contDiff_id).contDiffOn ?_)
    intro b hb
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hb1' : (a₀, b) ∈ (levelSliceChart hf hreg z).target := hb1
    rw [mem_preimage, levelChart, sliceChart_source, mem_preimage, levelChart,
      sliceChart_symm_apply _ _ _ _ _ hb1'] at hb2
    show (a₀, b) ∈ ((levelSliceChart hf hreg z).symm.trans (levelSliceChart hf hreg z')).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hb1', hb2⟩
  refine hT1.congr fun b hb => ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hb
  have hb1' : (a₀, b) ∈ (levelSliceChart hf hreg z).target := hb.1
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, levelChart, sliceChart_apply,
    levelChart, sliceChart_symm_apply _ _ _ _ _ hb1']
  rfl

/-- The level set with its slice charts is a smooth manifold. -/
theorem levelSet_isManifold (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) :
    letI := levelChartedSpace hf hreg
    IsManifold 𝓘(ℝ, LevelModel E EN) ∞ (f ⁻¹' {c}) := by
  letI := levelChartedSpace hf hreg
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨z, rfl⟩ := he
  obtain ⟨z', rfl⟩ := he'
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using contDiffOn_levelChart_trans hf hreg z z'

end Atlas

section Embedding

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {N : Type} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
  {f : M → N} {c : N}

/-- The differential of a map between manifolds modelled on `F` and `W`, as a continuous linear map `F →L[ℝ] W`. -/
noncomputable def mfderivL {F W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P Q : Type} [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace Q]
    [ChartedSpace W Q] (g : P → Q) (x : P) : F →L[ℝ] W :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, W) g x

/-- The affine identification `(w, b) ↦ L (b, w - a₀)` of `EN × F` with `E`. -/
noncomputable def levelAffine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (F × EN) ≃L[ℝ] E)
    (a₀ : EN) : (EN × F) ≃ₜ E where
  toFun w := L (w.2, w.1 + -a₀)
  invFun v := ((L.symm v).2 + a₀, (L.symm v).1)
  left_inv w := by simp
  right_inv v := by simp
  continuous_toFun := L.continuous.comp (continuous_snd.prodMk (continuous_fst.add continuous_const))
  continuous_invFun :=
    ((continuous_snd.comp L.symm.continuous).add continuous_const).prodMk (continuous_fst.comp L.symm.continuous)

/-- At a point of a regular level set, `dim N ≤ dim M` and the model fibre has the complementary dimension. -/
theorem finrank_levelModel_add (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    Module.finrank ℝ (LevelModel E EN) + Module.finrank ℝ EN = Module.finrank ℝ E := by
  have hs := hreg z z.2
  have hle : Module.finrank ℝ EN ≤ Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_le (mfderivL (F := E) (W := EN) f z : E →ₗ[ℝ] EN)
    rwa [LinearMap.range_eq_top.mpr (show Function.Surjective (mfderivL (F := E) (W := EN) f z) from hs),
      finrank_top] at h
  rw [finrank_euclideanSpace_fin]
  omega

/-- The chart of `M` at a point of the level set in which the inclusion reads `b ↦ (b, 0)`: the slice chart,
with the level value moved to the origin, the factors swapped, and a linear identification with `E`. -/
noncomputable def levelCodChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c})
    (L : (LevelModel E EN × EN) ≃L[ℝ] E) : OpenPartialHomeomorph M E :=
  (levelSliceChart hf hreg z).trans (levelAffine L (chartAt EN c c)).toOpenPartialHomeomorph

theorem levelCodChart_mem_maximalAtlas (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c})
    (L : (LevelModel E EN × EN) ≃L[ℝ] E) :
    levelCodChart hf hreg z L ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  obtain ⟨-, hψU, hψ, hψs, -⟩ := levelStraight_spec hf hreg z
  set ψ := levelStraight hf hreg z
  set eM := chartAt E (z : M)
  set a₀ := chartAt EN c c
  let K : EN × LevelModel E EN → E := fun w => L (w.2, w.1 + -a₀)
  let Ki : E → EN × LevelModel E EN := fun v => ((L.symm v).2 + a₀, (L.symm v).1)
  have hK : ContDiff ℝ ∞ K :=
    L.contDiff.comp (contDiff_snd.prodMk (contDiff_fst.add contDiff_const))
  have hKi : ContDiff ℝ ∞ Ki :=
    ((contDiff_snd.comp L.symm.contDiff).add contDiff_const).prodMk (contDiff_fst.comp L.symm.contDiff)
  have hcoe : ⇑(levelCodChart hf hreg z L) = K ∘ ψ ∘ eM := by
    funext x; rfl
  have hcoes : ⇑(levelCodChart hf hreg z L).symm = eM.symm ∘ ψ.symm ∘ Ki := by
    funext v
    rfl
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · rw [hcoe]
    have hsrc : (levelCodChart hf hreg z L).source = eM.source ∩ eM ⁻¹' ψ.source := by
      simp [levelCodChart, levelSliceChart, OpenPartialHomeomorph.trans_source, eM, ψ]
    rw [hsrc]
    exact hK.contMDiff.comp_contMDiffOn ((hψ.contMDiffOn).comp
      ((contMDiffOn_chart (x := (z : M))).mono inter_subset_left) fun x hx => hx.2)
  · rw [hcoes]
    have htgt : (levelCodChart hf hreg z L).target = Ki ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' eM.target) := by
      ext v
      simp only [levelCodChart, levelSliceChart, OpenPartialHomeomorph.trans_target,
        Homeomorph.toOpenPartialHomeomorph_target, inter_univ, mem_preimage, mem_inter_iff, mem_univ, true_and]
      rfl
    rw [htgt]
    exact (contMDiffOn_chart_symm (x := (z : M))).comp
      (hψs.contMDiffOn.comp hKi.contMDiff.contMDiffOn fun v hv => hv.1) fun v hv => hv.2

/-- **The inclusion of a regular level set is a smooth embedding**: in the slice charts it reads
`b ↦ (b, 0)`. -/
theorem levelSet_isSmoothEmbedding (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) :
    letI := levelChartedSpace hf hreg
    IsSmoothEmbedding 𝓘(ℝ, LevelModel E EN) 𝓘(ℝ, E) ∞ (Subtype.val : f ⁻¹' {c} → M) := by
  letI := levelChartedSpace hf hreg
  haveI := levelSet_isManifold hf hreg
  refine ⟨⟨EN, inferInstance, inferInstance, fun z => ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  let L : (LevelModel E EN × EN) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod]; exact finrank_levelModel_add hf hreg z)
  have hz := mem_levelChart_source hf hreg z
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt L
    (levelChart hf hreg z) (levelCodChart hf hreg z L) hz ?_
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, LevelModel E EN)) (n := ∞) z)
    (levelCodChart_mem_maximalAtlas hf hreg z L) ?_
  · rw [levelChart, sliceChart_source, mem_preimage] at hz
    simpa [levelCodChart, OpenPartialHomeomorph.trans_source] using hz
  · intro b hb
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm, preimage_id,
      modelWithCornersSelf_coe, range_id, inter_univ] at hb
    have hb' : (chartAt EN c c, b) ∈ (levelSliceChart hf hreg z).target := hb
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    rw [show ((levelChart hf hreg z).symm b : M) = (levelSliceChart hf hreg z).symm (chartAt EN c c, b) from
      sliceChart_symm_apply _ _ _ _ _ hb']
    show levelAffine L (chartAt EN c c)
        ((levelSliceChart hf hreg z) ((levelSliceChart hf hreg z).symm (chartAt EN c c, b))) = L (b, 0)
    rw [(levelSliceChart hf hreg z).right_inv hb']
    simp [levelAffine]

/-- **The tangent space of a regular level set is the kernel of the differential**: the differential of the
inclusion has range `ker df`. It lies in the kernel since `f` is constant on the level set, and both have
dimension `dim M - dim N` (the inclusion is an immersion, `df` is onto). -/
theorem range_mfderiv_val_eq_ker (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) (z : f ⁻¹' {c}) :
    letI := levelChartedSpace hf hreg
    LinearMap.range (mfderivL (F := LevelModel E EN) (W := E) (Subtype.val : f ⁻¹' {c} → M) z).toLinearMap =
      LinearMap.ker (mfderivL (F := E) (W := EN) f z).toLinearMap := by
  letI := levelChartedSpace hf hreg
  haveI := levelSet_isManifold hf hreg
  have hemb := levelSet_isSmoothEmbedding hf hreg
  set dv : LevelModel E EN →L[ℝ] E := mfderivL (Subtype.val : f ⁻¹' {c} → M) z
  set df : E →L[ℝ] EN := mfderivL f z
  have hv : MDifferentiableAt 𝓘(ℝ, LevelModel E EN) 𝓘(ℝ, E) (Subtype.val : f ⁻¹' {c} → M) z :=
    hemb.contMDiff.mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EN) f z := hf.mdifferentiableAt (by simp)
  -- `f ∘ val` is constant
  have hcomp : df.comp dv = 0 := by
    have hconst : f ∘ (Subtype.val : f ⁻¹' {c} → M) = fun _ => c := funext fun y => y.2
    have h := mfderiv_comp (I := 𝓘(ℝ, LevelModel E EN)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, EN)) z hfd hv
    rw [hconst, mfderiv_const] at h
    exact h.symm
  have hle : LinearMap.range dv.toLinearMap ≤ LinearMap.ker df.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact congrArg (fun L : LevelModel E EN →L[ℝ] EN => L u) hcomp
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hinj : Function.Injective dv := hemb.isImmersion.mfderiv_injective (by simp) z
  rw [LinearMap.finrank_range_of_inj hinj]
  have hr := LinearMap.finrank_range_add_finrank_ker df.toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective df from hreg z z.2), finrank_top] at hr
  have hd := finrank_levelModel_add hf hreg z
  omega

end Embedding

end Lightlike.Geometry.Submanifold
