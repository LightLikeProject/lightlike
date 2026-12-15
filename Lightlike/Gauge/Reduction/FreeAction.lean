import Lightlike.Gauge.Reduction.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Lightlike.Geometry.Submanifold.RegularValue

/-!
# Free actions of Lie groups

For a smooth action of a Lie group `G` on a manifold `M`, freeness (`g • x = x → g = 1`) implies infinitesimal
freeness: the generator map `X ↦ X#_x` of the action is injective at every point. The proof uses the integral
curve `γ` through `1` of the left-invariant vector field of `X`: if `X#_x = 0`, then `t ↦ γ(t) • x` has zero
derivative (`d(·•x)_g(dL_g X) = d(g•)_x(X#_x)`), so it is the constant curve at `x` near `0` (uniqueness of
integral curves of the zero field); freeness gives `γ = 1` near `0`, so `X = γ'(0) = 0`.
-/

open scoped Manifold ContDiff
open Manifold Filter Topology

namespace Lightlike.Gauge.Reduction

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace V G]

/-- **Infinitesimal freeness.** For a smooth free action of a Lie group on a manifold (models complete), the
generator map `X ↦ X#_x` is injective at every point. -/
theorem infAction_injective [CompleteSpace E] [CompleteSpace V] [IsManifold 𝓘(ℝ, E) ∞ M]
    [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M]
    (hsmooth : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2))
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) (x : M) :
    Function.Injective (infAction (G := G) (V := V) (E := E) x) := by
  have : LieGroup 𝓘(ℝ, V) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  rw [injective_iff_map_eq_zero]
  intro X hX
  let vf : (g : G) → TangentSpace 𝓘(ℝ, V) g := mulInvariantVectorField (I := 𝓘(ℝ, V)) (G := G) X
  have hvf : ∀ g : G, ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1
      (fun h : G => (⟨h, vf h⟩ : TangentBundle 𝓘(ℝ, V) G)) g := fun g =>
    (contMDiffAt_mulInvariantVectorField (I := 𝓘(ℝ, V)) X).of_le (by simp)
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) (hvf 1)
  -- the orbit map and the translations
  let orb : G → M := fun h => h • x
  have horb : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ orb := hsmooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hL : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : M => g • y) := fun g =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  -- `dorb_g (dL_g X) = d(g•)_x (X#_x) = 0`
  have key : ∀ g : G, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) orb g (vf g) = 0 := by
    intro g
    have hcomp : orb ∘ (fun h => g * h) = (fun y : M => g • y) ∘ orb := by
      funext h; simp [orb, mul_smul]
    have h1 := mfderiv_comp_apply_of_eq (1 : G) (y := g) (horb.mdifferentiable (by simp) g)
      ((contMDiff_mul_left (I := 𝓘(ℝ, V)) (n := ∞) (a := g)).mdifferentiable (by simp) 1) (mul_one g) X
    have h2 := mfderiv_comp_apply_of_eq (1 : G) (y := x) ((hL g).mdifferentiable (by simp) x)
      (horb.mdifferentiable (by simp) 1) (one_smul G x) X
    rw [hcomp] at h1
    have h3 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) orb 1 X = 0 := hX
    show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) orb g (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun h => g * h) 1 X) = 0
    rw [← h1, h2, h3]
    exact ContinuousLinearMap.map_zero _
  -- `orb ∘ γ` is an integral curve of the zero field near `0`, as is the constant curve at `x`
  let z : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun _ => 0
  have hz : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun y : M => (⟨y, z y⟩ : TangentBundle 𝓘(ℝ, E) M)) x :=
    (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (n := 1) (IB := 𝓘(ℝ, E)) (F := E)
      (E := (TangentSpace 𝓘(ℝ, E) : M → Type))).contMDiffAt
  have hc : IsMIntegralCurveAt (orb ∘ γ) z 0 := by
    filter_upwards [hγ] with t ht
    have h := (horb.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t ht
    have e : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) orb (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (vf (γ t))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (z ((orb ∘ γ) t)) :=
      ContinuousLinearMap.ext_ring (by simp [z, key])
    erw [e] at h
    exact h
  have hk : IsMIntegralCurveAt (fun _ : ℝ => x) z 0 :=
    Eventually.of_forall fun t => by
      have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x t
      have e : (0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) x) = (1 : ℝ →L[ℝ] ℝ).smulRight (z x) :=
        ContinuousLinearMap.ext_ring (by simp [z])
      erw [e] at h
      exact h
  have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    (by simpa [orb, hγ0] using hz) hc hk (by simp [orb, hγ0])
  -- freeness: `γ = 1` near `0`
  have hγ1 : γ =ᶠ[𝓝 0] fun _ => (1 : G) := heq.mono fun t ht => hfree _ _ ht
  have hd0 := hγ.self_of_nhds
  have hd1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ 0 0 :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) (1 : G) 0).congr_of_eventuallyEq hγ1
  have h01 := hd0.mfderiv.symm.trans hd1.mfderiv
  have hv1 : (vf (γ 0) : V) = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] V => L 1) h01
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (vf (γ 0) : V)) 1 = (0 : ℝ →L[ℝ] V) 1 at h
    rw [ContinuousLinearMap.smulRight_apply, zero_apply,
      one_apply_eq_self, one_smul] at h
    exact h
  rw [hγ0] at hv1
  -- `vf 1 = X`
  have hid : (fun h : G => (1 : G) * h) = id := funext fun h => one_mul h
  have : vf 1 = X := by
    show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun h : G => (1 : G) * h) 1 X = X
    rw [hid, mfderiv_id]
    rfl
  rw [← this]
  exact hv1

/-- The slice map in charts at `p`, for a subspace `K` of the model: `(v, k) ↦ φ_p(ψ⁻¹(v) • φ_p⁻¹(φ_p(p) + k))`,
with `φ_p` the chart of `M` at `p` and `ψ` the chart of `G` at `1`. -/
def sliceMap [MulAction G M] (p : M) (K : Submodule ℝ E) (vk : V × K) : E :=
  extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, V) (1 : G)).symm vk.1 •
    (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + vk.2))

/-- The open set where the slice map is a composite of charts and the action. -/
def sliceDom [MulAction G M] (p : M) (K : Submodule ℝ E) : Set (V × K) :=
  {vk | vk.1 ∈ (extChartAt 𝓘(ℝ, V) (1 : G)).target ∧
      extChartAt 𝓘(ℝ, E) p p + (vk.2 : E) ∈ (extChartAt 𝓘(ℝ, E) p).target} ∩
    (fun vk : V × K => (extChartAt 𝓘(ℝ, V) (1 : G)).symm vk.1 •
      (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + vk.2)) ⁻¹' (chartAt E p).source

/-- **The slice chart.** For a smooth free action of a Lie group on a manifold (finite-dimensional models) and a
point `p`, there is a complement `K` of the image of the generator map at `p`, of dimension `dim M - dim G`, such
that the slice map `(v, k) ↦ φ_p(ψ⁻¹(v) • φ_p⁻¹(φ_p(p) + k))` restricts near `(ψ(1), 0)` to a chart with smooth
inverse. Its derivative there is `(X, k) ↦ X#_p + k`, injective by infinitesimal freeness. -/
theorem exists_sliceChart [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, E) ∞ M]
    [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M]
    (hsmooth : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2))
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) (p : M) :
    ∃ (K : Submodule ℝ E) (φ : OpenPartialHomeomorph (V × K) E),
      Module.finrank ℝ V + Module.finrank ℝ K = Module.finrank ℝ E ∧
      (extChartAt 𝓘(ℝ, V) (1 : G) 1, 0) ∈ φ.source ∧ φ.source ⊆ sliceDom (V := V) (G := G) p K ∧
      (∀ vk ∈ φ.source, φ vk = sliceMap (V := V) (G := G) p K vk) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hA : Function.Injective (infAction (G := G) (V := V) (E := E) p) := infAction_injective hsmooth hfree p
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl
    (LinearMap.range (infAction (G := G) (V := V) (E := E) p : V →ₗ[ℝ] E))
  have hdim : Module.finrank ℝ V + Module.finrank ℝ K = Module.finrank ℝ E := by
    rw [← Submodule.finrank_add_eq_of_isCompl hK, LinearMap.finrank_range_of_inj hA]
  -- smoothness of the slice map on its domain
  have hW : IsOpen {vk : V × K | vk.1 ∈ (extChartAt 𝓘(ℝ, V) (1 : G)).target ∧
      extChartAt 𝓘(ℝ, E) p p + (vk.2 : E) ∈ (extChartAt 𝓘(ℝ, E) p).target} :=
    ((isOpen_extChartAt_target (1 : G)).preimage continuous_fst).inter
      ((isOpen_extChartAt_target p).preimage (continuous_const.add (continuous_subtype_val.comp continuous_snd)))
  have hin : ContMDiffOn 𝓘(ℝ, V × K) 𝓘(ℝ, E) ∞
      (fun vk : V × K => (extChartAt 𝓘(ℝ, V) (1 : G)).symm vk.1 •
        (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + vk.2))
      {vk : V × K | vk.1 ∈ (extChartAt 𝓘(ℝ, V) (1 : G)).target ∧
        extChartAt 𝓘(ℝ, E) p p + (vk.2 : E) ∈ (extChartAt 𝓘(ℝ, E) p).target} := by
    have h1 : ContMDiffOn 𝓘(ℝ, V × K) 𝓘(ℝ, V) ∞ (fun vk : V × K => (extChartAt 𝓘(ℝ, V) (1 : G)).symm vk.1)
        {vk : V × K | vk.1 ∈ (extChartAt 𝓘(ℝ, V) (1 : G)).target ∧
          extChartAt 𝓘(ℝ, E) p p + (vk.2 : E) ∈ (extChartAt 𝓘(ℝ, E) p).target} :=
      (contMDiffOn_extChartAt_symm (1 : G)).comp contDiff_fst.contMDiff.contMDiffOn fun vk h => h.1
    have h2 : ContMDiffOn 𝓘(ℝ, V × K) 𝓘(ℝ, E) ∞
        (fun vk : V × K => (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + vk.2))
        {vk : V × K | vk.1 ∈ (extChartAt 𝓘(ℝ, V) (1 : G)).target ∧
          extChartAt 𝓘(ℝ, E) p p + (vk.2 : E) ∈ (extChartAt 𝓘(ℝ, E) p).target} :=
      (contMDiffOn_extChartAt_symm p).comp
        (contDiff_const.add (K.subtypeL.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn fun vk h => h.2
    exact hsmooth.comp_contMDiffOn (h1.prodMk h2)
  have hU : IsOpen (sliceDom (V := V) (G := G) p K) :=
    hin.continuousOn.isOpen_inter_preimage hW (chartAt E p).open_source
  have hΦ : ContDiffOn ℝ ∞ (sliceMap (V := V) (G := G) p K) (sliceDom (V := V) (G := G) p K) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_extChartAt (x := p)).comp (hin.mono Set.inter_subset_left) fun vk h => h.2
  -- the base point
  have hψ1 : (extChartAt 𝓘(ℝ, V) (1 : G)).symm (extChartAt 𝓘(ℝ, V) (1 : G) 1) = 1 := extChartAt_to_inv _
  have hφp : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p) = p := extChartAt_to_inv _
  have ha : ((extChartAt 𝓘(ℝ, V) (1 : G) 1, 0) : V × K) ∈ sliceDom (V := V) (G := G) p K := by
    refine ⟨⟨mem_extChartAt_target _, by simp⟩, ?_⟩
    simp only [Set.mem_preimage, ZeroMemClass.coe_zero, add_zero, hψ1, hφp, one_smul]
    exact mem_chart_source E p
  -- the derivative at the base point
  set c := extChartAt 𝓘(ℝ, V) (1 : G) 1 with hc
  have hD : HasFDerivAt (sliceMap (V := V) (G := G) p K) (fderiv ℝ (sliceMap (V := V) (G := G) p K) (c, 0)) (c, 0) :=
    ((hΦ.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (sliceMap (V := V) (G := G) p K) (c, 0)
  -- along `V`: `D (w, 0) = w#_p`
  let orb : G → M := fun g => g • p
  have horb : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ orb := hsmooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hψs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) (1 : G)).symm c :=
    ((contMDiffOn_extChartAt_symm (n := ∞) (1 : G)).contMDiffAt
      ((isOpen_extChartAt_target (1 : G)).mem_nhds (mem_extChartAt_target _))).mdifferentiableAt (by simp)
  have hψid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) (1 : G)).symm c = ContinuousLinearMap.id ℝ V := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, V)) (x := (1 : G))
    rwa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  have hos : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (orb ∘ (extChartAt 𝓘(ℝ, V) (1 : G)).symm) c :=
    (horb.mdifferentiable (by simp) _).comp c hψs
  have hpt : (orb ∘ (extChartAt 𝓘(ℝ, V) (1 : G)).symm) c = p := by
    show (extChartAt 𝓘(ℝ, V) (1 : G)).symm c • p = p
    rw [hψ1, one_smul]
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p)
      ((orb ∘ (extChartAt 𝓘(ℝ, V) (1 : G)).symm) c) := by
    rw [hpt]; exact mdifferentiableAt_extChartAt (mem_chart_source E p)
  have hg1 : (fun v : V => sliceMap (V := V) (G := G) p K (v, 0)) =
      extChartAt 𝓘(ℝ, E) p ∘ orb ∘ (extChartAt 𝓘(ℝ, V) (1 : G)).symm := by
    funext v
    simp only [sliceMap, ZeroMemClass.coe_zero, add_zero, hφp, Function.comp_apply, orb]
  have hm1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p ∘ orb ∘ (extChartAt 𝓘(ℝ, V) (1 : G)).symm) c =
      infAction (G := G) (V := V) (E := E) p := by
    ext1 w
    rw [mfderiv_comp_apply_of_eq c (mdifferentiableAt_extChartAt (mem_chart_source E p)) hos hpt,
      mfderiv_comp_apply_of_eq c (horb.mdifferentiable (by simp) 1) hψs hψ1, hψid,
      mfderiv_extChartAt_self]
    rfl
  have hd1 : HasFDerivAt (fun v : V => sliceMap (V := V) (G := G) p K (v, 0)) (infAction (G := G) (V := V) (E := E) p) c := by
    rw [hg1]
    have h := (hφd.comp c hos).hasMFDerivAt
    rw [hm1] at h
    exact h.hasFDerivAt
  have hD1 : ∀ w : V, D (w, 0) = infAction (G := G) (V := V) (E := E) p w := by
    have h := hD.comp c ((hasFDerivAt_id (𝕜 := ℝ) c).prodMk (hasFDerivAt_const (0 : K) c))
    have := h.unique hd1
    intro w
    exact congrArg (fun L : V →L[ℝ] E => L w) this
  -- along `K`: `D (0, k) = k`
  have hd2 : HasFDerivAt (fun k : K => sliceMap (V := V) (G := G) p K (c, k)) K.subtypeL 0 := by
    have hlin : HasFDerivAt (fun k : K => extChartAt 𝓘(ℝ, E) p p + (k : E)) K.subtypeL 0 :=
      K.subtypeL.hasFDerivAt.const_add _
    refine hlin.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ k : K in nhds 0, extChartAt 𝓘(ℝ, E) p p + (k : E) ∈ (extChartAt 𝓘(ℝ, E) p).target := by
      have hc0 : Continuous fun k : K => extChartAt 𝓘(ℝ, E) p p + (k : E) :=
        continuous_const.add continuous_subtype_val
      have := hc0.tendsto 0
      simp only [ZeroMemClass.coe_zero, add_zero] at this
      exact this.eventually ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
    filter_upwards [hev] with k hk
    simp only [sliceMap, hψ1, one_smul]
    exact (extChartAt 𝓘(ℝ, E) p).right_inv hk
  have hD2 : ∀ k : K, D (0, k) = k := by
    have h := hD.comp (0 : K) ((hasFDerivAt_const c (0 : K)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : K)))
    have := h.unique hd2
    intro k
    exact congrArg (fun L : K →L[ℝ] E => L k) this
  -- injectivity
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, k⟩ h0
    have hsplit : D (w, k) = infAction (G := G) (V := V) (E := E) p w + k := by
      rw [show ((w, k) : V × K) = (w, 0) + (0, k) by simp, map_add, hD1, hD2]
    rw [hsplit] at h0
    have hmem : (k : E) ∈ LinearMap.range (infAction (G := G) (V := V) (E := E) p : V →ₗ[ℝ] E) ⊓ K := by
      refine ⟨⟨-w, ?_⟩, k.2⟩
      simp only [ContinuousLinearMap.coe_coe, map_neg]
      exact neg_eq_of_add_eq_zero_left h0 |>.symm ▸ by abel
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hmem
    have hk0 : k = 0 := Subtype.ext hmem
    subst hk0
    simp only [ZeroMemClass.coe_zero, add_zero] at h0
    have hw0 : w = 0 := hA (by rw [h0, map_zero])
    simp [hw0]
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := Lightlike.Geometry.Submanifold.exists_localDiffeo_of_injective hU hΦ ha hinj
    (by rw [Module.finrank_prod, hdim])
  exact ⟨K, φ, hdim, h1, h2, h3, h4, h5⟩

end

end Lightlike.Gauge.Reduction
