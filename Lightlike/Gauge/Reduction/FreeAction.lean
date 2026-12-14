import Lightlike.Gauge.Reduction.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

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

end

end Lightlike.Gauge.Reduction
