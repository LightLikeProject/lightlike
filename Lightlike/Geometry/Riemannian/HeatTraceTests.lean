import Mathlib
import Lightlike.Geometry.Riemannian.HeatTrace
import Lightlike.Geometry.Riemannian.HeatTraceGeneral
import Lightlike.Geometry.FlatTorusRiemannian
import Lightlike.Geometry.HeatKernel.PartialJets

/-!
# Tests: the heat trace expansion of the flat torus

`Lightlike.Riemannian.heatTrace_hasHeatExpansion` on the flat torus `(ℝ/ℤ)²` (`n = 2`). Trust check: the Levi-Civita
scalar curvature of the flat torus vanishes, since the coordinate metric is the identity matrix in every chart
(`Lightlike.FlatTorus.coordMetric_flatMetric`) and the curvature of a constant metric is zero
(`Lightlike.scalarCurvatureAt_coord`). So the theorem gives `a₁ = 0`. For `n = 2`, `a₁` is the coefficient of `t⁰`.
The exact trace of a flat torus has no `t⁰` term either
(`Lightlike.Geometry.HeatTraceExpansion.torusTrace_no_constant_term`), so the two agree.
-/

open Set Manifold MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace Lightlike.Riemannian.HeatTraceTests

open Lightlike.FlatTorus Lightlike.Geometry.HeatTraceExpansion

/-- The Levi-Civita scalar curvature of the flat torus vanishes. -/
theorem scalarCurvatureAt_flat (x : FlatTorus 2) :
    (leviCivita (NondegMetric.ofRiemannian (flatRiemannian 2))).scalarCurvatureAt
      (NondegMetric.ofRiemannian (flatRiemannian 2)) x = 0 := by
  set g := NondegMetric.ofRiemannian (flatRiemannian 2) with hg
  have hLC : (leviCivita g).IsLeviCivita g := ⟨leviCivita_torsion _, leviCivita_compat _⟩
  set κ := extChartAt 𝓘(ℝ, Fin 2 → ℝ) x with hκ
  have hxs : x ∈ κ.source := mem_extChartAt_source x
  have hy : κ x ∈ κ.target := κ.map_source hxs
  have hc := scalarCurvatureAt_coord (leviCivita g) x g hLC hy
  rw [κ.left_inv hxs] at hc
  rw [hc]
  set G := g.coordMetric x with hG
  have hT : IsOpen κ.target := isOpen_extChartAt_target x
  have hG1 : EqOn G (fun _ => 1) κ.target := fun y hy' => by
    rw [hG, hg, ofRiemannian_flatRiemannian]; exact coordMetric_flatMetric x hy'
  -- the Christoffel symbols vanish on the chart target
  have hchr : ∀ k i j, EqOn (christoffel G k i j) (fun _ => 0) κ.target := fun k i j y hy' => by
    have hpd : ∀ a b c, pd a (fun z => G z b c) y = 0 := fun a b c => by
      rw [pd_congr_on hT hy' (fun z hz => by rw [hG1 hz]) a]; simp [pd_const]
    simp [christoffel, hpd]
  have hpdc : ∀ a k i j, pd a (christoffel G k i j) (κ x) = 0 := fun a k i j => by
    rw [pd_congr_on hT hy (hchr k i j) a]; simp [pd_const]
  have hc0 : ∀ k i j, christoffel G k i j (κ x) = 0 := fun k i j => hchr k i j hy
  simp only [scalarCurvature, ricci, riemann, hpdc, hc0, sub_self, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]

example : ∃ (ev : ℕ → ℝ) (a : ℕ → ℝ), ev 0 = 0 ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧ a 1 = 0 ∧
    ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) 2 a K := by
  obtain ⟨ev, -, -, h0, hm, ht, -, -, -, a, -, ha1, -, hK⟩ :=
    heatTrace_hasHeatExpansion (M := FlatTorus 2) (by norm_num) (flatRiemannian 2)
  refine ⟨ev, a, h0, hm, ht, ?_, hK⟩
  rw [ha1]
  simp [scalarCurvatureAt_flat]

/-- **The flat torus has no `t⁰` term in its heat trace.** On the flat torus `(ℝ/ℤ)²` with its flat Riemannian metric
`flatRiemannian 2`, the Laplace–Beltrami operator has an orthonormal eigenbasis of `L²(T², vol_g)` with eigenvalues `ev`,
the heat trace `Σ e^{-t ev k}` converges, and in its small-time expansion `Σ a k t^{k-1}` the coefficient of `t⁰`, `a 1`, is
`0`: the general expansion (`heatTrace_hasHeatExpansion_general`) gives `a 1 = (4π)⁻¹ ∫ R/6`, and the scalar curvature
of the flat torus vanishes (`scalarCurvatureAt_flat`). -/
theorem flatTorus_heatTrace_no_t0 :
    ∃ (ι : Type) (_ : Countable ι) (ev : ι → ℝ)
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure))
      (φ : ι → C(FlatTorus 2, ℂ)),
      (∀ k, (b k : FlatTorus 2 → ℂ) =ᵐ[(NondegMetric.ofRiemannian (flatRiemannian 2)).volumeMeasure] φ k ∧
        ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).re) ∧
        ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x => (φ k x).re) x =
            ev k * (φ k x).re ∧
          (NondegMetric.ofRiemannian (flatRiemannian 2)).laplaceBeltrami (fun x => (φ k x).im) x =
            ev k * (φ k x).im) ∧
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      ∃ a : ℕ → ℝ, a 1 = 0 ∧ ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) 2 a K := by
  obtain ⟨ι, hι, ev, b, φ, hφ, hs, a, -, ha1, hK⟩ :=
    heatTrace_hasHeatExpansion_general (M := FlatTorus 2) (flatRiemannian 2)
  refine ⟨ι, hι, ev, b, φ, hφ, hs, a, ?_, hK⟩
  rw [ha1]
  simp [scalarCurvatureAt_flat]

end Lightlike.Riemannian.HeatTraceTests
