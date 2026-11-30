import Mathlib
import Lightlike.Geometry.HeatKernel.ParametrixAtlas
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: atlases of chart parametrices

Non-vacuity of `Lightlike.exists_parametrixAtlas` on the flat torus `(ℝ/ℤ)²` at every order, and of the Riemannian
chart bridge there: the coordinate metric of the flat torus is a Riemannian coordinate metric on every chart target,
and the flat metric is positive on a nonzero vector (`flatMetric_g_self`).
-/

open Set Manifold
noncomputable section
namespace Lightlike.ParametrixAtlasTests

open Lightlike.FlatTorus

example (N : ℕ) : Nonempty (ParametrixAtlas (flatRiemannian 2) N) := exists_parametrixAtlas _ N

example (x₀ : FlatTorus 2) :
    Upstream.GeodesicExpansion.IsRiemMetric ((NondegMetric.ofRiemannian (flatRiemannian 2)).coordMetric x₀)
      (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).target :=
  NondegMetric.ofRiemannian_isRiemMetric _ x₀

example (x : FlatTorus 2) :
    (flatMetric 2).g x ((fun _ => 1 : Fin 2 → ℝ) : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) (fun _ => 1) = 2 := by
  have h := flatMetric_g_self x ((fun _ => 1 : Fin 2 → ℝ) : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x)
  rw [h]; simp

end Lightlike.ParametrixAtlasTests
