import Mathlib
import Lightlike.Geometry.Riemannian.HeatTrace

/-!
# Compact Riemannian manifolds of dimension zero

A manifold modelled on `ℝ⁰` is discrete: every chart domain is a single point (`chart_source_eq_singleton`). A compact
one is finite, its volume measure is the counting measure (`volumeMeasure_eq_count`), every function on it is smooth
(`contMDiff_dimZero`), and its Laplace–Beltrami operator and its scalar curvature vanish (`laplaceBeltrami_dimZero`,
`scalarCurvatureAt_dimZero`).
-/

open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff ENNReal

noncomputable section

namespace Lightlike.Riemannian

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 0 → ℝ) M]

/-- **A chart domain of a manifold modelled on `ℝ⁰` is a single point.** -/
theorem chart_source_eq_singleton (x : M) : (chartAt (Fin 0 → ℝ) x).source = {x} := by
  ext y
  simp only [mem_singleton_iff]
  constructor
  · intro hy
    exact (chartAt (Fin 0 → ℝ) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
  · rintro rfl
    exact mem_chart_source _ y

instance discreteTopology_dimZero : DiscreteTopology M := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  rw [← chart_source_eq_singleton x]
  exact (chartAt (Fin 0 → ℝ) x).open_source

theorem finite_dimZero [CompactSpace M] : Finite M := finite_of_compact_of_discrete


section measure

variable [IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ M] [SecondCountableTopology M] [T2Space M]
  [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ M] [SecondCountableTopology M] [T2Space M] [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The inverse chart at a point of a manifold modelled on `ℝ⁰` is constant at that point. -/
lemma extChartAt_symm_dimZero (x : M) (y : Fin 0 → ℝ) : (extChartAt 𝓘(ℝ, Fin 0 → ℝ) x).symm y = x := by
  rw [Subsingleton.elim y (extChartAt 𝓘(ℝ, Fin 0 → ℝ) x x)]
  exact extChartAt_to_inv x

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Every atlas piece of a manifold modelled on `ℝ⁰` is its centre. -/
lemma atlasPiece_dimZero (i : AtlasIdx (n := 0) M) : atlasPiece i = {i.1} := by
  unfold atlasPiece
  rw [chart_source_eq_singleton]
  ext y
  constructor
  · exact fun h => h.1
  · intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    refine ⟨rfl, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hmem
    rw [chart_source_eq_singleton, mem_singleton_iff] at hmem
    have : j = i := Subtype.ext hmem.symm
    rw [this] at hj
    exact lt_irrefl _ (Set.mem_ofPred_eq ▸ hj)

/-- **The volume measure of a metric on a compact manifold modelled on `ℝ⁰` is the counting measure.** -/
theorem volumeMeasure_eq_count (g : NondegMetric 𝓘(ℝ, Fin 0 → ℝ) M) : g.volumeMeasure = Measure.count := by
  classical
  have := finite_dimZero (M := M)
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.count_singleton]
  unfold NondegMetric.volumeMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  have hx : x ∈ atlasPts (n := 0) M := by
    have h := atlasPts_cover (n := 0) (M := M)
    have hx' : x ∈ ⋃ y ∈ atlasPts (n := 0) M, (chartAt (Fin 0 → ℝ) y).source := by rw [h]; trivial
    simp only [mem_iUnion, chart_source_eq_singleton, mem_singleton_iff, exists_prop] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hy
  have hterm : ∀ i : AtlasIdx (n := 0) M, Measure.map (extChartAt 𝓘(ℝ, Fin 0 → ℝ) i.1).symm
      (((volume : Measure (Fin 0 → ℝ)).restrict (extChartAt 𝓘(ℝ, Fin 0 → ℝ) i.1 '' atlasPiece i)).withDensity
        fun y => ENNReal.ofReal (NondegMetric.volDensity g i.1 y)) {x} = if i.1 = x then 1 else 0 := by
    intro i
    rw [Measure.map_apply (Subsingleton.measurable) (measurableSet_singleton x)]
    have hpre : (extChartAt 𝓘(ℝ, Fin 0 → ℝ) i.1).symm ⁻¹' {x} = if i.1 = x then univ else ∅ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, extChartAt_symm_dimZero]
      split_ifs with h <;> simp [h]
    have hdens : ∀ y, ENNReal.ofReal (NondegMetric.volDensity g i.1 y) = 1 := fun y => by
      simp [NondegMetric.volDensity, Matrix.det_isEmpty]
    have himg : extChartAt 𝓘(ℝ, Fin 0 → ℝ) i.1 '' atlasPiece i = univ := by
      rw [atlasPiece_dimZero, image_singleton]
      exact (Subsingleton.eq_univ_of_nonempty (singleton_nonempty _))
    rw [hpre]
    split_ifs with h
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, himg, Measure.restrict_univ]
      simp only [hdens, lintegral_const, one_mul]
      simp [MeasureTheory.volume_pi, Measure.pi_empty_univ]
    · simp
  simp only [hterm]
  rw [tsum_eq_single ⟨x, hx⟩ fun j hj => by
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]; exact fun h => hj (Subtype.ext h)]
  simp

end measure

section operators

variable [IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ M] [SecondCountableTopology M] [T2Space M]
  [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

omit [SecondCountableTopology M] [T2Space M] [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **The Laplace–Beltrami operator of a manifold modelled on `ℝ⁰` vanishes.** -/
theorem laplaceBeltrami_dimZero (g : NondegMetric 𝓘(ℝ, Fin 0 → ℝ) M) (f : M → ℝ) (x : M) :
    g.laplaceBeltrami f x = 0 := by
  simp [NondegMetric.laplaceBeltrami, NondegMetric.laplaceCoord]

end operators

/-- Every function on a manifold modelled on `ℝ⁰` is smooth. -/
theorem contMDiff_dimZero (f : M → ℝ) : ContMDiff 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ) ∞ f :=
  contMDiff_of_discreteTopology

/-- **The scalar curvature vanishes on a manifold modelled on `ℝ⁰`** (the trace runs over an empty basis). -/
theorem scalarCurvatureAt_dimZero [IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ M] (cov : Connection 𝓘(ℝ, Fin 0 → ℝ) M)
    (g : NondegMetric 𝓘(ℝ, Fin 0 → ℝ) M) (x : M) : cov.scalarCurvatureAt g x = 0 := by
  unfold Connection.scalarCurvatureAt
  have : IsEmpty (Fin (Module.finrank ℝ (Fin 0 → ℝ))) := by rw [Module.finrank_fin_fun]; infer_instance
  simp

/-! ### The functions supported at a point form a Hilbert basis -/

/-- Equality almost everywhere is equality at every point when every point has positive mass. -/
lemma eq_of_ae_of_singleton {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : ∀ x, μ {x} ≠ 0)
    {f g : X → ℂ} (h : f =ᵐ[μ] g) (x : X) : f x = g x := by
  by_contra hne
  have h0 : μ {y | f y ≠ g y} = 0 := ae_iff.1 h
  exact hμ x (measure_mono_null (fun y hy => by rw [mem_singleton_iff] at hy; subst hy; exact hne) h0)

open Classical in
/-- **The points of a finite space of unit masses give a Hilbert basis of `L²`.** -/
theorem exists_hilbertBasis_points {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) (h1 : ∀ x, μ {x} = 1) :
    ∃ b : HilbertBasis X ℂ (Lp ℂ 2 μ), ∀ x, (b x : X → ℂ) =ᵐ[μ] fun y => if y = x then 1 else 0 := by
  classical
  have hfin : ∀ x, μ {x} ≠ ⊤ := fun x => by simp [h1]
  have hpos : ∀ x, μ {x} ≠ 0 := fun x => by simp [h1]
  let v : X → Lp ℂ 2 μ := fun x => indicatorConstLp 2 (measurableSet_singleton x) (hfin x) (1 : ℂ)
  have hv_ae : ∀ x, (v x : X → ℂ) =ᵐ[μ] fun y => if y = x then 1 else 0 := fun x =>
    indicatorConstLp_coeFn.trans (Eventually.of_forall fun y => by simp [Set.indicator_apply])
  have hinner : ∀ x (f : Lp ℂ 2 μ), inner ℂ (v x) f = f x := fun x f => by
    rw [L2.inner_indicatorConstLp_one, integral_singleton, measureReal_def, h1]
    simp
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [hinner, eq_of_ae_of_singleton hpos (hv_ae y) x]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hz : ∀ x, (f : X → ℂ) x = 0 := fun x => by
      rw [← hinner]
      exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span (Set.mem_range_self x))
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with y hy
    rw [hy, hz y]
    rfl
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun x => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hv_ae x

end Lightlike.Riemannian
