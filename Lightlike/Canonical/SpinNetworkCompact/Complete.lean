import Lightlike.Canonical.SpinNetworkCompact.Maschke
import Lightlike.HarmonicAnalysis.PeterWeylSeparation

/-!
# Spin networks for a compact group: the product coefficients are a Hilbert basis of `L²(G^E)`

A product `h ↦ ∏_e f_e(h_e)` of combinations of irreducible coefficients is a combination of the product
coefficients `phiA` (`prod_mem_phiASpan`). The span of products of matrix-coefficient combinations is a star
subalgebra of `C(G^E, ℂ)` which separates points (`exists_matrixCoeff_ne`), so it is dense by Stone–Weierstrass
(`dense_prodAlg`); with complete reducibility (`coe_mem_irrSpan_of_mem_matrixCoeffSpan`) the span of the `phiA` is
dense in `C(G^E, ℂ)` and in `L²(G^E)`, and the orthonormal family `phiALp` is a Hilbert basis
(`phiAHilbertBasis`).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable {E : Type} [Fintype E]

/-- The span of the product coefficients `phiA` inside all functions on `G^E`. -/
def phiASpan (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (E : Type) [Fintype E] :
    Submodule ℂ ((E → G) → ℂ) :=
  Submodule.span ℂ (Set.range (phiA (G := G) (E := E)))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma coeff_eq_phiEdge (π : IrrClass G) (i j : (rep π).ι) (g : G) :
    coeff π i j g = (((Real.sqrt (Fintype.card (rep π).ι))⁻¹ : ℝ) : ℂ) * phiEdge π i j g := by
  have hc : (0 : ℝ) < Fintype.card (rep π).ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hs : ((Real.sqrt (Fintype.card (rep π).ι) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  simp only [phiEdge, Complex.ofReal_inv]
  field_simp

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **Multilinear expansion.** A product of combinations of irreducible coefficients, one on each edge, is a
linear combination of the product coefficients `phiA`. -/
lemma prod_mem_phiASpan (f : E → G → ℂ) (hf : ∀ e, f e ∈ irrSpan (G := G)) :
    (fun h : E → G => ∏ e, f e (h e)) ∈ phiASpan G E := by
  classical
  let v : CoeffIdx G → (G → ℂ) := fun a g => coeff a.1 a.2.1 a.2.2 g
  have hset : {f : G → ℂ | ∃ (π : IrrClass G) (i j : (rep π).ι), f = fun g : G => coeff π i j g} =
      Set.range v := by
    ext F
    constructor
    · rintro ⟨π, i, j, rfl⟩
      exact ⟨⟨π, i, j⟩, rfl⟩
    · rintro ⟨⟨π, i, j⟩, rfl⟩
      exact ⟨π, i, j, rfl⟩
  have hf' : ∀ e, ∃ c : CoeffIdx G →₀ ℂ, (c.sum fun a x => x • v a) = f e := by
    intro e
    have := hf e
    unfold irrSpan at this
    rw [hset] at this
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 this
  choose c hc using hf'
  have hfe : ∀ e g, f e g = ∑ a ∈ (c e).support, c e a * v a g := by
    intro e g
    rw [← hc e]
    simp [Finsupp.sum, Finset.sum_apply]
  have key : (fun h : E → G => ∏ e, f e (h e)) =
      ∑ p ∈ Fintype.piFinset fun e => (c e).support,
        (∏ e, (c e (p e) * (((Real.sqrt (Fintype.card (rep (p e).1).ι))⁻¹ : ℝ) : ℂ))) • phiA p := by
    funext h
    simp_rw [hfe]
    rw [Finset.prod_univ_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, phiA]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [v]
    rw [coeff_eq_phiEdge]
    ring
  rw [key]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Products `h ↦ ∏_e g_e (h e)` of matrix-coefficient combinations, one on each edge. -/
def prodSet (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (E : Type) [Fintype E] :
    Set C(E → G, ℂ) :=
  {F | ∃ g : E → C(G, ℂ), (∀ e, g e ∈ matrixCoeffSpan G) ∧ ∀ h, F h = ∏ e, g e (h e)}

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma one_mem_prodSet : (1 : C(E → G, ℂ)) ∈ prodSet G E :=
  ⟨fun _ => 1, fun _ => (matrixCoeffAlgebra G).one_mem, fun h => by simp⟩

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma mul_mem_prodSet {F F' : C(E → G, ℂ)} (hF : F ∈ prodSet G E) (hF' : F' ∈ prodSet G E) :
    F * F' ∈ prodSet G E := by
  obtain ⟨g, hg, hF⟩ := hF
  obtain ⟨k, hk, hF'⟩ := hF'
  refine ⟨fun e => g e * k e, fun e => (matrixCoeffAlgebra G).mul_mem (hg e) (hk e), fun h => ?_⟩
  simp [hF, hF', Finset.prod_mul_distrib]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma star_mem_prodSet {F : C(E → G, ℂ)} (hF : F ∈ prodSet G E) : star F ∈ prodSet G E := by
  obtain ⟨g, hg, hF⟩ := hF
  refine ⟨fun e => star (g e), fun e => (star_mem (show g e ∈ matrixCoeffAlgebra G from hg e) :
      star (g e) ∈ matrixCoeffAlgebra G), fun h => ?_⟩
  simp [hF]

/-- The span of `prodSet` is a star subalgebra of `C(G^E, ℂ)`. -/
def prodAlg (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (E : Type) [Fintype E] :
    StarSubalgebra ℂ C(E → G, ℂ) where
  carrier := Submodule.span ℂ (prodSet G E)
  mul_mem' := by
    intro a b ha hb
    have h1 : a * b ∈ Submodule.span ℂ (prodSet G E) * Submodule.span ℂ (prodSet G E) :=
      Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_prodSet hx hy
  one_mem' := Submodule.subset_span one_mem_prodSet
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun c => by
    have : algebraMap ℂ C(E → G, ℂ) c = c • (1 : C(E → G, ℂ)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span one_mem_prodSet)
  star_mem' := by
    intro a ha
    refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ (prodSet G E))
      ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Submodule.subset_span (star_mem_prodSet hx)
    · simp
    · intro x y _ _ hx hy
      simpa using Submodule.add_mem _ hx hy
    · intro c x _ hx
      simpa using Submodule.smul_mem _ (starRingEnd ℂ c) hx

omit [SecondCountableTopology G] in
lemma prodAlg_separates : (prodAlg G E).SeparatesPoints := by
  classical
  intro h h' hne
  obtain ⟨e, he⟩ := Function.ne_iff.1 hne
  obtain ⟨f, hf, hfe⟩ := exists_matrixCoeff_ne he
  let F : C(E → G, ℂ) := ⟨fun x => f (x e), f.continuous.comp (continuous_apply e)⟩
  have hF : F ∈ prodSet G E := by
    refine ⟨Function.update (fun _ => 1) e f, fun e' => ?_, fun x => ?_⟩
    · by_cases h : e' = e
      · subst h; simpa using hf
      · rw [Function.update_of_ne h]; exact (matrixCoeffAlgebra G).one_mem
    · rw [Finset.prod_eq_single e]
      · simp [F]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ e) h
  exact ⟨F, ⟨F, Submodule.subset_span hF, rfl⟩, hfe⟩

omit [SecondCountableTopology G] in
/-- **Stone–Weierstrass**: the span of products of matrix coefficients is dense in `C(G^E, ℂ)`. -/
theorem dense_prodAlg : Dense (Submodule.span ℂ (prodSet G E) : Set C(E → G, ℂ)) := by
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (prodAlg_separates (G := G) (E := E))
  rw [dense_iff_closure_eq]
  have h2 : closure ((prodAlg G E : StarSubalgebra ℂ C(E → G, ℂ)) : Set C(E → G, ℂ)) = Set.univ := by
    have := congrArg (fun A : StarSubalgebra ℂ C(E → G, ℂ) => (A : Set C(E → G, ℂ))) this
    simpa [StarSubalgebra.topologicalClosure_coe] using this
  exact h2

/-- The span of the product coefficients inside `C(G^E, ℂ)`. -/
def phiASpanC (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (E : Type) [Fintype E] :
    Submodule ℂ C(E → G, ℂ) :=
  Submodule.span ℂ (Set.range fun a : E → CoeffIdx G => (⟨phiA a, continuous_phiA a⟩ : C(E → G, ℂ)))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma mem_phiASpanC_of_mem {F : C(E → G, ℂ)} (hF : (F : (E → G) → ℂ) ∈ phiASpan G E) :
    F ∈ phiASpanC G E := by
  have hmap : phiASpan G E = (phiASpanC G E).map (ContinuousMap.coeFnLinearMap ℂ) := by
    unfold phiASpan phiASpanC
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap] at hF
  obtain ⟨y, hy, hyF⟩ := hF
  have : y = F := DFunLike.coe_injective hyF
  rwa [← this]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma prodSet_subset_phiASpanC : Submodule.span ℂ (prodSet G E) ≤ phiASpanC G E := by
  rw [Submodule.span_le]
  rintro F ⟨g, hg, hF⟩
  apply mem_phiASpanC_of_mem
  have := prod_mem_phiASpan (fun e => (g e : G → ℂ)) fun e =>
    coe_mem_irrSpan_of_mem_matrixCoeffSpan (hg e)
  convert this using 1
  funext h
  exact hF h

omit [SecondCountableTopology G] in
/-- **The product coefficients span a dense subspace of `C(G^E, ℂ)`.** -/
theorem dense_phiASpanC : Dense (phiASpanC G E : Set C(E → G, ℂ)) :=
  dense_prodAlg.mono prodSet_subset_phiASpanC

variable (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [T2Space G] [μ.IsHaarMeasure] in
lemma map_phiASpanC :
    (phiASpanC G E).map (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ).toLinearMap =
      Submodule.span ℂ (Set.range (phiALp μ (E := E))) := by
  unfold phiASpanC
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

omit [μ.IsHaarMeasure] in
/-- The product coefficients span a dense subspace of `L²(G^E)`. -/
theorem dense_span_phiALp :
    Dense (Submodule.span ℂ (Set.range (phiALp μ (E := E))) : Set (Lp ℂ 2 (haarPi μ E))) := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) (μ := haarPi μ E) (by norm_num)
  have := hd.dense_image (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ).continuous dense_phiASpanC
  rw [← map_phiASpanC]
  simpa [Submodule.map_coe] using this

/-- **Peter–Weyl on `G^E`**: the product coefficients `∏_e √(dim) · (a e)(h_e)_{ij}` form a Hilbert basis of
`L²(G^E)`. -/
def phiAHilbertBasis (E : Type) [Fintype E] : HilbertBasis (E → CoeffIdx G) ℂ (Lp ℂ 2 (haarPi μ E)) :=
  HilbertBasis.mk (orthonormal_phiALp μ)
    (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_phiALp μ (E := E))).ge

lemma phiAHilbertBasis_apply (a : E → CoeffIdx G) : phiAHilbertBasis μ E a = phiALp μ a := by
  unfold phiAHilbertBasis
  exact congrFun (HilbertBasis.coe_mk _ _) a

end

end Lightlike.Canonical.SpinNetworkCompact
