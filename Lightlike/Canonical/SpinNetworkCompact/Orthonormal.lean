import Lightlike.Canonical.SpinNetworkCompact.Basic

/-!
# Spin networks for a compact group: the orthonormal product coefficients

For an edge-wise choice `a : E → CoeffIdx G` of a class and two indices of its representative, the product
coefficient `φ_a(h) = ∏_e √(dim) · (a e)(h_e)_{ij}` (`phiA`). By Fubini and the orthonormality of the normalised
coefficients on one copy of `G` (`orthonormal_coeffFamily`), these form an orthonormal family of `L²(G^E)`
(`orthonormal_phiA`). The coefficients `phiLp n i j` of `Basic.lean` are `phiA` at `e ↦ ⟨n e, i e, j e⟩`.
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

open Classical in
omit [SecondCountableTopology G] in
/-- Orthogonality of the normalised coefficients on one copy of `G`. -/
lemma phiEdge_inner (a b : CoeffIdx G) :
    ∫ g, phiEdge b.1 b.2.1 b.2.2 g * starRingEnd ℂ (phiEdge a.1 a.2.1 a.2.2 g) ∂μ =
      if a = b then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_coeffFamily μ)) a b
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  have ha := Lp.coeFn_smul (((Real.sqrt (Fintype.card (Quotient.out a.1 : IrrRep G).ι) : ℝ) : ℂ))
    (ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun (Quotient.out a.1) a.2.1 a.2.2))
  have hb := Lp.coeFn_smul (((Real.sqrt (Fintype.card (Quotient.out b.1 : IrrRep G).ι) : ℝ) : ℂ))
    (ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun (Quotient.out b.1) b.2.1 b.2.2))
  filter_upwards [ha, hb,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) (coeffFun (Quotient.out a.1) a.2.1 a.2.2),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) (coeffFun (Quotient.out b.1) b.2.1 b.2.2)]
    with g h1 h2 h3 h4
  simp only [coeffFamily, RCLike.inner_apply]
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4]
  simp [phiEdge, coeff, coeffFun, rep]

variable {E : Type} [Fintype E]

/-- The product coefficient `h ↦ ∏_e √(dim (a e).1) · (a e).1(h_e)_{(a e).2}` of an edge-wise index. -/
def phiA (a : E → CoeffIdx G) (h : E → G) : ℂ :=
  ∏ e, phiEdge (a e).1 (a e).2.1 (a e).2.2 (h e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_phiA (a : E → CoeffIdx G) : Continuous (phiA a) := by
  unfold phiA phiEdge coeff
  exact continuous_finsetProd _ fun e _ =>
    continuous_const.mul (((rep (a e).1).ρ.continuous_mat_apply _ _).comp (continuous_apply e))

/-- The product coefficient of an edge-wise index as an element of `L²(G^E)`. -/
def phiALp (a : E → CoeffIdx G) : Lp ℂ 2 (haarPi μ E) :=
  ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ ⟨phiA a, continuous_phiA a⟩

omit [T2Space G] [μ.IsHaarMeasure] in
lemma phiLp_eq_phiALp (n : E → IrrClass G) (i j : Idx n) :
    phiLp μ n i j = phiALp μ (fun e => ⟨n e, (i e, j e)⟩) := rfl

open Classical in
omit [SecondCountableTopology G] in
/-- **Orthogonality of the product coefficients** (Fubini and Schur orthogonality). -/
theorem phiA_inner (a b : E → CoeffIdx G) :
    ∫ h, phiA b h * starRingEnd ℂ (phiA a h) ∂haarPi μ E = if a = b then 1 else 0 := by
  have e1 : ∀ h : E → G, phiA b h * starRingEnd ℂ (phiA a h) =
      ∏ e, (phiEdge (b e).1 (b e).2.1 (b e).2.2 (h e) *
        starRingEnd ℂ (phiEdge (a e).1 (a e).2.1 (a e).2.2 (h e))) := by
    intro h; simp only [phiA, map_prod, Finset.prod_mul_distrib]
  simp_rw [e1]
  rw [haarPi, integral_fintype_prod_eq_prod
    (f := fun e g => phiEdge (b e).1 (b e).2.1 (b e).2.2 g * starRingEnd ℂ (phiEdge (a e).1 (a e).2.1 (a e).2.2 g))
    (μ := fun _ : E => μ)]
  simp_rw [phiEdge_inner μ]
  rw [Finset.prod_boole]
  simp [funext_iff]

omit [T2Space G] [μ.IsHaarMeasure] in
lemma inner_phiALp (a b : E → CoeffIdx G) :
    inner ℂ (phiALp μ a) (phiALp μ b) = ∫ h, phiA b h * starRingEnd ℂ (phiA a h) ∂haarPi μ E := by
  unfold phiALp
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarPi μ E) (𝕜 := ℂ)
      (⟨phiA a, continuous_phiA a⟩ : C(E → G, ℂ)),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarPi μ E) (𝕜 := ℂ)
      (⟨phiA b, continuous_phiA b⟩ : C(E → G, ℂ))] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply]

/-- **The product coefficients are an orthonormal family of `L²(G^E)`**, indexed by edge-wise Peter–Weyl
indices. -/
theorem orthonormal_phiALp : Orthonormal ℂ (phiALp μ (E := E)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_phiALp, phiA_inner]

end

end Lightlike.Canonical.SpinNetworkCompact
