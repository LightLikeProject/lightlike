import Lightlike.HarmonicAnalysis.PeterWeylIsotypic

/-!
# The Peter–Weyl theorem for an arbitrary Haar measure

`peterWeyl_isHilbertSum` (in `PeterWeylIsotypic`) is stated for a Haar probability measure. A Haar measure `μ`
on a compact group is a positive finite multiple `μ = c • ν` of a Haar probability measure `ν`
(`c = μ(G)`), and for continuous functions the `L²(μ)`-inner product is `c` times the `L²(ν)`-inner product.
Hence the normalised coefficients `√(dim π) · π_{ij}` are still pairwise orthogonal in `L²(μ)` for inequivalent
`π` (`isOrtho_isotypic_haar`), their span is still dense (`dense_span_coeffFamily`), and
`peterWeyl_isHilbertSum_anyHaar`: `L²(G, μ)` is the Hilbert sum of the isotypic components for **any** Haar
measure `μ`. The same holds for the matrix form: the isotypic component of `π` is the image of
End(V_π) under `endIsotypicEquiv`, with norms given by `norm_matrixIsotypicEquiv` and the Hilbert sum of the
Hilbert–Schmidt matrices `peterWeyl_isHilbertSum_end` (all in `PeterWeylIsotypic`, the normalised case).
-/

open MeasureTheory

namespace Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] in
/-- A Haar measure on a compact group is a positive finite multiple `c • ν` of a Haar probability measure `ν`
(`c = μ(G)`, `ν = μ(G)⁻¹ • μ`). -/
lemma exists_haar_eq_smul_probability :
    ∃ (ν : Measure G), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν ∧
      ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν := by
  have h0 : μ Set.univ ≠ 0 := (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
  have htop : μ Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  refine ⟨(μ Set.univ)⁻¹ • μ,
    Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h0),
    ⟨by simp⟩, μ Set.univ, h0, htop, ?_⟩
  rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

/-- If `μ = c • ν`, the `L²(μ)` inner product of two normalised coefficients is `c` times their `L²(ν)` inner
product (the integral of the continuous integrand scales by `c`). -/
lemma inner_coeffFamily_of_eq_smul (ν : Measure G) [ν.IsHaarMeasure] (c : ENNReal) (hμ : μ = c • ν)
    (a b : CoeffIdx G) :
    inner ℂ (coeffFamily μ a) (coeffFamily μ b) =
      (c.toReal : ℂ) * inner ℂ (coeffFamily ν a) (coeffFamily ν b) := by
  simp only [coeffFamily, inner_smul_left, inner_smul_right, inner_toLp_toLp]
  have h : ∀ f : G → ℂ, ∫ x, f x ∂μ = (c.toReal : ℂ) * ∫ x, f x ∂ν := fun f => by
    rw [hμ, integral_smul_measure, Complex.real_smul]
  rw [h]
  ring

/-- If `μ = c • ν`, then `‖[F]_μ‖² = c · ‖[F]_ν‖²` for a continuous function `F`. -/
lemma norm_toLp_sq_of_eq_smul (ν : Measure G) [ν.IsHaarMeasure] (c : ENNReal) (hμ : μ = c • ν)
    (F : C(G, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ F‖ ^ 2 = c.toReal * ‖ContinuousMap.toLp (E := ℂ) 2 ν ℂ F‖ ^ 2 := by
  have h1 := inner_toLp_toLp μ F F
  have h2 := inner_toLp_toLp ν F F
  rw [inner_self_eq_norm_sq_to_K] at h1 h2
  have h : ∫ x, F x * starRingEnd ℂ (F x) ∂μ =
      (c.toReal : ℂ) * ∫ x, F x * starRingEnd ℂ (F x) ∂ν := by
    rw [hμ, integral_smul_measure, Complex.real_smul]
  rw [h, ← h2] at h1
  have h3 : ((‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ F‖ ^ 2 : ℝ) : ℂ) =
      ((c.toReal * ‖ContinuousMap.toLp (E := ℂ) 2 ν ℂ F‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h1
  exact Complex.ofReal_injective h3

/-- **Different isotypic components are orthogonal, for any Haar measure.** -/
theorem isOrtho_isotypic_haar {π π' : IrrClass G} (h : π ≠ π') : isotypic μ π ⟂ isotypic μ π' := by
  rw [isotypic, isotypic, Submodule.isOrtho_span]
  rintro _ ⟨ij, rfl⟩ _ ⟨kl, rfl⟩
  obtain ⟨ν, hν, hp, c, -, -, hμ⟩ := exists_haar_eq_smul_probability μ
  have h0 : inner ℂ (coeffFamily ν ⟨π, ij⟩) (coeffFamily ν ⟨π', kl⟩) = 0 :=
    (orthonormal_coeffFamily ν).2 fun hab => h (congrArg Sigma.fst hab)
  rw [inner_coeffFamily_of_eq_smul μ ν c hμ, h0, mul_zero]

/-- The normalised coefficient `√(dim π) · π_{ij}` as a continuous function on `G`. -/
def coeffCont (a : CoeffIdx G) : C(G, ℂ) :=
  ((Real.sqrt (Fintype.card (Quotient.out a.1 : IrrRep G).ι) : ℝ) : ℂ) •
    coeffFun (Quotient.out a.1) a.2.1 a.2.2

omit [T2Space G] in
/-- The `L²(ν)` class of `coeffCont a` is `coeffFamily ν a`. -/
lemma coeffFamily_eq_toLp (ν : Measure G) [ν.IsHaarMeasure] (a : CoeffIdx G) :
    coeffFamily ν a = ContinuousMap.toLp (E := ℂ) 2 ν ℂ (coeffCont a) := by
  unfold coeffFamily coeffCont
  rw [map_smul]

omit [T2Space G] in
/-- The span of the normalised coefficients in `L²(ν)` is the image of the span of the continuous functions
`coeffCont a` under `F ↦ [F]_ν`. -/
lemma span_coeffFamily_eq_map (ν : Measure G) [ν.IsHaarMeasure] :
    Submodule.span ℂ (Set.range (coeffFamily ν)) =
      (Submodule.span ℂ (Set.range (coeffCont (G := G)))).map
        (ContinuousMap.toLp (E := ℂ) 2 ν ℂ).toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2

/-- For a Haar probability measure `ν`, every continuous function is within `ε` in `L²(ν)` of a finite linear
combination of the continuous normalised coefficients. -/
lemma exists_mem_span_coeffCont_norm_lt (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (F : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ Submodule.span ℂ (Set.range (coeffCont (G := G))),
      ‖ContinuousMap.toLp (E := ℂ) 2 ν ℂ (F - Q)‖ < ε := by
  obtain ⟨b, hb⟩ := peterWeyl_hilbertBasis ν
  have hdν : (Submodule.span ℂ (Set.range (coeffFamily ν))).topologicalClosure = ⊤ := by
    have h1 := b.dense_span
    have h2 : (b : CoeffIdx G → Lp ℂ 2 ν) = coeffFamily ν := funext hb
    rw [h2] at h1
    exact h1
  have hF : ContinuousMap.toLp (E := ℂ) 2 ν ℂ F ∈
      closure ((Submodule.span ℂ (Set.range (coeffFamily ν)) : Submodule ℂ (Lp ℂ 2 ν)) :
        Set (Lp ℂ 2 ν)) := by
    rw [← Submodule.topologicalClosure_coe, hdν]
    trivial
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hF ε hε
  rw [SetLike.mem_coe, span_coeffFamily_eq_map ν, Submodule.mem_map] at hy
  obtain ⟨Q, hQ, rfl⟩ := hy
  refine ⟨Q, hQ, ?_⟩
  rw [dist_eq_norm] at hd
  simpa [map_sub] using hd

/-- **Density of the normalised coefficients, for any Haar measure.** Their span is dense in `L²(G, μ)`. -/
theorem dense_span_coeffFamily :
    (Submodule.span ℂ (Set.range (coeffFamily μ))).topologicalClosure = ⊤ := by
  obtain ⟨ν, hν, hp, c, hc0, hct, hμ⟩ := exists_haar_eq_smul_probability μ
  have hs : 0 < Real.sqrt c.toReal := Real.sqrt_pos.2 (ENNReal.toReal_pos hc0 hct)
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) (μ := μ) (by norm_num)
  have hrange : Set.range (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) ⊆
      closure ((Submodule.span ℂ (Set.range (coeffFamily μ)) : Submodule ℂ (Lp ℂ 2 μ)) :
        Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨F, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨Q, hQ, hlt⟩ := exists_mem_span_coeffCont_norm_lt ν F (div_pos hε hs)
    refine ⟨ContinuousMap.toLp (E := ℂ) 2 μ ℂ Q, ?_, ?_⟩
    · rw [SetLike.mem_coe, span_coeffFamily_eq_map μ]
      exact ⟨Q, hQ, rfl⟩
    · rw [dist_eq_norm, ← map_sub]
      have hsq := norm_toLp_sq_of_eq_smul μ ν c hμ (F - Q)
      have hn : ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ (F - Q)‖ =
          Real.sqrt c.toReal * ‖ContinuousMap.toLp (E := ℂ) 2 ν ℂ (F - Q)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp (E := ℂ) 2 μ ℂ (F - Q))), hsq,
          Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)]
      rw [hn]
      calc Real.sqrt c.toReal * ‖ContinuousMap.toLp (E := ℂ) 2 ν ℂ (F - Q)‖
          < Real.sqrt c.toReal * (ε / Real.sqrt c.toReal) := mul_lt_mul_of_pos_left hlt hs
        _ = ε := mul_div_cancel₀ _ hs.ne'
  have hdense : Dense ((Submodule.span ℂ (Set.range (coeffFamily μ)) : Submodule ℂ (Lp ℂ 2 μ)) :
      Set (Lp ℂ 2 μ)) := fun x => closure_minimal hrange isClosed_closure (hd x)
  exact Submodule.dense_iff_topologicalClosure_eq_top.1 hdense

/-- **Peter–Weyl theorem (Hilbert sum form), for any Haar measure.** `L²(G, μ)` is the Hilbert sum of the
isotypic components of the classes of irreducible unitary representations of the compact group `G`, for every
Haar measure `μ` (not only the probability measure). -/
theorem peterWeyl_isHilbertSum_anyHaar :
    IsHilbertSum ℂ (fun π : IrrClass G => isotypic μ π) fun π => (isotypic μ π).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _
    (OrthogonalFamily.of_pairwise fun π π' h => isOrtho_isotypic_haar μ h) ?_
  have hle : Submodule.span ℂ (Set.range (coeffFamily μ)) ≤ ⨆ π : IrrClass G, isotypic μ π := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact (le_iSup (fun π : IrrClass G => isotypic μ π) a.1) (coeffFamily_mem_isotypic μ a)
  rw [← dense_span_coeffFamily μ]
  exact Submodule.topologicalClosure_mono hle

end

end Lightlike.HarmonicAnalysis
