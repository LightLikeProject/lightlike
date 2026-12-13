import Lightlike.HarmonicAnalysis.PeterWeylHilbert

/-!
# The Peter–Weyl theorem: `L²(G)` is the Hilbert sum of the isotypic components

For a class `π` of irreducible continuous unitary matrix representations of a compact group `G`, the
**isotypic component** `isotypic μ π ⊆ L²(G, μ)` is the span of the matrix coefficients of the representative
of `π` (`isotypic`); it is the span of the coefficients of any representation in the class
(`isotypic_eq_span_of_mem`), and has dimension `(dim π)²` (`finrank_isotypic`), the dimension of `End(V_π)`.

`peterWeyl_isHilbertSum`: `L²(G, μ)` is the Hilbert sum of the isotypic components.

The isotypic component of `π` is `End(V_π)`: for the representative `ρ` on `V_π = ℂ^ι`, the map
`A ↦ [g ↦ tr(A ∘ ρ(g))]` is a linear isomorphism `End(V_π) ≃ₗ[ℂ] isotypic μ π`
(`endIsotypicEquiv`; `matrixIsotypicEquiv` for `ι × ι` matrices), with the norm formula
`‖[tr(A ρ(·))]‖ = ‖A‖_HS / √(dim π)` (`norm_matrixIsotypicEquiv`). Injectivity is Schur orthogonality
(orthonormality of `√(dim π) · ρ_{ij}`), surjectivity is the equality of the dimensions `(dim π)²`.
`peterWeyl_isHilbertSum_end`: `L²(G, μ)` is the Hilbert sum over the classes `π` of the Hilbert–Schmidt matrices
`End(V_π)` embedded by `T ↦ √(dim π) · [tr(T ρ(·))]`.

## References

* T. Tao, *The Peter–Weyl theorem, and non-abelian Fourier analysis on compact groups* (blog post,
  23 January 2011), §1, Proposition 7 (`L²(G) = ⊕_ξ L²(G)_ξ`) and Proposition 8
  (`dim(V_ξ)^{1/2} ι_ξ : HS(V_ξ) → L²(G)_ξ` is unitary).
-/

open MeasureTheory

namespace Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The **isotypic component** of a class `π` of irreducible representations: the span in `L²(G, μ)` of the
(normalised) matrix coefficients of the representative of `π`. -/
def isotypic (π : IrrClass G) : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.span ℂ (Set.range fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
    coeffFamily μ ⟨π, ij⟩)

instance (π : IrrClass G) : FiniteDimensional ℂ (isotypic μ π) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Each normalised matrix coefficient lies in the isotypic component of its class. -/
lemma coeffFamily_mem_isotypic (a : CoeffIdx G) : coeffFamily μ a ∈ isotypic μ a.1 :=
  Submodule.subset_span ⟨a.2, rfl⟩

/-- `√(dim ρ) ≠ 0`. -/
lemma sqrt_card_ne_zero (ρ : IrrRep G) : ((Real.sqrt (Fintype.card ρ.ι) : ℝ) : ℂ) ≠ 0 := by
  haveI := ρ.irr.1
  have h : (0 : ℝ) < Fintype.card ρ.ι := by exact_mod_cast Fintype.card_pos
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

/-- The class of a coefficient of the representative lies in the isotypic component. -/
lemma toLp_coeffFun_out_mem_isotypic (π : IrrClass G)
    (i j : (Quotient.out π : IrrRep G).ι) :
    ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun (Quotient.out π) i j) ∈ isotypic μ π := by
  have h := (isotypic μ π).smul_mem ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ)⁻¹
    (coeffFamily_mem_isotypic μ ⟨π, (i, j)⟩)
  have e : ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ)⁻¹ •
      coeffFamily μ ⟨π, (i, j)⟩ =
      ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun (Quotient.out π) i j) := by
    show ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ)⁻¹ •
      (((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ) • _) = _
    rw [smul_smul, inv_mul_cancel₀ (sqrt_card_ne_zero (Quotient.out π)), one_smul]
  rwa [e] at h

/-- The isotypic component does not depend on the representative: the coefficients of any irreducible
representation in the class `π` span it. -/
theorem isotypic_eq_span_of_mem (ρ : IrrRep G) :
    isotypic μ (Quotient.mk (irrSetoid G) ρ) = Submodule.span ℂ
      (Set.range fun ij : ρ.ι × ρ.ι => ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun ρ ij.1 ij.2)) := by
  set π : IrrClass G := Quotient.mk (irrSetoid G) ρ with hπ
  have heq : UnitaryMatrixRep.Equivalent (Quotient.out π : IrrRep G).ρ ρ.ρ :=
    Quotient.exact (Quotient.out_eq π)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨c, hc⟩ := UnitaryMatrixRep.entry_eq_sum_of_equivalent heq.symm i j
    have hfun : coeffFun (Quotient.out π : IrrRep G) i j = ∑ a, ∑ b, c a b • coeffFun ρ a b := by
      ext g
      simp only [coeffFun, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      exact hc g
    show coeffFamily μ ⟨π, (i, j)⟩ ∈ _
    simp only [coeffFamily]
    rw [hfun]
    simp only [map_sum, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
  · rintro _ ⟨⟨k, l⟩, rfl⟩
    obtain ⟨c, hc⟩ := UnitaryMatrixRep.entry_eq_sum_of_equivalent heq k l
    have hfun : coeffFun ρ k l = ∑ a, ∑ b, c a b • coeffFun (Quotient.out π : IrrRep G) a b := by
      ext g
      simp only [coeffFun, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      exact hc g
    show ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun ρ k l) ∈ isotypic μ π
    rw [hfun]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    exact Submodule.smul_mem _ _ (toLp_coeffFun_out_mem_isotypic μ π a b)

variable [IsProbabilityMeasure μ]

/-- The isotypic component of `π` has dimension `(dim π)²`, the dimension of `End(V_π)`. -/
theorem finrank_isotypic (π : IrrClass G) :
    Module.finrank ℂ (isotypic μ π) = Fintype.card (Quotient.out π : IrrRep G).ι ^ 2 := by
  have hli : LinearIndependent ℂ
      (fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι => coeffFamily μ ⟨π, ij⟩) :=
    ((orthonormal_coeffFamily μ).comp _ fun a b h => by
      simpa using h).linearIndependent
  rw [isotypic, finrank_span_eq_card hli, Fintype.card_prod, sq]

/-- Different isotypic components are orthogonal. -/
theorem isOrtho_isotypic {π π' : IrrClass G} (h : π ≠ π') : isotypic μ π ⟂ isotypic μ π' := by
  rw [isotypic, isotypic, Submodule.isOrtho_span]
  rintro _ ⟨ij, rfl⟩ _ ⟨kl, rfl⟩
  exact (orthonormal_coeffFamily μ).2 fun hab => h (congrArg Sigma.fst hab)

/-- **Peter–Weyl theorem (Hilbert sum form).** `L²(G, μ)` is the Hilbert sum of the isotypic components of the
classes of irreducible unitary representations of the compact group `G`. -/
theorem peterWeyl_isHilbertSum :
    IsHilbertSum ℂ (fun π : IrrClass G => isotypic μ π) fun π => (isotypic μ π).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ (OrthogonalFamily.of_pairwise fun π π' h => isOrtho_isotypic μ h) ?_
  obtain ⟨b, hb⟩ := peterWeyl_hilbertBasis μ
  have hle : Submodule.span ℂ (Set.range (coeffFamily μ)) ≤ ⨆ π : IrrClass G, isotypic μ π := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact (le_iSup (fun π : IrrClass G => isotypic μ π) a.1) (coeffFamily_mem_isotypic μ a)
  have hdense : (Submodule.span ℂ (Set.range (coeffFamily μ))).topologicalClosure = ⊤ := by
    have h1 := b.dense_span
    have h2 : (b : CoeffIdx G → Lp ℂ 2 μ) = coeffFamily μ := funext hb
    rw [h2] at h1
    exact h1
  rw [← hdense]
  exact Submodule.topologicalClosure_mono hle

/-- The continuous function `g ↦ tr(A ρ(g))` attached to a matrix `A ∈ End(ℂ^ι)`: the matrix coefficient of
`ρ` along the operator `A`. It is linear in `A`. -/
def IrrRep.traceCoeff (ρ : IrrRep G) : Matrix ρ.ι ρ.ι ℂ →ₗ[ℂ] C(G, ℂ) where
  toFun A := ⟨fun g => (A * ρ.ρ.mat g).trace,
    (continuous_const.matrix_mul ρ.ρ.continuous_toHom).matrix_trace⟩
  map_add' A B := ContinuousMap.ext fun g => by
    show ((A + B) * ρ.ρ.mat g).trace = (A * ρ.ρ.mat g).trace + (B * ρ.ρ.mat g).trace
    rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := ContinuousMap.ext fun g => by
    show ((c • A) * ρ.ρ.mat g).trace = c • (A * ρ.ρ.mat g).trace
    rw [Matrix.smul_mul, Matrix.trace_smul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The value of `IrrRep.traceCoeff` at `g` is `tr(A ρ(g))`. -/
lemma IrrRep.traceCoeff_apply (ρ : IrrRep G) (A : Matrix ρ.ι ρ.ι ℂ) (g : G) :
    ρ.traceCoeff A g = (A * ρ.ρ.mat g).trace := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- `tr(A ρ(g)) = ∑ i j, A_{ij} ρ(g)_{ji}`. -/
lemma IrrRep.traceCoeff_eq_sum (ρ : IrrRep G) (A : Matrix ρ.ι ρ.ι ℂ) :
    ρ.traceCoeff A = ∑ ij : ρ.ι × ρ.ι, A ij.1 ij.2 • coeffFun ρ ij.2 ij.1 := by
  ext g
  simp [IrrRep.traceCoeff_apply, Matrix.trace, Matrix.mul_apply, coeffFun, Fintype.sum_prod_type]

/-- The matrix-coefficient map `A ↦ [g ↦ tr(A ρ(g))]` from `End(ℂ^ι)`, as `ι × ι` matrices, to `L²(G, μ)`. -/
def matrixCoeffToLp (ρ : IrrRep G) : Matrix ρ.ι ρ.ι ℂ →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap ∘ₗ ρ.traceCoeff

omit [IsTopologicalGroup G] [T2Space G] [μ.IsHaarMeasure] in
/-- `matrixCoeffToLp` is the class in `L²` of the function `IrrRep.traceCoeff`. -/
lemma matrixCoeffToLp_apply (ρ : IrrRep G) (A : Matrix ρ.ι ρ.ι ℂ) :
    matrixCoeffToLp μ ρ A = ContinuousMap.toLp (E := ℂ) 2 μ ℂ (ρ.traceCoeff A) := rfl

omit [IsTopologicalGroup G] [T2Space G] [μ.IsHaarMeasure] in
/-- `matrixCoeffToLp ρ A = ∑ i j, A_{ij} · [ρ_{ji}]`. -/
lemma matrixCoeffToLp_eq_sum (ρ : IrrRep G) (A : Matrix ρ.ι ρ.ι ℂ) :
    matrixCoeffToLp μ ρ A =
      ∑ ij : ρ.ι × ρ.ι, A ij.1 ij.2 • ContinuousMap.toLp (E := ℂ) 2 μ ℂ (coeffFun ρ ij.2 ij.1) := by
  rw [matrixCoeffToLp_apply, IrrRep.traceCoeff_eq_sum, map_sum]
  simp only [map_smul]

/-- The coefficients `√(dim π) · π_{ji}` of the representative of `π`, indexed by `(i, j)`, form an orthonormal
basis of the isotypic component of `π`. -/
def isotypicBasis (π : IrrClass G) :
    OrthonormalBasis ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι) ℂ (isotypic μ π) :=
  have hmem : ∀ ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι,
      coeffFamily μ ⟨π, (ij.2, ij.1)⟩ ∈ isotypic μ π :=
    fun ij => coeffFamily_mem_isotypic μ ⟨π, (ij.2, ij.1)⟩
  have hw : Orthonormal ℂ (fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
      (⟨coeffFamily μ ⟨π, (ij.2, ij.1)⟩, hmem ij⟩ : isotypic μ π)) := by
    have h := (orthonormal_coeffFamily μ).comp
      (fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
        (⟨π, (ij.2, ij.1)⟩ : CoeffIdx G))
      fun a b hab => by simpa [Prod.ext_iff, and_comm] using hab
    rw [orthonormal_iff_ite] at h ⊢
    intro a b
    exact h a b
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (fun ij : (Quotient.out π : IrrRep G).ι ×
      (Quotient.out π : IrrRep G).ι => (⟨coeffFamily μ ⟨π, (ij.2, ij.1)⟩, hmem ij⟩ : isotypic μ π))) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span ℂ (Set.range fun ij : (Quotient.out π : IrrRep G).ι ×
        (Quotient.out π : IrrRep G).ι => coeffFamily μ ⟨π, (ij.2, ij.1)⟩) := by
      have hr : Set.range (fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
          coeffFamily μ ⟨π, (ij.2, ij.1)⟩) =
          Set.range fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
            coeffFamily μ ⟨π, ij⟩ :=
        (Equiv.prodComm _ _).surjective.range_comp (fun ij => coeffFamily μ ⟨π, ij⟩)
      rw [hr]
      exact hx
    have hmap : Submodule.map (isotypic μ π).subtype (Submodule.span ℂ (Set.range
        (fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
          (⟨coeffFamily μ ⟨π, (ij.2, ij.1)⟩, hmem ij⟩ : isotypic μ π)))) =
        Submodule.span ℂ (Set.range fun ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι =>
          coeffFamily μ ⟨π, (ij.2, ij.1)⟩) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [hyeq] at hy
  OrthonormalBasis.mk hw hspan

/-- The basis vector of index `(i, j)` is `√(dim π) · π_{ji}`. -/
lemma isotypicBasis_apply (π : IrrClass G)
    (ij : (Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι) :
    ((isotypicBasis μ π ij : isotypic μ π) : Lp ℂ 2 μ) = coeffFamily μ ⟨π, (ij.2, ij.1)⟩ := by
  simp [isotypicBasis]

/-- The linear isometry from the Hilbert–Schmidt matrices `EuclideanSpace ℂ (ι × ι)` of the representative of
`π` onto the isotypic component, `T ↦ ∑ T_{ij} · √(dim π) · π_{ji} = √(dim π) · tr(T π(·))`. -/
def isotypicIso (π : IrrClass G) :
    EuclideanSpace ℂ ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι) ≃ₗᵢ[ℂ]
      isotypic μ π :=
  (isotypicBasis μ π).repr.symm

/-- The formula for `isotypicIso`. -/
lemma isotypicIso_apply (π : IrrClass G)
    (T : EuclideanSpace ℂ ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι)) :
    ((isotypicIso μ π T : isotypic μ π) : Lp ℂ 2 μ) =
      ∑ ij, T ij • coeffFamily μ ⟨π, (ij.2, ij.1)⟩ := by
  rw [isotypicIso, ← (isotypicBasis μ π).sum_repr_symm T, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun ij _ => by rw [Submodule.coe_smul, isotypicBasis_apply]

/-- The matrix-coefficient map of the representative of `π` is `(√(dim π))⁻¹` times the isometry
`isotypicIso` applied to the entries of `A`. -/
lemma matrixCoeffToLp_out_eq (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) :
    matrixCoeffToLp μ (Quotient.out π) A =
      ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ)⁻¹ •
        ((isotypicIso μ π (WithLp.toLp 2 fun ij => A ij.1 ij.2) : isotypic μ π) : Lp ℂ 2 μ) := by
  rw [matrixCoeffToLp_eq_sum, isotypicIso_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  show _ = ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ)⁻¹ •
    (A ij.1 ij.2 • (((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ) • _))
  rw [smul_comm (A ij.1 ij.2), smul_smul, inv_mul_cancel₀ (sqrt_card_ne_zero (Quotient.out π)), one_smul]

/-- The matrix-coefficient function of any operator on the representative of `π` lies in the isotypic
component of `π`. -/
lemma matrixCoeffToLp_out_mem (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) : matrixCoeffToLp μ (Quotient.out π) A ∈ isotypic μ π := by
  rw [matrixCoeffToLp_eq_sum]
  exact Submodule.sum_mem _ fun ij _ =>
    Submodule.smul_mem _ _ (toLp_coeffFun_out_mem_isotypic μ π ij.2 ij.1)

/-- The matrix-coefficient map of the representative of `π` is injective: a matrix is determined by its
matrix-coefficient function (Schur orthogonality). -/
lemma matrixCoeffToLp_out_injective (π : IrrClass G) :
    Function.Injective (matrixCoeffToLp μ (Quotient.out π : IrrRep G)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  rw [matrixCoeffToLp_out_eq, smul_eq_zero] at hA
  rcases hA with h | h
  · exact absurd (inv_eq_zero.1 h) (sqrt_card_ne_zero (Quotient.out π))
  · have h1 : isotypicIso μ π (WithLp.toLp 2 fun ij => A ij.1 ij.2) = 0 := Subtype.ext h
    have h2 := (isotypicIso μ π).injective (h1.trans (map_zero _).symm)
    ext i j
    exact congrFun (congrArg WithLp.ofLp h2) (i, j)

/-- The matrix-coefficient map of the representative of `π`, with values in the isotypic component. -/
def matrixCoeffToIsotypic (π : IrrClass G) :
    Matrix (Quotient.out π : IrrRep G).ι (Quotient.out π : IrrRep G).ι ℂ →ₗ[ℂ] isotypic μ π :=
  LinearMap.codRestrict (isotypic μ π) (matrixCoeffToLp μ (Quotient.out π : IrrRep G))
    (matrixCoeffToLp_out_mem μ π)

/-- `matrixCoeffToIsotypic` is injective. -/
lemma matrixCoeffToIsotypic_injective (π : IrrClass G) :
    Function.Injective (matrixCoeffToIsotypic μ π) := fun _ _ h =>
  matrixCoeffToLp_out_injective μ π (congrArg Subtype.val h)

/-- `matrixCoeffToIsotypic` is surjective: it is injective between spaces of the same finite dimension
`(dim π)²`. -/
lemma matrixCoeffToIsotypic_surjective (π : IrrClass G) :
    Function.Surjective (matrixCoeffToIsotypic μ π) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (matrixCoeffToIsotypic_injective μ π)
  rw [finrank_isotypic, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- **The isotypic component is `End(V_π)`.** For a class `π` of irreducible representations, with
representative `ρ` on `ℂ^ι`, the map `A ↦ [g ↦ tr(A ρ(g))]` is a linear isomorphism from `End(ℂ^ι)`, as
`ι × ι` matrices, onto the isotypic component of `π` in `L²(G, μ)`. -/
def matrixIsotypicEquiv (π : IrrClass G) :
    Matrix (Quotient.out π : IrrRep G).ι (Quotient.out π : IrrRep G).ι ℂ ≃ₗ[ℂ] isotypic μ π :=
  LinearEquiv.ofBijective (matrixCoeffToIsotypic μ π)
    ⟨matrixCoeffToIsotypic_injective μ π, matrixCoeffToIsotypic_surjective μ π⟩

/-- The formula for `matrixIsotypicEquiv`: the class of the continuous function `g ↦ tr(A ρ(g))`. -/
theorem matrixIsotypicEquiv_apply (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) :
    ((matrixIsotypicEquiv μ π A : isotypic μ π) : Lp ℂ 2 μ) =
      ContinuousMap.toLp (E := ℂ) 2 μ ℂ ((Quotient.out π : IrrRep G).traceCoeff A) := rfl

/-- The function `tr(A ρ(g))` represents `matrixIsotypicEquiv μ π A` almost everywhere. -/
theorem matrixIsotypicEquiv_apply_ae (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) :
    ((matrixIsotypicEquiv μ π A : isotypic μ π) : Lp ℂ 2 μ) =ᵐ[μ]
      fun g => (A * (Quotient.out π : IrrRep G).ρ.mat g).trace :=
  ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) _

/-- **The isotypic component is `End(V_π)` for `V_π = ℂ^ι`.** The linear isomorphism
`End(V_π) → isotypic μ π`, `A ↦ [g ↦ tr(A ∘ ρ(g))]`, where `ρ` is the representative of `π`, acting on
`V_π = ℂ^ι` through `Matrix.toLin'`. -/
def endIsotypicEquiv (π : IrrClass G) :
    Module.End ℂ ((Quotient.out π : IrrRep G).ι → ℂ) ≃ₗ[ℂ] isotypic μ π :=
  LinearMap.toMatrix'.trans (matrixIsotypicEquiv μ π)

/-- The formula for `endIsotypicEquiv`: an element `A` of `End(V_π)` goes to the class of
`g ↦ tr(A ∘ ρ(g))`. -/
theorem endIsotypicEquiv_apply_ae (π : IrrClass G)
    (A : Module.End ℂ ((Quotient.out π : IrrRep G).ι → ℂ)) :
    ((endIsotypicEquiv μ π A : isotypic μ π) : Lp ℂ 2 μ) =ᵐ[μ]
      fun g => LinearMap.trace ℂ _ (A ∘ₗ Matrix.toLin' ((Quotient.out π : IrrRep G).ρ.mat g)) := by
  refine (matrixIsotypicEquiv_apply_ae μ π (LinearMap.toMatrix' A)).mono fun g hg => ?_
  refine hg.trans ?_
  have h : A ∘ₗ Matrix.toLin' ((Quotient.out π : IrrRep G).ρ.mat g) =
      Matrix.toLin' (LinearMap.toMatrix' A * (Quotient.out π : IrrRep G).ρ.mat g) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  show _ = LinearMap.trace ℂ _ (A ∘ₗ Matrix.toLin' ((Quotient.out π : IrrRep G).ρ.mat g))
  rw [h, Matrix.trace_toLin'_eq]

/-- The norm of `matrixIsotypicEquiv μ π A` in `L²(G, μ)` is the Hilbert–Schmidt norm of `A` divided by
`√(dim π)`. -/
theorem norm_matrixIsotypicEquiv (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) :
    ‖(matrixIsotypicEquiv μ π A : isotypic μ π)‖ =
      ‖(WithLp.toLp 2 fun ij => A ij.1 ij.2 :
        EuclideanSpace ℂ ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι))‖ /
        Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) := by
  show ‖matrixCoeffToLp μ (Quotient.out π) A‖ = _
  rw [matrixCoeffToLp_out_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Submodule.norm_coe, LinearIsometryEquiv.norm_map, inv_mul_eq_div]

/-- The isometric embedding of the Hilbert–Schmidt matrices of `π` into `L²(G, μ)`,
`T ↦ ∑ T_{ij} · √(dim π) · π_{ji} = √(dim π) · tr(T π(·))`, with the isotypic component of `π` as range. -/
def endEmbed (π : IrrClass G) :
    EuclideanSpace ℂ ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (isotypic μ π).subtypeₗᵢ.comp (isotypicIso μ π).toLinearIsometry

/-- The isometric embedding `endEmbed` is `√(dim π)` times the linear isomorphism `matrixIsotypicEquiv`:
`endEmbed μ π (A_{ij}) = √(dim π) · [g ↦ tr(A ρ(g))]`. -/
lemma endEmbed_matrix (π : IrrClass G) (A : Matrix (Quotient.out π : IrrRep G).ι
    (Quotient.out π : IrrRep G).ι ℂ) :
    endEmbed μ π (WithLp.toLp 2 fun ij => A ij.1 ij.2) =
      ((Real.sqrt (Fintype.card (Quotient.out π : IrrRep G).ι) : ℝ) : ℂ) •
        ((matrixIsotypicEquiv μ π A : isotypic μ π) : Lp ℂ 2 μ) := by
  show ((isotypicIso μ π (WithLp.toLp 2 fun ij => A ij.1 ij.2) : isotypic μ π) : Lp ℂ 2 μ) =
    _ • matrixCoeffToLp μ (Quotient.out π) A
  rw [matrixCoeffToLp_out_eq, smul_smul, mul_inv_cancel₀ (sqrt_card_ne_zero (Quotient.out π)), one_smul]

/-- The range of `endEmbed μ π` is the isotypic component of `π`. -/
lemma range_endEmbed (π : IrrClass G) :
    LinearMap.range (endEmbed μ π).toLinearMap = isotypic μ π := by
  ext x
  constructor
  · rintro ⟨T, rfl⟩
    exact (isotypicIso μ π T).2
  · intro hx
    exact ⟨(isotypicIso μ π).symm ⟨x, hx⟩, by simp [endEmbed]⟩

/-- **Peter–Weyl theorem, with the summands `End(V_π)`.** `L²(G, μ)` is the Hilbert sum, over the classes `π`
of irreducible unitary representations, of the spaces `End(V_π)` of operators on the representation space of the
representative, as `ι × ι` matrices with the Hilbert–Schmidt inner product, embedded by the isometries
`endEmbed μ π : T ↦ √(dim π) · [g ↦ tr(T π(g))]`. -/
theorem peterWeyl_isHilbertSum_end :
    IsHilbertSum ℂ (fun π : IrrClass G =>
      EuclideanSpace ℂ ((Quotient.out π : IrrRep G).ι × (Quotient.out π : IrrRep G).ι)) (endEmbed μ) := by
  have hV := peterWeyl_isHilbertSum μ
  refine IsHilbertSum.mk ?_ ?_
  · intro π π' hne x y
    exact Submodule.isOrtho_iff_inner_eq.1 (isOrtho_isotypic μ hne) _ (isotypicIso μ π x).2 _
      (isotypicIso μ π' y).2
  · have h1 : (⊤ : Submodule ℂ (Lp ℂ 2 μ)) =
        LinearMap.range hV.OrthogonalFamily.linearIsometry.toLinearMap :=
      (LinearMap.range_eq_top.2 hV.surjective_isometry).symm
    rw [hV.OrthogonalFamily.range_linearIsometry] at h1
    simp only [range_endEmbed]
    simpa [Submodule.range_subtype] using h1.le

/-- **Peter–Weyl theorem: `L²(G, μ) = ⊕_π End(V_π)`.** `L²(G, μ)` is the Hilbert sum of the isotypic components
of the classes of irreducible unitary representations, and for each class `π` the map
`A ↦ [g ↦ tr(A ∘ ρ(g))]` (`endIsotypicEquiv`) is a linear isomorphism from `End(V_π)`, for `V_π = ℂ^ι` the
representation space of the representative `ρ` of `π`, onto the isotypic component of `π`. -/
theorem peterWeyl_isHilbertSum_endEquiv :
    IsHilbertSum ℂ (fun π : IrrClass G => isotypic μ π) (fun π => (isotypic μ π).subtypeₗᵢ) ∧
      ∀ (π : IrrClass G) (A : Module.End ℂ ((Quotient.out π : IrrRep G).ι → ℂ)),
        ((endIsotypicEquiv μ π A : isotypic μ π) : Lp ℂ 2 μ) =ᵐ[μ]
          fun g => LinearMap.trace ℂ _ (A ∘ₗ Matrix.toLin' ((Quotient.out π : IrrRep G).ρ.mat g)) :=
  ⟨peterWeyl_isHilbertSum μ, endIsotypicEquiv_apply_ae μ⟩

end

end Lightlike.HarmonicAnalysis
