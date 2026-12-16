import Lightlike.Canonical.SpinNetworkCompact.Basis

/-!
# Spin networks for a compact group: orthonormal bases of intertwiners exist

The hypotheses of `spinNetwork_orthonormal_basis` can be met for every graph and every compact group: at each vertex
and colouring the intertwiners form a subspace of the finite-dimensional space of coefficient tensors
(`vertexIntSpace`), and an orthonormal basis of it for the Frobenius inner product (transported by `frobEquiv` from
`stdOrthonormalBasis`) is a family as required (`exists_vertexInt_orthonormal`). So every finite graph has an
orthonormal basis of spin networks of its gauge-invariant functions (`exists_spinNetwork_orthonormal_basis`).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

section Tensors

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (src tgt : E → V)

/-- The intertwiners at the vertex `v` for the colouring `n`, as a subspace of the coefficient tensors. -/
def vertexIntSpace (n : E → IrrClass G) (v : V) : Submodule ℂ (OutIdx src n v → InIdx tgt n v → ℂ) where
  carrier := {ι | IsVertexInt src tgt n v ι}
  add_mem' := by
    intro a b ha hb g k l
    simp only [Set.mem_ofPred_eq, IsVertexInt] at ha hb ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha g k l, hb g k l]
  zero_mem' := by
    intro g k l
    simp
  smul_mem' := by
    intro c a ha g k l
    simp only [Set.mem_ofPred_eq, IsVertexInt] at ha ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ha g k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The coefficient tensors at a vertex as a Euclidean space; its inner product is the Frobenius one. -/
def frobEquiv (n : E → IrrClass G) (v : V) :
    (OutIdx src n v → InIdx tgt n v → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (OutIdx src n v × InIdx tgt n v) :=
  (LinearEquiv.curry ℂ ℂ _ _).symm.trans (WithLp.linearEquiv 2 ℂ _).symm

/-- The Frobenius inner product of coefficient tensors is the Euclidean inner product under `frobEquiv`. -/
lemma frob_inner (n : E → IrrClass G) (v : V) (a c : OutIdx src n v → InIdx tgt n v → ℂ) :
    ∑ x, ∑ y, starRingEnd ℂ (a x y) * c x y =
      inner ℂ (frobEquiv src tgt n v a) (frobEquiv src tgt n v c) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-- **Orthonormal bases of intertwiners exist**: for every colouring and vertex there is a finite family of
invariant coefficient tensors, orthonormal for the Frobenius inner product, that spans the invariant tensors. -/
theorem exists_vertexInt_orthonormal (n : E → IrrClass G) (v : V) :
    ∃ (d : ℕ) (b : Fin d → OutIdx src n v → InIdx tgt n v → ℂ),
      (∀ k, IsVertexInt src tgt n v (b k)) ∧
      (∀ k k', ∑ x, ∑ y, starRingEnd ℂ (b k x y) * b k' x y = if k = k' then 1 else 0) ∧
      ∀ ι, IsVertexInt src tgt n v ι → ι ∈ Submodule.span ℂ (Set.range b) := by
  classical
  obtain ⟨B⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ
      ((vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap))) ℂ
      ((vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap)) :=
    ⟨stdOrthonormalBasis ℂ ((vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap)⟩
  have hmem : ∀ k, IsVertexInt src tgt n v ((frobEquiv src tgt n v).symm (B k : EuclideanSpace ℂ _)) := by
    intro k
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.1 (B k).2
    rw [← he, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hy
  let b : Fin (Module.finrank ℂ ((vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap)) →
      OutIdx src n v → InIdx tgt n v → ℂ := fun k => (frobEquiv src tgt n v).symm (B k : EuclideanSpace ℂ _)
  refine ⟨_, b, hmem, fun k k' => ?_, fun ι hι => ?_⟩
  · rw [frob_inner, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 B.orthonormal k k'
  · have hm : frobEquiv src tgt n v ι ∈ (vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap :=
      Submodule.mem_map_of_mem (f := (frobEquiv src tgt n v).toLinearMap) hι
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => B.repr ⟨_, hm⟩ k, ?_⟩
    have h2 := congrArg
      (fun w : (vertexIntSpace src tgt n v).map (frobEquiv src tgt n v).toLinearMap =>
        (frobEquiv src tgt n v).symm (w : EuclideanSpace ℂ _)) (B.sum_repr ⟨_, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearEquiv.symm_apply_apply] at h2
    exact h2

end Tensors

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (src tgt : E → V)

/-- **Non-vacuity**: every finite graph has an orthonormal basis of spin networks of its gauge-invariant
functions, with an orthonormal basis of intertwiners at each vertex and colouring, for every compact Hausdorff
second-countable group. -/
theorem exists_spinNetwork_orthonormal_basis :
    ∃ (d : (E → IrrClass G) → V → ℕ) (b : ∀ n v, Fin (d n v) → OutIdx src n v → InIdx tgt n v → ℂ),
      Orthonormal ℂ (fun p : Σ n : E → IrrClass G, ∀ v, Fin (d n v) =>
        spinNetwork μ src tgt p.1 fun v => b p.1 v (p.2 v)) ∧
      (Submodule.span ℂ (Set.range fun p : Σ n : E → IrrClass G, ∀ v, Fin (d n v) =>
        spinNetwork μ src tgt p.1 fun v => b p.1 v (p.2 v))).topologicalClosure = gaugeInv μ src tgt := by
  choose d b hinv horth hspan using exists_vertexInt_orthonormal (G := G) src tgt
  exact ⟨d, b, spinNetwork_orthonormal_basis μ src tgt (fun n v => Fin (d n v)) b hinv horth hspan⟩

end

end Lightlike.Canonical.SpinNetworkCompact
