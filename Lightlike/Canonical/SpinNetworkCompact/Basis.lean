import Lightlike.Canonical.SpinNetworkCompact.Span

/-!
# Spin networks span the gauge-invariant functions, for every compact group (Baez, Lemma 3)

Baez (arXiv:gr-qc/9411007), Lemma 3: for a compact Lie group `G` and a graph, the spin networks span the
gauge-invariant functions in `L²(G^E)`, and if at every vertex the intertwiners run over an orthonormal basis of
the invariant tensors, the spin networks are an orthonormal basis of them. Here for every compact Hausdorff
second-countable group `G` with Haar probability measure `μ` (every compact Lie group is one):

* `gaugeInv_eq_closure_spinNetwork`: the closed span of the spin networks, over all colourings
  `n : E → IrrClass G` and all intertwiners at the vertices, is `gaugeInv`;
* `spinNetwork_orthonormal_basis`: for families `b n v` of intertwiners that are orthonormal for the Frobenius
  inner product `Σ_{x,y} conj(ι x y) κ x y` and span the intertwiners, the spin networks with one basis tensor at
  each vertex are orthonormal and their closed span is `gaugeInv`.

Representation choices: the edge labels are equivalence classes of irreducible continuous unitary matrix
representations with a chosen representative (`IrrClass`, `rep`), and the intertwiners are invariant coefficient
tensors on the matrix indices of the edges at each vertex (`IsVertexInt`), contracted with the matrix entries of
the edge holonomies (`spinNetwork`), rather than invariant vectors of abstract tensor products.
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (src tgt : E → V)

/-- **Spin networks span the gauge-invariant functions** (Baez, arXiv:gr-qc/9411007, Lemma 3), for every compact
Hausdorff second-countable group `G`: the closed span of the spin-network functions, over all colourings `n` of the
edges by classes of irreducible representations and all intertwiners `ι_v` at the vertices, is the
gauge-invariant subspace of `L²(G^E)`. -/
theorem gaugeInv_eq_closure_spinNetwork :
    (Submodule.span ℂ {f | ∃ (n : E → IrrClass G) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ),
      (∀ v, IsVertexInt src tgt n v (ι v)) ∧ f = spinNetwork μ src tgt n ι}).topologicalClosure =
      gaugeInv μ src tgt := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_gaugeInv μ src tgt)
    rw [Submodule.span_le]
    rintro f ⟨n, ι, hι, rfl⟩
    exact spinNetwork_mem_gaugeInv μ src tgt n ι hι
  · intro f hf
    have hP : (gaugeInv μ src tgt).starProjection f = f := Submodule.starProjection_eq_self_iff.2 hf
    have hsum := ((gaugeInv μ src tgt).starProjection).hasSum ((phiAHilbertBasis μ E).hasSum_repr f)
    rw [hP] at hsum
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun s => Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun a _ => ?_))
    simp only [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [phiAHilbertBasis_apply, ← gaugeAvg_eq_starProjection]
    refine ⟨fun e => (a e).1, avgInt μ src tgt (fun e => (a e).1) (fun e => (a e).2.1) (fun e => (a e).2.2),
      fun v => isVertexInt_avgInt μ src tgt _ _ _ v, ?_⟩
    exact gaugeAvg_phiLp μ src tgt (fun e => (a e).1) (fun e => (a e).2.1) (fun e => (a e).2.2)

/-- **The spin networks of orthonormal bases of intertwiners are an orthonormal basis of the gauge-invariant
functions** (Baez, Lemma 3), for every compact Hausdorff second-countable group `G`. For every colouring `n` and
vertex `v`, let `b n v` be a family of invariant coefficient tensors, orthonormal for the Frobenius inner product
and spanning the invariant tensors. Then the spin networks with one basis tensor at each vertex are orthonormal,
and their closed span is `gaugeInv`. -/
theorem spinNetwork_orthonormal_basis (K : (E → IrrClass G) → V → Type) [∀ n v, Fintype (K n v)]
    [∀ n v, DecidableEq (K n v)]
    (b : ∀ n v, K n v → OutIdx src n v → InIdx tgt n v → ℂ)
    (hinv : ∀ n v k, IsVertexInt src tgt n v (b n v k))
    (horth : ∀ n v k k', ∑ x, ∑ y, starRingEnd ℂ (b n v k x y) * b n v k' x y = if k = k' then 1 else 0)
    (hspan : ∀ n v (ι : OutIdx src n v → InIdx tgt n v → ℂ), IsVertexInt src tgt n v ι →
      ι ∈ Submodule.span ℂ (Set.range (b n v))) :
    Orthonormal ℂ (fun p : Σ n : E → IrrClass G, ∀ v, K n v =>
        spinNetwork μ src tgt p.1 fun v => b p.1 v (p.2 v)) ∧
      (Submodule.span ℂ (Set.range fun p : Σ n : E → IrrClass G, ∀ v, K n v =>
        spinNetwork μ src tgt p.1 fun v => b p.1 v (p.2 v))).topologicalClosure = gaugeInv μ src tgt := by
  classical
  constructor
  · rw [orthonormal_iff_ite]
    rintro ⟨n, k⟩ ⟨m, k'⟩
    by_cases h : n = m
    · subst h
      rw [inner_spinNetwork_same]
      simp only [horth]
      rw [Finset.prod_boole]
      by_cases hk : k = k'
      · subst hk; simp
      · have h1 : ¬ ∀ v, k v = k' v := fun h' => hk (funext h')
        simp [h1, hk]
    · rw [inner_spinNetwork_ne μ src tgt h]
      simp [h]
  · rw [← gaugeInv_eq_closure_spinNetwork]
    apply le_antisymm
    · refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
      rintro f ⟨⟨n, k⟩, rfl⟩
      exact Submodule.subset_span ⟨n, fun v => b n v (k v), fun v => hinv n v (k v), rfl⟩
    · refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
      rintro f ⟨n, ι, hι, rfl⟩
      have hc : ∀ v, ∃ c : K n v → ℂ, ∑ k, c k • b n v k = ι v := fun v =>
        (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan n v (ι v) (hι v))
      choose c hc using hc
      have hι' : ι = fun v => ∑ k, c v k • b n v k := funext fun v => (hc v).symm
      rw [hι', spinNetwork_expand]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, k⟩, rfl⟩)

end

end Lightlike.Canonical.SpinNetworkCompact
