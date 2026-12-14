import Lightlike.Canonical.SpinNetworkCompact.Basic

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
  sorry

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
  sorry

end

end Lightlike.Canonical.SpinNetworkCompact
