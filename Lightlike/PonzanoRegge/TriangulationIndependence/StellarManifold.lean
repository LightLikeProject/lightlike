import Lightlike.PonzanoRegge.TriangulationIndependence.StellarEdge
import Lightlike.PonzanoRegge.SphereConverse
import Lightlike.PonzanoRegge.SphereRecognition
import Lightlike.PL.CycleEnum

/-!
# Stellar moves of a closed combinatorial 3-manifold are forward moves

`ForwardMoves.exists_starAt_triangle` and `commonForward_starAt_edge` realise the stellar subdivision of a triangle
and of an edge of a 3-complex by 2-3 and 1-4 moves, under hypotheses on the star of that simplex: the triangle lies in
exactly two tetrahedra; the tetrahedra around the edge `AB` form one cycle `{A, B, c i, c (i + 1)}` (`EdgeData`), and
the link of `A` is a combinatorial 2-sphere. This file derives these hypotheses for every closed combinatorial
3-manifold (`IsCombManifold`: the link of every vertex is a combinatorial 2-sphere), so that both statements hold for
every triangle and every edge of such a complex:

* `ForwardMoves.exists_starAt_triangle_of_isCombManifold`: the stellar subdivision of any triangle is reached by
  forward moves;
* `commonForward_starAt_edge_of_isCombManifold`: the stellar subdivision of any edge has a common forward
  refinement with the complex.

The link of the edge `AB` is the link of `B` in the link of `A`. In a combinatorial 2-sphere this vertex link is
2-regular (`IsSphere2.closed`: every edge lies in exactly two triangles) and connected (`IsSurfaceSphere.link`), so it
is a single cycle (`CycleGraph.exists_enum`); that cycle is the `EdgeData` of the edge.
In every dimension, and for manifolds with boundary, the bistellar equivalence of a combinatorial manifold with
its stellar subdivision at any interior face (Lickorish 1999, Corollary 5.8, without the shellability hypothesis) is
`Lightlike.PL.SComplex.bistellarEquivIn_starAt_of_notMem_bd` in `Lightlike/PL/PachnerBoundary.lean`; the forward
moves of this file are a finer, three-dimensional statement.
-/

open Finset Lightlike.PL Lightlike.PL.SComplex

namespace Lightlike.PR

variable {V : Type*} [DecidableEq V]

/-- **The link of an edge `AB` of a closed combinatorial 3-manifold is a cycle**: the link of `B` in the link of `A`
(a combinatorial 2-sphere) is a finite connected 2-regular graph. -/
lemma cycleGraph_lk2_link {K : Complex3 V} {A B : V} (hK : IsCombManifold K) (hA : A ∈ K.verts)
    (hB : B ∈ verts2 (K.link A)) : CycleGraph (lk2 (K.link A) B) := by
  have hS := (hK A hA).isSurfaceSphere
  refine ⟨?_, fun e he => ?_, fun v hv => ?_, hS.link B hB⟩
  · obtain ⟨τ, hτ, hBτ⟩ := mem_verts2.1 hB
    exact ⟨τ.erase B, mem_lk2.2 ⟨notMem_erase _ _, by rwa [insert_erase hBτ]⟩⟩
  · obtain ⟨hBe, he'⟩ := mem_lk2.1 he
    have := hS.card _ he'
    rw [card_insert_of_notMem hBe] at this
    omega
  · obtain ⟨e, he, hve⟩ := mem_verts2.1 hv
    obtain ⟨hBe, he'⟩ := mem_lk2.1 he
    have hvB : v ≠ B := fun h => hBe (h ▸ hve)
    rw [← hS.closed {B, v} (mem_edges2.2 ⟨_, he',
      pair_subset_of_mem (mem_insert_self _ _) (mem_insert_of_mem hve), card_pair hvB.symm⟩)]
    refine card_bij (fun e _ => insert B e) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun τ hτ => ?_)
    · obtain ⟨he, hv⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨(mem_lk2.1 he).2, pair_subset_of_mem (mem_insert_self _ _) (mem_insert_of_mem hv)⟩
    · have h1 := (mem_lk2.1 (mem_filter.1 he₁).1).1
      have h2 := (mem_lk2.1 (mem_filter.1 he₂).1).1
      simpa [erase_insert h1, erase_insert h2] using congrArg (·.erase B) h
    · obtain ⟨hτ, hsub⟩ := mem_filter.1 hτ
      have hBτ : B ∈ τ := hsub (mem_insert_self _ _)
      have hvτ : v ∈ τ := hsub (mem_insert_of_mem (mem_singleton_self _))
      exact ⟨τ.erase B, mem_filter.2 ⟨mem_lk2.2 ⟨notMem_erase _ _, by rwa [insert_erase hBτ]⟩,
        mem_erase.2 ⟨hvB, hvτ⟩⟩, insert_erase hBτ⟩

/-- **The star of an edge of a closed combinatorial 3-manifold is a cycle of tetrahedra**: for every edge `AB` there
are `c` and `m` with `EdgeData K A B c m`. -/
theorem edgeData_of_isCombManifold {K : Complex3 V} {A B : V} (hK : IsCombManifold K)
    (hAB : ({A, B} : Finset V) ∈ K.edges) : ∃ (c : ℕ → V) (m : ℕ), EdgeData K A B c m := by
  obtain ⟨t, ht, hsub, hcard⟩ := Complex3.mem_edges.1 hAB
  have hAB' : A ≠ B := fun h => by subst h; simp at hcard
  have hAt : A ∈ t := hsub (mem_insert_self _ _)
  have hBt : B ∈ t := hsub (mem_insert_of_mem (mem_singleton_self _))
  have hA : A ∈ K.verts := Complex3.mem_verts.2 ⟨t, ht, hAt⟩
  have htA : t.erase A ∈ K.link A := Complex3.mem_link.2 ⟨notMem_erase _ _, by rwa [insert_erase hAt]⟩
  have hB : B ∈ verts2 (K.link A) := mem_verts2.2 ⟨_, htA, mem_erase.2 ⟨hAB'.symm, hBt⟩⟩
  obtain ⟨m, c, hinj, hcyc, hcS, hcE, hall⟩ := (cycleGraph_lk2_link hK hA hB).exists_enum
  have hvert : ∀ i < m + 3, c i ≠ A ∧ c i ≠ B := by
    intro i hi
    obtain ⟨e, he, hce⟩ := mem_verts2.1 (hcS i hi)
    obtain ⟨hBe, he'⟩ := mem_lk2.1 he
    obtain ⟨hAe, -⟩ := Complex3.mem_link.1 he'
    exact ⟨fun h => hAe (mem_insert_of_mem (h ▸ hce)), fun h => hBe (h ▸ hce)⟩
  refine ⟨c, m, hAB', fun i hi => (hvert i hi).1, fun i hi => (hvert i hi).2, hinj, hcyc,
    fun i hi => (Complex3.mem_link.1 (mem_lk2.1 (hcE i hi)).2).2, fun s hs hsub' => ?_⟩
  have hAs : A ∈ s := hsub' (mem_insert_self _ _)
  have hBs : B ∈ s.erase A := mem_erase.2 ⟨hAB'.symm, hsub' (mem_insert_of_mem (mem_singleton_self _))⟩
  have hsA : s.erase A ∈ K.link A := Complex3.mem_link.2 ⟨notMem_erase _ _, by rwa [insert_erase hAs]⟩
  have hsAB : (s.erase A).erase B ∈ lk2 (K.link A) B :=
    mem_lk2.2 ⟨notMem_erase _ _, by rwa [insert_erase hBs]⟩
  obtain ⟨i, hi, he⟩ := hall _ hsAB
  refine ⟨i, hi, ?_⟩
  rw [← he, insert_erase hBs, insert_erase hAs]

/-- **The stellar subdivision of an edge of a closed combinatorial 3-manifold has a common forward refinement with
the complex**: for every edge `AB` of `K` with `IsCombManifold K` and a fresh vertex `a`, the edge star
`edgeStar K A B a c m` around the cycle `c` of tetrahedra at `AB` realises `(ofComplex3 K).starAt {A, B} a`, and it
and `K` reach a common complex by forward 2-3 and 1-4 moves. This is `commonForward_starAt_edge` with its hypotheses
(`EdgeData` and the 2-sphere link of `A`) derived from the manifold condition. -/
theorem commonForward_starAt_edge_of_isCombManifold {K : Complex3 V} {A B a : V} (hK : IsCombManifold K)
    (hAB : ({A, B} : Finset V) ∈ K.edges) (ha : a ∉ K.verts) :
    ∃ (c : ℕ → V) (m : ℕ), ofComplex3 (edgeStar K A B a c m) = (ofComplex3 K).starAt {A, B} a ∧
      CommonForward K (edgeStar K A B a c m) := by
  obtain ⟨c, m, h⟩ := edgeData_of_isCombManifold hK hAB
  obtain ⟨t, ht, hsub, -⟩ := Complex3.mem_edges.1 hAB
  exact ⟨c, m, commonForward_starAt_edge h (hK A (Complex3.mem_verts.2 ⟨t, ht, hsub (mem_insert_self _ _)⟩)) ha⟩

/-- **The stellar subdivision of a triangle of a closed combinatorial 3-manifold is reached by forward moves**: for
every triangle `ABC` of `K` with `IsCombManifold K` and a fresh vertex `a`, a 1-4 move and a 2-3 move give a complex
`K'` with `ofComplex3 K' = (ofComplex3 K).starAt {A, B, C} a`. This is `ForwardMoves.exists_starAt_triangle` with
its hypothesis (the triangle lies in exactly two tetrahedra) derived from the manifold condition. -/
theorem ForwardMoves.exists_starAt_triangle_of_isCombManifold {K : Complex3 V} {A B C a : V}
    (hK : IsCombManifold K) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hABC : ∃ t ∈ K.tets, ({A, B, C} : Finset V) ⊆ t) (ha : ∀ t ∈ K.tets, a ∉ t) :
    ∃ K' : Complex3 V, ForwardMoves K K' ∧ ofComplex3 K' = (ofComplex3 K).starAt {A, B, C} a := by
  obtain ⟨t, ht, hsub⟩ := hABC
  have hAt : A ∈ t := hsub (mem_insert_self _ _)
  have hS := (hK A (Complex3.mem_verts.2 ⟨t, ht, hAt⟩)).isSurfaceSphere
  have hBCs : ∀ s : Finset V, ({A, B, C} : Finset V) ⊆ s → ({B, C} : Finset V) ⊆ s.erase A := by
    intro s hs y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_erase.2 ⟨hAB.symm, hs (by simp)⟩
    · exact mem_erase.2 ⟨hAC.symm, hs (by simp)⟩
  have hlink : ∀ s ∈ K.tets, A ∈ s → s.erase A ∈ K.link A := fun s hs hAs =>
    Complex3.mem_link.2 ⟨notMem_erase _ _, by rwa [insert_erase hAs]⟩
  have h2 := hS.closed {B, C} (mem_edges2.2 ⟨_, hlink t ht hAt, hBCs t hsub, card_pair hBC⟩)
  obtain ⟨τ₁, τ₂, h12, hpair⟩ := card_eq_two.1 h2
  have hτ₁ : τ₁ ∈ (K.link A).filter (({B, C} : Finset V) ⊆ ·) := by rw [hpair]; simp
  have hτ₂ : τ₂ ∈ (K.link A).filter (({B, C} : Finset V) ⊆ ·) := by rw [hpair]; simp
  obtain ⟨hτ₁L, hs₁⟩ := mem_filter.1 hτ₁
  obtain ⟨hτ₂L, hs₂⟩ := mem_filter.1 hτ₂
  obtain ⟨D, hDB, hDC, rfl⟩ := eq_tri_of_mem (hS.card _ hτ₁L) (hs₁ (by simp)) (hs₁ (by simp)) hBC
  obtain ⟨F, hFB, hFC, rfl⟩ := eq_tri_of_mem (hS.card _ hτ₂L) (hs₂ (by simp)) (hs₂ (by simp)) hBC
  obtain ⟨hA₁, hD⟩ := Complex3.mem_link.1 hτ₁L
  obtain ⟨hA₂, hF⟩ := Complex3.mem_link.1 hτ₂L
  have hAD : A ≠ D := fun h => hA₁ (by simp [h])
  have hAF : A ≠ F := fun h => hA₂ (by simp [h])
  have hDF : D ≠ F := fun h => h12 (by rw [h])
  refine ForwardMoves.exists_starAt_triangle hAB hAC hAD hBC hDB.symm hDC.symm hAF hFB.symm hFC.symm hDF hD hF
    (fun s hs hsub' => ?_) ha
  have hAs : A ∈ s := hsub' (mem_insert_self _ _)
  have hsA : s.erase A ∈ (K.link A).filter (({B, C} : Finset V) ⊆ ·) :=
    mem_filter.2 ⟨hlink s hs hAs, hBCs s hsub'⟩
  rw [hpair, mem_insert, mem_singleton] at hsA
  rcases hsA with h | h
  · left; rw [← insert_erase hAs, h]
  · right; rw [← insert_erase hAs, h]

/-- **Non-vacuity**: the boundary of the 4-simplex `bdry4` is a closed combinatorial 3-manifold (every vertex link is
the boundary of a tetrahedron). -/
theorem isCombManifold_bdry4 : IsCombManifold bdry4 := by
  intro v hv
  have hverts : bdry4.verts = {0, 1, 2, 3, 4} := by decide
  rw [hverts] at hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [show bdry4.link 0 = bdry 1 2 3 4 by decide]
    exact isSphere2_bdry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show bdry4.link 1 = bdry 0 2 3 4 by decide]
    exact isSphere2_bdry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show bdry4.link 2 = bdry 0 1 3 4 by decide]
    exact isSphere2_bdry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show bdry4.link 3 = bdry 0 1 2 4 by decide]
    exact isSphere2_bdry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show bdry4.link 4 = bdry 0 1 2 3 by decide]
    exact isSphere2_bdry (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Non-vacuity of the edge clause**: the edge `01` of `bdry4`, with the fresh vertex `5`. -/
example : ∃ (c : ℕ → ℕ) (m : ℕ), ofComplex3 (edgeStar bdry4 0 1 5 c m) = (ofComplex3 bdry4).starAt {0, 1} 5 ∧
    CommonForward bdry4 (edgeStar bdry4 0 1 5 c m) :=
  commonForward_starAt_edge_of_isCombManifold isCombManifold_bdry4 (by decide) (by decide)

/-- **Non-vacuity of the triangle clause**: the triangle `012` of `bdry4`, with the fresh vertex `5`. -/
example : ∃ K' : Complex3 ℕ, ForwardMoves bdry4 K' ∧ ofComplex3 K' = (ofComplex3 bdry4).starAt {0, 1, 2} 5 :=
  ForwardMoves.exists_starAt_triangle_of_isCombManifold isCombManifold_bdry4 (by decide) (by decide) (by decide)
    ⟨{0, 1, 2, 3}, by decide, by decide⟩ (by decide)

end Lightlike.PR
