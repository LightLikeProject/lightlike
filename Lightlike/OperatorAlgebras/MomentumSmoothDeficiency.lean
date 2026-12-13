import Lightlike.OperatorAlgebras.MomentumMollify
import Lightlike.OperatorAlgebras.MomentumDeficiency

/-!
# The deficiency indices of `-i d/dx` on `C_c^∞(0, 1)`

The momentum operator on the smooth functions with compact support inside `(0, 1)` (`momentumSmooth`) has the same
deficiency indices `(1, 1)` as the one on the `C²` functions supported inside `(0, 1)` (`momentumMin`):
`deficiency_indices_momentumSmooth`. The two graphs have the same closure (`closure_momentumGraphSmooth_eq`); the
adjoint of a densely defined operator depends only on the closure of its graph (`submodule_adjoint_topologicalClosure`),
so the two operators have the same adjoint (`adjoint_momentumSmooth`), hence the same deficiency spaces.
-/

open MeasureTheory Set
open scoped InnerProductSpace LinearPMap

namespace Lightlike.OperatorAlgebras

/-- The orthogonality relation defining the adjoint of a graph is the same for the graph and its closure: the adjoint
of a subspace of `E × F` equals the adjoint of its closure. -/
theorem submodule_adjoint_topologicalClosure {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (g : Submodule 𝕜 (E × F)) :
    g.topologicalClosure.adjoint = g.adjoint := by
  ext x
  simp only [Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (g.le_topologicalClosure hab)
  · intro h a b hab
    have hc : IsClosed {p : E × F | inner 𝕜 p.2 x.1 - inner 𝕜 p.1 x.2 = 0} :=
      isClosed_eq ((continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const))
        continuous_const
    have hsub : (g : Set (E × F)) ⊆ {p : E × F | inner 𝕜 p.2 x.1 - inner 𝕜 p.1 x.2 = 0} :=
      fun p hp => h p.1 p.2 hp
    have := closure_minimal hsub hc
    rw [← Submodule.topologicalClosure_coe] at this
    exact this hab

/-- The smooth graph is the graph of a function: a pair `(0, y)` in it has `y = 0`. -/
lemma momentumGraphSmooth_fun : ∀ x : L2I × L2I, x ∈ momentumGraphSmooth → x.fst = 0 → x.snd = 0 :=
  fun x hx h0 => momentumGraph_fun x (momentumGraphSmooth_le hx) h0

/-- **The momentum operator on `C_c^∞(0, 1)`**: `-i d/dx` on the smooth functions with compact support inside
`(0, 1)`, as an operator on `L²(0, 1)`. -/
noncomputable def momentumSmooth : L2I →ₗ.[ℂ] L2I := momentumGraphSmooth.toLinearPMap

/-- The graph of `momentumSmooth` is `momentumGraphSmooth`. -/
theorem momentumSmooth_graph : momentumSmooth.graph = momentumGraphSmooth :=
  Submodule.toLinearPMap_graph_eq momentumGraphSmooth momentumGraphSmooth_fun

/-- **The domain of `momentumSmooth` is dense in `L²(0, 1)`**: its closure contains the domain of `momentumMin`,
since the graph of `momentumMin` lies in the closure of the smooth graph. -/
theorem dense_momentumSmooth_domain : Dense (momentumSmooth.domain : Set L2I) := by
  have hsub : (momentumMin.domain : Set L2I) ⊆ closure (momentumSmooth.domain : Set L2I) := by
    intro y hy
    obtain ⟨z, hz⟩ := LinearPMap.mem_domain_iff.1 hy
    rw [momentumMin_graph] at hz
    have hcl : (y, z) ∈ closure (momentumGraphSmooth : Set (L2I × L2I)) := by
      rw [← Submodule.topologicalClosure_coe, closure_momentumGraphSmooth_eq]
      exact momentumGraph.le_topologicalClosure hz
    have hmap : Set.MapsTo Prod.fst (momentumGraphSmooth : Set (L2I × L2I)) (momentumSmooth.domain : Set L2I) := by
      intro p hp
      exact LinearPMap.mem_domain_iff.2 ⟨p.2, by rw [momentumSmooth_graph]; exact hp⟩
    exact map_mem_closure continuous_fst hcl hmap
  exact dense_closure.1 (dense_momentumMin_domain.mono hsub)

/-- **The adjoint of `momentumSmooth` is the adjoint of `momentumMin`**: both graphs have the same closure. -/
theorem adjoint_momentumSmooth : momentumSmooth† = momentumMin† := by
  rw [← LinearPMap.graph_adjoint_toLinearPMap_eq_adjoint dense_momentumSmooth_domain,
    ← LinearPMap.graph_adjoint_toLinearPMap_eq_adjoint dense_momentumMin_domain, momentumSmooth_graph,
    momentumMin_graph, ← submodule_adjoint_topologicalClosure momentumGraphSmooth,
    closure_momentumGraphSmooth_eq, submodule_adjoint_topologicalClosure]

/-- **Deficiency indices of `-i d/dx` on `C_c^∞(0, 1)`**: the operator is densely defined and its deficiency spaces at
`i` and `-i` are one-dimensional, as for the `C²` domain (`deficiency_indices_momentumMin`). -/
theorem deficiency_indices_momentumSmooth :
    Dense (momentumSmooth.domain : Set L2I) ∧ deficiencyDim momentumSmooth Complex.I = 1 ∧
      deficiencyDim momentumSmooth (-Complex.I) = 1 := by
  have hsp : ∀ z, deficiencySpace momentumSmooth z = deficiencySpace momentumMin z := by
    intro z
    ext ψ
    simp only [deficiencySpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    rw [adjoint_momentumSmooth]
  obtain ⟨_, h1, h2⟩ := deficiency_indices_momentumMin
  refine ⟨dense_momentumSmooth_domain, ?_, ?_⟩
  · rw [deficiencyDim, hsp]; exact h1
  · rw [deficiencyDim, hsp]; exact h2

end Lightlike.OperatorAlgebras
