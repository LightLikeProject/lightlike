import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Density of the simultaneous non-vanishing of analytic functions

Tools for showing that a class of kinematics defined by finitely many non-vanishing conditions is dense:

* `subset_closure_ne_zero`: by the identity theorem, an analytic function on a connected open set that is nonzero at
  one point is nonzero on a dense subset;
* `subset_closure_forall_ne_zero`: the same for finitely many functions at once, on a dense open subset;
* `isPreconnected_of_countable_line`, `countable_quadratic_zeros`: a set whose complement meets every complex line
  through two of its points in countably many points is preconnected (the complement of countably many points of `ℂ`
  is path connected), and a quadratic polynomial nonzero at `0` has countably many zeros.
-/

open Set Filter Topology

namespace Lightlike.SpinorHelicity

/-- **An analytic function nonzero at one point of a connected open set is nonzero on a dense subset of it.** -/
theorem subset_closure_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (h : f x₀ ≠ 0) : U ⊆ closure {x | x ∈ U ∧ f x ≠ 0} := by
  intro y hy
  rw [mem_closure_iff_nhds]
  intro V hV
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hz : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [hV, hU.mem_nhds hy] with x hxV hxU
    by_contra hfx
    exact (eq_empty_iff_forall_notMem.1 hne) x ⟨hxV, hxU, hfx⟩
  exact h (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hy hz hx₀)

/-- **Finitely many analytic functions, each nonzero somewhere on a connected open set, are simultaneously
nonzero on a dense open subset of it.** -/
theorem subset_closure_forall_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) (F : List (E → ℂ)) (hF : ∀ f ∈ F, AnalyticOnNhd ℂ f U)
    (hw : ∀ f ∈ F, ∃ x ∈ U, f x ≠ 0) :
    IsOpen {x | x ∈ U ∧ ∀ f ∈ F, f x ≠ 0} ∧ U ⊆ closure {x | x ∈ U ∧ ∀ f ∈ F, f x ≠ 0} := by
  induction F with
  | nil => simpa using ⟨hU, subset_closure⟩
  | cons f F ih =>
    obtain ⟨ho, hd⟩ := ih (fun g hg => hF g (List.mem_cons_of_mem _ hg))
      (fun g hg => hw g (List.mem_cons_of_mem _ hg))
    have hfa := hF f List.mem_cons_self
    obtain ⟨x₀, hx₀, hfx₀⟩ := hw f List.mem_cons_self
    have hfo : IsOpen {x | x ∈ U ∧ f x ≠ 0} := by
      have : {x | x ∈ U ∧ f x ≠ 0} = U ∩ f ⁻¹' {0}ᶜ := rfl
      rw [this]
      exact (hfa.continuousOn).isOpen_inter_preimage hU isOpen_compl_singleton
    have hfd := subset_closure_ne_zero hU hUc hfa hx₀ hfx₀
    have e : {x | x ∈ U ∧ ∀ g ∈ f :: F, g x ≠ 0} =
        {x | x ∈ U ∧ f x ≠ 0} ∩ {x | x ∈ U ∧ ∀ g ∈ F, g x ≠ 0} := by
      ext x; simp only [List.mem_cons, forall_eq_or_imp, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [e]
    refine ⟨hfo.inter ho, fun y hy => ?_⟩
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 (hd hy) (interior V) (interior_mem_nhds.2 hV)
    obtain ⟨w, hwV, hw'⟩ := mem_closure_iff_nhds.1 (hfd hz.1) (interior V ∩ {x | x ∈ U ∧ ∀ g ∈ F, g x ≠ 0})
      (inter_mem (isOpen_interior.mem_nhds hzV) (ho.mem_nhds hz))
    exact ⟨w, interior_subset hwV.1, hw', hwV.2⟩

/-- **A set meeting every complex line through two of its points in all but countably many points is
preconnected.** -/
theorem isPreconnected_of_countable_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (h : ∀ u ∈ U, ∀ v ∈ U, {z : ℂ | u + z • (v - u) ∉ U}.Countable) : IsPreconnected U := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hpc := (h u hu v hv).isPathConnected_compl_of_one_lt_rank hrank
  refine ⟨(fun z : ℂ => u + z • (v - u)) '' {z : ℂ | u + z • (v - u) ∉ U}ᶜ, ?_, ⟨0, by simpa using hu, by simp⟩,
    ⟨1, by simpa using hv, by simp⟩, (hpc.image (by fun_prop)).isConnected.isPreconnected⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

/-- The zeros of a quadratic polynomial that is nonzero at `0` are countable. -/
lemma countable_quadratic_zeros (c₀ c₁ c₂ : ℂ) (h : c₀ ≠ 0) :
    {z : ℂ | c₀ + c₁ * z + c₂ * z ^ 2 = 0}.Countable := by
  classical
  set q : Polynomial ℂ := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2
  have hq : q ≠ 0 := fun h0 => h (by simpa [q] using congrArg (Polynomial.eval 0) h0)
  refine (q.roots.toFinset.countable_toSet).mono fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  simpa [q] using hz

end Lightlike.SpinorHelicity
