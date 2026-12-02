import Lightlike.PlanarDynamics.OmegaLimit
import Lightlike.PlanarDynamics.LoopCircle

/-!
# The orbit arc between two successive crossings

Let `γ` solve `ẋ = f(x)` for a `C¹` field `f` on a finite-dimensional real space, on an interval containing
`[t₁, t₂]`, and let `S` be any set (a transversal segment, in the application) that `γ` meets at `t₁` and `t₂` but
not in between, at two different points. Then `γ` is injective on `[t₁, t₂]` (`injOn_of_successive`): if
`γ a = γ b` with `a < b`, uniqueness of solutions makes `γ` periodic with period `b − a ≤ t₂ − t₁` near `t₁`, so
`γ (t₁ + (b − a)) = γ t₁ ∈ S`, which forces `t₁ + (b − a) = t₂` and `γ t₂ = γ t₁`.

Uniqueness uses the globally Lipschitz cut-off `exists_cutoff` of `Lightlike/PlanarDynamics/OmegaLimit.lean`, equal to
`f` on a ball containing the arc.
-/

open Set Metric

namespace Lightlike.PlanarDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniqueness on an interval** for a `C¹` field: two solutions on `[a, b]` with the same value at `b` agree on
`[a, b]`. -/
lemma eqOn_of_eq_right {f : E → E} (hf : ContDiff ℝ 1 f) {γ η : ℝ → E} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (f (γ t)) t) (hη : ∀ t ∈ Icc a b, HasDerivAt η (f (η t)) t)
    (hb : γ b = η b) : EqOn γ η (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hab)
  -- a ball containing both arcs, and a globally Lipschitz field equal to `f` on it
  have hcγ : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcη : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := ((isCompact_Icc.image_of_continuousOn hcγ).isBounded).subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := ((isCompact_Icc.image_of_continuousOn hcη).isBounded).subset_closedBall 0
  obtain ⟨g, K, L, hK, -, hgf⟩ := exists_cutoff hf (max R₁ R₂)
  have hγg : ∀ t ∈ Icc a b, γ t ∈ closedBall (0 : E) (max R₁ R₂) := fun t ht =>
    closedBall_subset_closedBall (le_max_left _ _) (hR₁ ⟨t, ht, rfl⟩)
  have hηg : ∀ t ∈ Icc a b, η t ∈ closedBall (0 : E) (max R₁ R₂) := fun t ht =>
    closedBall_subset_closedBall (le_max_right _ _) (hR₂ ⟨t, ht, rfl⟩)
  refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => g) (s := fun _ => univ) (K := K)
    (fun _ _ => hK.lipschitzOnWith) hcγ (fun t ht => ?_) (fun _ _ => mem_univ _) hcη (fun t ht => ?_)
    (fun _ _ => mem_univ _) hb
  · have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    rw [hgf _ (hγg t ht')]; exact (hγ t ht').hasDerivWithinAt
  · have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    rw [hgf _ (hηg t ht')]; exact (hη t ht').hasDerivWithinAt

/-- **The arc between successive crossings is simple**: if `γ` meets `S` at `t₁`, not in `(t₁, t₂)`, and
`γ t₁ ≠ γ t₂`, then `γ` is injective on `[t₁, t₂]` (`γ t₂ ∈ S` is not needed). -/
theorem injOn_of_successive {f : E → E} (hf : ContDiff ℝ 1 f) {γ : ℝ → E} {t₁ t₂ : ℝ}
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (f (γ t)) t) {S : Set E} (h₁ : γ t₁ ∈ S)
    (hbetween : ∀ t ∈ Ioo t₁ t₂, γ t ∉ S) (hne : γ t₁ ≠ γ t₂) : InjOn γ (Icc t₁ t₂) := by
  intro a ha b hb hab
  by_contra hne'
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
  set P := b - a
  have hP : 0 < P := sub_pos.2 hlt
  have hPle : t₁ + P ≤ t₂ := by linarith [ha.1, hb.2]
  -- `γ (· + P)` and `γ` agree at `a`, hence on `[t₁, a]`
  have heq : EqOn (fun t => γ (t + P)) γ (Icc t₁ a) := by
    refine eqOn_of_eq_right hf (fun t ht => ?_) (fun t ht => hγ t ⟨ht.1, ht.2.trans ha.2⟩) ?_
    · have := (hγ (t + P) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩).comp_add_const t P
      simpa using this
    · simp only [P, add_sub_cancel]; exact hab.symm
  have h1 : γ (t₁ + P) = γ t₁ := heq ⟨le_rfl, ha.1⟩
  rcases eq_or_lt_of_le hPle with h | h
  · exact hne (h1.symm.trans (by rw [h]))
  · exact hbetween _ ⟨by linarith, h⟩ (h1 ▸ h₁)

end Lightlike.PlanarDynamics
