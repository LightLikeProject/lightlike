import Lightlike.PlanarDynamics.CrossingOrder

/-!
# The orbit through a point of an ω-limit set without equilibria is periodic

Let `γ` be a bounded forward solution of a C¹ planar field `f` with no zero of `f` on its ω-limit set `ω(γ)`. Through
every `q ∈ ω(γ)` runs a solution `η` on the whole line inside `ω(γ)` (`omegaSet_invariant`). It is periodic
(`exists_periodic_through`): `η` is bounded, so it has an ω-limit point `r`, which lies in `ω(γ)`; at `r` there is a
transversal, which `η` crosses again and again near `r` (`exists_crossing_near`); every crossing lies in
`ω(γ) ∩ Σ`, which is a single point (`omegaSet_inter_transversal_subsingleton`), so `η` takes one value at two
different times and is periodic by uniqueness (`periodic_of_eq`).

The ω-limit set is then exactly the orbit of `η` (`omegaSet_eq_range`). The orbit `Γ` is closed; if `ω(γ)` were
larger, by connectedness points of `ω(γ) ∖ Γ` would approach some `y ∈ Γ`. The solution through such a point crosses the
transversal at `y` near `y`, at a point of `ω(γ) ∩ Σ = {y}`; so it meets `Γ`, and by uniqueness it runs along `Γ`, against
the choice of the point. These are steps of the Poincaré–Bendixson theorem.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

/-- **A solution on the whole line that repeats a value is periodic**: for a C¹ field, `η t₁ = η t₂` makes `η`
periodic with period `t₂ − t₁`, by uniqueness of solutions in both time directions. -/
lemma periodic_of_eq {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {η : ℝ → ℝ × ℝ}
    (hη : ∀ t, HasDerivAt η (f (η t)) t) {t₁ t₂ : ℝ} (h : η t₁ = η t₂) : Function.Periodic η (t₂ - t₁) := by
  set P := t₂ - t₁
  have hs : ∀ t, HasDerivAt (fun s => η (s + P)) (f ((fun s => η (s + P)) t)) t := fun t =>
    HasDerivAt.comp_add_const t P (hη (t + P))
  have h0 : (fun s => η (s + P)) t₁ = η t₁ := by
    show η (t₁ + (t₂ - t₁)) = η t₁
    rw [show t₁ + (t₂ - t₁) = t₂ by ring]; exact h.symm
  intro t
  rcases le_total t₁ t with ht | ht
  · exact eqOn_of_eq_left hf (fun s _ => hs s) (fun s _ => hη s) h0 ⟨ht, le_rfl⟩
  · exact eqOn_of_eq_right hf (fun s _ => hs s) (fun s _ => hη s) h0 ⟨le_rfl, ht⟩

/-- **The solution through a point of the ω-limit set is periodic**: for a C¹ planar field `f`, a bounded forward
solution `γ` and `f ≠ 0` on `ω(γ)`, through every `q ∈ ω(γ)` runs a solution `η` on the whole line, inside `ω(γ)`,
periodic with some period `P > 0`. -/
theorem exists_periodic_through {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ}
    (hγ : IsForwardSolution f γ) (hb : Bornology.IsBounded (γ '' Ici 0)) (hreg : ∀ x ∈ omegaSet γ, f x ≠ 0)
    {q : ℝ × ℝ} (hq : q ∈ omegaSet γ) :
    ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧ (∀ t, HasDerivAt η (f (η t)) t ∧ η t ∈ omegaSet γ) ∧
      ∃ P > 0, Function.Periodic η P := by
  obtain ⟨η, hη0, hη⟩ := omegaSet_invariant hf hγ hb hq
  have hK := isCompact_omegaSet hb
  have hsub : η '' Ici 0 ⊆ omegaSet γ := by rintro _ ⟨t, -, rfl⟩; exact (hη t).2
  have hηb : Bornology.IsBounded (η '' Ici 0) := hK.isBounded.subset hsub
  obtain ⟨r, hr⟩ := omegaSet_nonempty hηb
  have hrω : r ∈ omegaSet γ := hK.isClosed.closure_subset_iff.2 hsub (omegaSet_subset_closure hr)
  obtain ⟨δ, hδ, hδf⟩ := exists_transversal hf.continuous (hreg r hrω)
  have hδ' : δ / 2 < δ := half_lt_self hδ
  have hrS : r ∈ transversal f r (δ / 2) := ⟨mem_ball_self (half_pos hδ), by simp [phi, det2]⟩
  have hδ'' : ∀ x ∈ ball r (δ / 2), 0 < det2 (transDir f r) (f x) := fun x hx =>
    hδf x (ball_subset_ball hδ'.le hx)
  -- a speed bound on `ω(γ)`
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ρ, hρ, T, hT, H⟩ := exists_crossing_near hf.continuous hδ'' hrS hM' one_pos
  -- `η` crosses the transversal after any time
  have hcross : ∀ T₀, 0 ≤ T₀ → ∃ s, T₀ ≤ s ∧ η s ∈ transversal f r (δ / 2) := by
    intro T₀ hT₀
    obtain ⟨t, ht, hd⟩ := mem_omegaSet.1 hr (T₀ + T) (by linarith) ρ hρ
    obtain ⟨s, hs, hsS, -⟩ := H η t (fun s _ => ⟨(hη s).1, (hM _ (hη s).2).trans (le_max_left _ _)⟩) hd
    exact ⟨s, by linarith [hs.1], hsS⟩
  obtain ⟨s₁, hs₁, h₁⟩ := hcross 0 le_rfl
  obtain ⟨s₂, hs₂, h₂⟩ := hcross (s₁ + 1) (by linarith)
  have heq : η s₁ = η s₂ := omegaSet_inter_transversal_subsingleton hf (hreg r hrω) hδf hδ' hγ hb
    ⟨(hη s₁).2, h₁⟩ ⟨(hη s₂).2, h₂⟩
  exact ⟨η, hη0, hη, s₂ - s₁, by linarith, periodic_of_eq hf (fun t => (hη t).1) heq⟩

/-- **Two solutions on the whole line through one point are time shifts of each other**: for a C¹ field, `ζ a = η b`
gives `ζ (a + u) = η (b + u)` for every `u`. -/
lemma eq_shift_of_eq {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {ζ η : ℝ → ℝ × ℝ}
    (hζ : ∀ t, HasDerivAt ζ (f (ζ t)) t) (hη : ∀ t, HasDerivAt η (f (η t)) t) {a b : ℝ} (h : ζ a = η b)
    (u : ℝ) : ζ (a + u) = η (b + u) := by
  have hs : ∀ t, HasDerivAt (fun s => ζ (s + (a - b))) (f ((fun s => ζ (s + (a - b))) t)) t := fun t =>
    HasDerivAt.comp_add_const t (a - b) (hζ (t + (a - b)))
  have h0 : (fun s => ζ (s + (a - b))) b = η b := by
    show ζ (b + (a - b)) = η b
    rw [show b + (a - b) = a by ring]; exact h
  have key : (fun s => ζ (s + (a - b))) (b + u) = η (b + u) := by
    rcases le_total b (b + u) with hu | hu
    · exact eqOn_of_eq_left hf (fun s _ => hs s) (fun s _ => hη s) h0 ⟨hu, le_rfl⟩
    · exact eqOn_of_eq_right hf (fun s _ => hs s) (fun s _ => hη s) h0 ⟨le_rfl, hu⟩
  rw [← key]; show ζ (a + u) = ζ (b + u + (a - b)); congr 1; ring

/-- **The ω-limit set is the periodic orbit**: if a periodic solution `η` on the whole line lies in `ω(γ)` (for a C¹
planar field, a bounded forward solution `γ` and `f ≠ 0` on `ω(γ)`), then its orbit is all of `ω(γ)`. -/
theorem omegaSet_eq_range {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ}
    (hγ : IsForwardSolution f γ) (hb : Bornology.IsBounded (γ '' Ici 0)) (hreg : ∀ x ∈ omegaSet γ, f x ≠ 0)
    {η : ℝ → ℝ × ℝ} (hη : ∀ t, HasDerivAt η (f (η t)) t ∧ η t ∈ omegaSet γ) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic η P) : range η = omegaSet γ := by
  have hsub : range η ⊆ omegaSet γ := by rintro _ ⟨t, rfl⟩; exact (hη t).2
  refine hsub.antisymm ?_
  have hcont : Continuous η := continuous_iff_continuousAt.2 fun t => (hη t).1.continuousAt
  have hclosed : IsClosed (range η) := by
    rw [← hper.image_Icc hP 0]; exact (isCompact_Icc.image hcont).isClosed
  by_contra hns
  obtain ⟨w, hwω, hwΓ⟩ := not_subset.1 hns
  -- some point of the orbit is a limit of points of `ω(γ)` off the orbit
  have hacc : ∃ y ∈ range η, ∀ ε > 0, ∃ z ∈ omegaSet γ, z ∉ range η ∧ dist z y < ε := by
    by_contra hcon
    push Not at hcon
    choose! ε hε hεz using hcon
    have hconn := (isConnected_omegaSet hγ.continuousOn hb).isPreconnected
    obtain ⟨x, hxω, hxu, hxv⟩ := hconn (⋃ y ∈ range η, ball y (ε y)) (range η)ᶜ
      (isOpen_biUnion fun y _ => isOpen_ball) hclosed.isOpen_compl
      (fun x _ => by
        by_cases h : x ∈ range η
        · exact Or.inl (mem_iUnion₂.2 ⟨x, h, mem_ball_self (hε x h)⟩)
        · exact Or.inr h)
      ⟨η 0, hsub ⟨0, rfl⟩, mem_iUnion₂.2 ⟨η 0, ⟨0, rfl⟩, mem_ball_self (hε _ ⟨0, rfl⟩)⟩⟩ ⟨w, hwω, hwΓ⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxu
    exact absurd (hεz y hy x hxω hxv) (not_le.2 (mem_ball.1 hxy))
  obtain ⟨_, ⟨t₀, rfl⟩, hy⟩ := hacc
  have hyω := hsub ⟨t₀, rfl⟩
  obtain ⟨δ, hδ, hδf⟩ := exists_transversal hf.continuous (hreg _ hyω)
  have hδ' : δ / 2 < δ := half_lt_self hδ
  have hyS : η t₀ ∈ transversal f (η t₀) (δ / 2) := ⟨mem_ball_self (half_pos hδ), by simp [phi, det2]⟩
  have hδ'' : ∀ x ∈ ball (η t₀) (δ / 2), 0 < det2 (transDir f (η t₀)) (f x) := fun x hx =>
    hδf x (ball_subset_ball hδ'.le hx)
  obtain ⟨M, hM⟩ := (isCompact_omegaSet hb).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ρ, hρ, T, -, H⟩ := exists_crossing_near hf.continuous hδ'' hyS hM' one_pos
  obtain ⟨z, hzω, hzΓ, hzd⟩ := hy ρ hρ
  obtain ⟨ζ, hζ0, hζ⟩ := omegaSet_invariant hf hγ hb hzω
  obtain ⟨s, -, hsS, -⟩ := H ζ 0 (fun s _ => ⟨(hζ s).1, (hM _ (hζ s).2).trans (le_max_left _ _)⟩)
    (by rw [hζ0]; exact hzd)
  -- the crossing point is `η t₀` itself, so `ζ` runs along the orbit of `η`
  have heq : ζ s = η t₀ := omegaSet_inter_transversal_subsingleton hf (hreg _ hyω) hδf hδ' hγ hb
    ⟨(hζ s).2, hsS⟩ ⟨hyω, hyS⟩
  have hshift := eq_shift_of_eq hf (fun t => (hζ t).1) (fun t => (hη t).1) heq (-s)
  refine hzΓ ⟨t₀ + -s, ?_⟩
  rw [← hshift, add_neg_cancel, hζ0]

end Lightlike.PlanarDynamics
