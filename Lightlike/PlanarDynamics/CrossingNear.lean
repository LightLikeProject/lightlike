import Lightlike.PlanarDynamics.CrossingMonotone

/-!
# An orbit passing close to the transversal crosses it nearby

For a continuous planar field, a regular point `x₀` and the transversal `Σ = B(x₀, δ) ∩ {φ = 0}`
(`exists_transversal`): if a solution with speed at most `M` passes within `ρ` of a point `q ∈ Σ`, it meets `Σ` within
time `T` at a point within `ε` of `q` (`exists_crossing_near`). Near `q` the side function `φ` grows along solutions at
a rate at least `c > 0`, the minimum of `det (n, f)` on a closed ball about `q`; it starts within `K ρ` of `0`, so it
changes sign within time `K ρ / c`, and the intermediate value theorem gives the crossing.
-/

open Set Metric Filter Topology

namespace Lightlike.PlanarDynamics

/-- A real function with derivative at least `c` on `[a, b]` grows by at least `c (b − a)`. -/
lemma sub_ge_of_deriv_ge {g g' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hc : ∀ s ∈ Icc a b, c ≤ g' s) : c * (b - a) ≤ g b - g a := by
  have hm : MonotoneOn (fun s => g s - c * s) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => g' s - c) (convex_Icc a b) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_)
    · exact ((hg s hs).sub ((hasDerivAt_id s).const_mul c)).continuousAt.continuousWithinAt
    · have h : HasDerivAt (fun s => g s - c * s) (g' s - c * 1) s :=
        (hg s (interior_subset hs)).sub ((hasDerivAt_id' s).const_mul c)
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    · have := hc s (interior_subset hs); linarith
  have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this; linarith

/-- **An orbit passing close to a point of the transversal crosses the transversal close to it**: for `q ∈ Σ`, a speed
bound `M` and `ε > 0` there are `ρ, T > 0` such that every solution with speed `≤ M` on `[t − T, t + T]` and
`dist (γ t) q < ρ` meets `Σ` at some `s ∈ [t − T, t + T]` with `dist (γ s) q < ε`. -/
theorem exists_crossing_near {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : Continuous f)
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {q : ℝ × ℝ} (hq : q ∈ transversal f x₀ δ)
    {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ T > 0, ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ),
      (∀ s ∈ Icc (t - T) (t + T), HasDerivAt γ (f (γ s)) s ∧ ‖f (γ s)‖ ≤ M) →
      dist (γ t) q < ρ → ∃ s ∈ Icc (t - T) (t + T), γ s ∈ transversal f x₀ δ ∧ dist (γ s) q < ε := by
  -- a closed ball about `q` inside `B(x₀, δ)` and inside `B(q, ε)`
  have hqd : dist q x₀ < δ := hq.1
  set r₀ := min ((δ - dist q x₀) / 2) (ε / 2)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hball : closedBall q r₀ ⊆ ball x₀ δ := by
    intro x hx
    rw [mem_ball]
    calc dist x x₀ ≤ dist x q + dist q x₀ := dist_triangle _ _ _
      _ ≤ r₀ + dist q x₀ := by linarith [mem_closedBall.1 hx]
      _ < δ := by linarith [min_le_left ((δ - dist q x₀) / 2) (ε / 2)]
  -- the rate `c`: the minimum of `det (n, f)` on the closed ball
  have hcont : Continuous fun x => det2 (transDir f x₀) (f x) := by unfold det2; fun_prop
  obtain ⟨xm, hxm, hmin⟩ := (isCompact_closedBall q r₀).exists_isMinOn
    (nonempty_closedBall.2 hr₀.le) hcont.continuousOn
  set c := det2 (transDir f x₀) (f xm)
  have hc : 0 < c := hδ xm (hball hxm)
  set K := |(f x₀).1| + |(f x₀).2| + 1
  have hK : 0 < K := by positivity
  set ρ := r₀ / (2 * (1 + M * K / c))
  have hρ : 0 < ρ := by positivity
  set T := K * ρ / c
  have hT : 0 < T := by positivity
  have hρT : ρ + M * T = r₀ / 2 := by
    simp only [T, ρ]; field_simp
  refine ⟨ρ, hρ, T, hT, fun γ t hγ hdist => ?_⟩
  -- along `[t − T, t + T]` the orbit stays in `B(q, r₀ / 2)`
  have hnear : ∀ s ∈ Icc (t - T) (t + T), dist (γ s) q ≤ r₀ / 2 := by
    intro s hs
    have hmv : dist (γ s) (γ t) ≤ M * |s - t| := by
      rcases le_total t s with h | h
      · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (a := t) (b := s) (C := M)
          (fun x hx => (hγ x ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩).1.hasDerivWithinAt)
          (fun x hx => (hγ x ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩).2) s ⟨h, le_rfl⟩
        rw [dist_eq_norm, abs_of_nonneg (sub_nonneg.2 h)]; exact this
      · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (a := s) (b := t) (C := M)
          (fun x hx => (hγ x ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩).1.hasDerivWithinAt)
          (fun x hx => (hγ x ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩).2) t ⟨h, le_rfl⟩
        rw [dist_comm, dist_eq_norm, abs_of_nonpos (sub_nonpos.2 h), neg_sub]; exact this
    have hst : |s - t| ≤ T := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc dist (γ s) q ≤ dist (γ s) (γ t) + dist (γ t) q := dist_triangle _ _ _
      _ ≤ M * T + ρ := by nlinarith [mul_le_mul_of_nonneg_left hst hM.le]
      _ = r₀ / 2 := by linarith
  have hin : ∀ s ∈ Icc (t - T) (t + T), γ s ∈ closedBall q r₀ := fun s hs =>
    mem_closedBall.2 ((hnear s hs).trans (by linarith))
  -- `φ ∘ γ` has derivative `≥ c`
  have hφd : ∀ s ∈ Icc (t - T) (t + T), HasDerivAt (fun s => phi f x₀ (γ s))
      (det2 (transDir f x₀) (f (γ s))) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => (γ t).1) (f (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s hs).1
    have h2 : HasDerivAt (fun t => (γ t).2) (f (γ s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s hs).1
    have := ((h2.sub_const x₀.2).const_mul (transDir f x₀).1).sub ((h1.sub_const x₀.1).const_mul (transDir f x₀).2)
    convert this using 1 <;> rfl
  have hrate : ∀ s ∈ Icc (t - T) (t + T), c ≤ det2 (transDir f x₀) (f (γ s)) := fun s hs => hmin (hin s hs)
  -- `|φ (γ t)| < K ρ = c T`
  have hφq : phi f x₀ q = 0 := hq.2
  have hφt : |phi f x₀ (γ t)| < c * T := by
    have := abs_phi_sub_le f x₀ (γ t) q
    rw [hφq, sub_zero] at this
    have hcT : c * T = K * ρ := by simp only [T]; field_simp
    rw [hcT]
    calc |phi f x₀ (γ t)| ≤ (|(f x₀).1| + |(f x₀).2|) * dist (γ t) q := this
      _ ≤ K * dist (γ t) q := by gcongr; linarith
      _ < K * ρ := mul_lt_mul_of_pos_left hdist hK
  have hcontφ : ∀ a b, Icc a b ⊆ Icc (t - T) (t + T) → ContinuousOn (fun s => phi f x₀ (γ s)) (Icc a b) :=
    fun a b hab s hs => (hφd s (hab hs)).continuousAt.continuousWithinAt
  -- the sign change and the crossing
  have hcross : ∃ s ∈ Icc (t - T) (t + T), phi f x₀ (γ s) = 0 := by
    rcases le_total (phi f x₀ (γ t)) 0 with h | h
    · have hgrow := sub_ge_of_deriv_ge (a := t) (b := t + T) (by linarith)
        (fun s hs => hφd s ⟨by linarith [hs.1], hs.2⟩) (fun s hs => hrate s ⟨by linarith [hs.1], hs.2⟩)
      have hend : 0 ≤ phi f x₀ (γ (t + T)) := by
        have := (abs_lt.1 hφt).1; nlinarith
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) (hcontφ t (t + T)
        (Icc_subset_Icc (by linarith) le_rfl)) ⟨h, hend⟩
      exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, hs0⟩
    · have hgrow := sub_ge_of_deriv_ge (a := t - T) (b := t) (by linarith)
        (fun s hs => hφd s ⟨hs.1, by linarith [hs.2]⟩) (fun s hs => hrate s ⟨hs.1, by linarith [hs.2]⟩)
      have hstart : phi f x₀ (γ (t - T)) ≤ 0 := by
        have := (abs_lt.1 hφt).2; nlinarith
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) (hcontφ (t - T) t
        (Icc_subset_Icc le_rfl (by linarith))) ⟨hstart, h⟩
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hs0⟩
  obtain ⟨s, hs, hs0⟩ := hcross
  refine ⟨s, hs, ⟨hball (hin s hs), hs0⟩, lt_of_le_of_lt (hnear s hs) ?_⟩
  linarith [min_le_right ((δ - dist q x₀) / 2) (ε / 2)]

/-- **Finitely many crossings in a bounded time window**: on `[a, b]` an orbit meets a transversal of radius `δ' < δ`
only finitely often. Each crossing is isolated, since `φ ∘ γ` is strictly increasing while `γ` stays in `B(x₀, δ)`, and
the crossings with the closed ball `closedBall x₀ δ'` form a compact set. (For the open transversal of radius `δ`
itself crossings could accumulate at its edge, where the rate `det2 (n, f)` may vanish.) -/
theorem finite_crossings {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ δ' : ℝ}
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) (hδ' : δ' < δ) {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (f (γ t)) t) :
    {t | t ∈ Icc a b ∧ γ t ∈ transversal f x₀ δ'}.Finite := by
  set S := Icc a b ∩ γ ⁻¹' (closedBall x₀ δ' ∩ {x | phi f x₀ x = 0})
  have hsub : {t | t ∈ Icc a b ∧ γ t ∈ transversal f x₀ δ'} ⊆ S := fun t ⟨ht, hx⟩ =>
    ⟨ht, ball_subset_closedBall hx.1, hx.2⟩
  refine Set.Finite.subset ?_ hsub
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hphi : Continuous (phi f x₀) := by unfold phi det2; fun_prop
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closedBall.inter (isClosed_eq hphi continuous_const))) inter_subset_left
  -- every crossing is isolated
  have hiso : ∀ t ∈ S, ∃ U ∈ 𝓝 t, ∀ s ∈ U ∩ S, s = t := by
    rintro t ⟨ht, hb, h0⟩
    have hball : γ t ∈ ball x₀ δ := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hb) hδ')
    obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1
      ((hγ t ht).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hball))
    refine ⟨ball t η, ball_mem_nhds t hη, ?_⟩
    rintro s ⟨hs, hsS, -, hs0⟩
    have hmono := strictMonoOn_phi_comp hδ ((convex_ball t η).inter (convex_Icc a b))
      (fun u hu => hγ u hu.2) (fun u hu => hηs hu.1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono ⟨hs, hsS⟩ ⟨mem_ball_self hη, ht⟩ h
      simp only [mem_ofPred_eq] at hs0 h0
      simp only [hs0, h0, lt_irrefl] at this
    · have := hmono ⟨mem_ball_self hη, ht⟩ ⟨hs, hsS⟩ h
      simp only [mem_ofPred_eq] at hs0 h0
      simp only [hs0, h0, lt_irrefl] at this
  choose! U hU hUS using hiso
  obtain ⟨F, hFS, hcover⟩ := hS.elim_nhds_subcover U hU
  refine F.finite_toSet.subset fun s hs => ?_
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hcover hs)
  exact (hUS t (hFS t ht) s ⟨hst, hs⟩) ▸ ht

end Lightlike.PlanarDynamics
