import Lightlike.PlanarDynamics.CrossingMonotone

/-!
# The crossings of an orbit with a transversal are constant exactly for a closed orbit

Setting as in `Lightlike.PlanarDynamics.CrossingMonotone`: `f : ℝ × ℝ → ℝ × ℝ` of class `C¹`, a regular point `x₀`,
the transversal `Σ = B(x₀, δ) ∩ {φ = 0}` with `det (n, f) > 0` on `B(x₀, δ)`, a solution `γ` of `γ' = f γ` from the
time `u 0` on, and its successive crossing times `u 0 < u 1 < ⋯` with `Σ` (no crossing strictly between `u k` and
`u (k + 1)`).

## Main results

* `crossings_const_iff_periodic`: the crossing points are all equal to `γ (u 0)` if and only if `γ` is periodic from
  `u 0` on with period the first return time `u 1 − u 0`.
* `crossings_const_of_periodic`: if `γ` is periodic from `u 0` on with some period `P > 0`, the crossing points are
  all equal.
* `crossings_const_iff_closed`: the crossing points are constant if and only if the orbit is closed
  (`γ (t + P) = γ t` for `t ≥ u 0`, some `P > 0`).

Together with the monotonicity of the crossings (`crossings_monotone_or_antitone`, `crossings_monotone`,
`crossings_const_or_strictMono_or_strictAnti`): the crossings form a monotone sequence along `Σ`, constant exactly
for a closed orbit.

The step from an arbitrary period `P` to constancy needs that the crossing times cannot accumulate at a finite time
while the crossing points move strictly monotonically along `Σ` (`false_of_bounded_crossing_times`). The
accumulation point `z = γ L` may lie on the edge of `Σ`, where `det (n, f)` is not controlled by the hypothesis; there
the argument is as follows. Rolle's theorem for `φ ∘ γ` between two crossings forces `det (n, f z) = 0`, so
`f z` is a multiple of the base direction `n` and `ψ ∘ γ` has non-zero derivative near the accumulation time, hence is
monotone. Both crossings go from `φ < 0` to `φ > 0`, so `φ ∘ γ` vanishes again strictly between them, at a point of
the base line whose `ψ` lies between those of the two crossings, hence in `Σ`: a crossing inside the gap.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS GSM 140 (2012), Section 7.3, Lemma 7.9
  (the monotonicity).
-/

open Set Metric Filter Topology

namespace Lightlike.PlanarDynamics

section Periodic

/-- **A single return gives periodicity**: if a solution of `γ' = f γ` from time `a` on returns to its starting
point after time `P > 0`, then `γ (t + P) = γ t` for all `t ≥ a` (uniqueness for the shifted solution). -/
lemma periodic_of_return {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ} {a P : ℝ}
    (hγ : ∀ t, a ≤ t → HasDerivAt γ (f (γ t)) t) (hP : 0 < P) (h : γ (a + P) = γ a) :
    ∀ t, a ≤ t → γ (t + P) = γ t := by
  intro t ht
  refine eqOn_of_eq_left hf (a := a) (b := t) (γ := fun s => γ (s + P)) (η := γ)
    (fun s hs => ?_) (fun s hs => hγ s hs.1) ?_ ⟨ht, le_rfl⟩
  · have := (hγ (s + P) (by linarith [hs.1])).comp_add_const s P
    simpa using this
  · exact h

end Periodic

section Derivatives

/-- **Derivative of the side function along a solution**: `(φ ∘ γ)' = det (n, f γ)`. -/
lemma hasDerivAt_phi_comp {f : ℝ × ℝ → ℝ × ℝ} (x₀ : ℝ × ℝ) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (f (γ t)) t) :
    HasDerivAt (fun t => phi f x₀ (γ t)) (det2 (transDir f x₀) (f (γ t))) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) (f (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (γ t).2) (f (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have := ((h2.sub_const x₀.2).const_mul (transDir f x₀).1).sub
    ((h1.sub_const x₀.1).const_mul (transDir f x₀).2)
  convert this using 1 <;> rfl

/-- **Derivative of the position coordinate along a solution**: `(ψ ∘ γ)' = det (f γ, f x₀)`. -/
lemma hasDerivAt_psi_comp {f : ℝ × ℝ → ℝ × ℝ} (x₀ : ℝ × ℝ) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (f (γ t)) t) :
    HasDerivAt (fun t => psi f x₀ (γ t)) (det2 (f (γ t)) (f x₀)) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) (f (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (γ t).2) (f (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have := ((h1.sub_const x₀.1).mul_const (f x₀).2).sub ((h2.sub_const x₀.2).mul_const (f x₀).1)
  convert this using 1 <;> rfl

end Derivatives

section Position

/-- **A point of the base line between two points of `Σ` lies in `Σ`**: if `φ x = 0` and `ψ x` lies between the
values of `ψ` at two points of `Σ`, then `x ∈ Σ` (the segment between them lies in `Σ`). -/
lemma mem_transversal_of_psi_mem_uIcc {f : ℝ × ℝ → ℝ × ℝ} (x₀ : ℝ × ℝ) (hx₀ : f x₀ ≠ 0) {δ : ℝ}
    {x p q : ℝ × ℝ} (hx : phi f x₀ x = 0) (hp : p ∈ transversal f x₀ δ) (hq : q ∈ transversal f x₀ δ)
    (h : psi f x₀ x ∈ uIcc (psi f x₀ p) (psi f x₀ q)) : x ∈ transversal f x₀ δ := by
  have hN := normSq_pos f x₀ hx₀
  have hs : psi f x₀ x / normSq f x₀ ∈ uIcc (psi f x₀ p / normSq f x₀) (psi f x₀ q / normSq f x₀) := by
    rw [mem_uIcc] at h ⊢
    rcases h with h | h
    · left
      exact ⟨by have := h.1; gcongr, by have := h.2; gcongr⟩
    · right
      exact ⟨by have := h.1; gcongr, by have := h.2; gcongr⟩
  have hseg := chart_mem_segment f x₀ hs
  rw [← eq_chart_of_phi_eq_zero f x₀ hx₀ hx, ← eq_chart_of_phi_eq_zero f x₀ hx₀ hp.2,
    ← eq_chart_of_phi_eq_zero f x₀ hx₀ hq.2] at hseg
  exact segment_subset_transversal f x₀ hp hq hseg

end Position

section Zero

/-- **A real function vanishing at both ends of an interval with positive derivative at both ends vanishes
inside**: if `g a = g b = 0`, `g' a > 0` and `g' b > 0`, then `g` takes positive values just right of `a` and
negative values just left of `b`, so by the intermediate value theorem it vanishes at some point of `(a, b)`. -/
lemma exists_zero_of_pos_deriv {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (ha : g a = 0) (hb : g b = 0) (ha' : 0 < g' a)
    (hb' : 0 < g' b) : ∃ s ∈ Ioo a b, g s = 0 := by
  have h1 : ∃ t₁ ∈ Ioo a b, 0 < g t₁ := by
    have hs := (hg a ⟨le_rfl, hab.le⟩).tendsto_slope
    have hev : ∀ᶠ t in 𝓝[>] a, 0 < slope g a t :=
      (hs.mono_left (nhdsGT_le_nhdsNE a)).eventually (lt_mem_nhds ha')
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT hab)).exists
    refine ⟨t, ht2, ?_⟩
    rw [slope_def_field, ha, sub_zero] at ht1
    exact (div_pos_iff_of_pos_right (sub_pos.2 ht2.1)).1 ht1
  have h2 : ∃ t₂ ∈ Ioo a b, g t₂ < 0 := by
    have hs := (hg b ⟨hab.le, le_rfl⟩).tendsto_slope
    have hev : ∀ᶠ t in 𝓝[<] b, 0 < slope g b t :=
      (hs.mono_left (nhdsLT_le_nhdsNE b)).eventually (lt_mem_nhds hb')
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsLT hab)).exists
    refine ⟨t, ht2, ?_⟩
    rw [slope_def_field, hb, sub_zero] at ht1
    rcases div_pos_iff.1 ht1 with ⟨_, h⟩ | ⟨h, _⟩
    · linarith [ht2.2]
    · exact h
  obtain ⟨t₁, ht₁, hg₁⟩ := h1
  obtain ⟨t₂, ht₂, hg₂⟩ := h2
  have hsub : uIcc t₁ t₂ ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset ht₁ ht₂
  have hcont : ContinuousOn g (uIcc t₁ t₂) := fun t ht =>
    (hg t (Ioo_subset_Icc_self (hsub ht))).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ uIcc (g t₁) (g t₂) := mem_uIcc.2 (Or.inr ⟨hg₂.le, hg₁.le⟩)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcont h0
  exact ⟨s, hsub hs, hs0⟩

end Zero

section Accumulation

/-- **Crossing times of an orbit that never meets `Σ` twice at one point are not bounded**: if the points
`γ (u k) ∈ Σ` of successive crossings are pairwise distinct, the crossing times `u k` have no finite upper bound
(they do not accumulate at a finite time, even at a point of the edge of `Σ`). -/
theorem false_of_bounded_crossing_times {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ}
    {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ)
    (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ)
    (hinj : Function.Injective fun k => psi f x₀ (γ (u k))) {w : ℝ} (hw : ∀ k, u k ≤ w) : False := by
  obtain ⟨L, hL⟩ : ∃ L, Tendsto u atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup hu.monotone ⟨w, by rintro _ ⟨k, rfl⟩; exact hw k⟩⟩
  have hlt : ∀ k, u k < L := fun k =>
    lt_of_lt_of_le (hu (Nat.lt_succ_self k)) (hu.monotone.ge_of_tendsto hL (k + 1))
  have hLγ : HasDerivAt γ (f (γ L)) L := hγ L (hlt 0).le
  have hcont : ContinuousAt γ L := hLγ.continuousAt
  -- the accumulation point is a regular point (backward uniqueness)
  have hz : f (γ L) ≠ 0 := by
    intro hz0
    have hγ' : ∀ t ∈ Icc (u 0) L, HasDerivAt γ (f (γ t)) t := fun t ht => hγ t ht.1
    have hη' : ∀ t ∈ Icc (u 0) L, HasDerivAt (fun _ : ℝ => γ L) (f ((fun _ : ℝ => γ L) t)) t :=
      fun t _ => by
        show HasDerivAt (fun _ : ℝ => γ L) (f (γ L)) t
        rw [hz0]; exact hasDerivAt_const _ _
    have heq := eqOn_of_eq_right hf hγ' hη' rfl
    have h0 : γ (u 0) = γ L := heq ⟨le_rfl, (hlt 0).le⟩
    have h1 : γ (u 1) = γ L := heq ⟨(hu zero_lt_one).le, (hlt 1).le⟩
    have : psi f x₀ (γ (u 0)) = psi f x₀ (γ (u 1)) := by rw [h0, h1]
    exact absurd (hinj (a₁ := 0) (a₂ := 1) this) (by norm_num)
  -- Rolle between two successive crossings: `det (n, f γ) = 0` somewhere in between
  have hrolle : ∀ k, ∃ c ∈ Ioo (u k) (u (k + 1)), det2 (transDir f x₀) (f (γ c)) = 0 := by
    intro k
    have hd : ∀ t ∈ Icc (u k) (u (k + 1)),
        HasDerivAt (fun t => phi f x₀ (γ t)) (det2 (transDir f x₀) (f (γ t))) t :=
      fun t ht => hasDerivAt_phi_comp x₀ (hγ t ((hu.monotone (Nat.zero_le k)).trans ht.1))
    have e1 : phi f x₀ (γ (u k)) = 0 := (hS k).2
    have e2 : phi f x₀ (γ (u (k + 1))) = 0 := (hS (k + 1)).2
    exact exists_hasDerivAt_eq_zero (f' := fun t => det2 (transDir f x₀) (f (γ t)))
      (hu (Nat.lt_succ_self k)) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (e1.trans e2.symm)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
  choose c hcmem hc0 using hrolle
  have hcL : Tendsto c atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL (hL.comp (tendsto_add_atTop_nat 1))
      (fun k => (hcmem k).1.le) (fun k => (hcmem k).2.le)
  have hfc : Continuous fun x : ℝ × ℝ => det2 (transDir f x₀) (f x) := by
    have := hf.continuous
    unfold det2; fun_prop
  have hdet0 : det2 (transDir f x₀) (f (γ L)) = 0 := by
    have h1 : Tendsto (fun k => det2 (transDir f x₀) (f (γ (c k)))) atTop
        (𝓝 (det2 (transDir f x₀) (f (γ L)))) :=
      (hfc.continuousAt.comp hcont).tendsto.comp hcL
    have h2 : Tendsto (fun k => det2 (transDir f x₀) (f (γ (c k)))) atTop (𝓝 0) := by
      simp only [hc0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  -- so `f (γ L)` is a nonzero multiple of the base direction and `(ψ ∘ γ)' ≠ 0` at `L`
  obtain ⟨m, hm⟩ : ∃ m, m = det2 (f (γ L)) (f x₀) := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro hm0
    apply hz
    have e1 : (transDir f x₀).1 * (f (γ L)).2 - (transDir f x₀).2 * (f (γ L)).1 = 0 := hdet0
    have e2 : (f (γ L)).1 * (f x₀).2 - (f (γ L)).2 * (f x₀).1 = 0 := by rw [← hm0, hm]; rfl
    have hN := normSq_pos f x₀ hx₀
    unfold normSq at hN
    simp only [transDir] at e1
    have a0 : (f (γ L)).1 = 0 := by
      have : (f (γ L)).1 * ((f x₀).1 ^ 2 + (f x₀).2 ^ 2) = 0 := by
        linear_combination (f x₀).1 * e1 + (f x₀).2 * e2
      exact (mul_eq_zero.1 this).resolve_right hN.ne'
    have b0 : (f (γ L)).2 = 0 := by
      have : (f (γ L)).2 * ((f x₀).1 ^ 2 + (f x₀).2 ^ 2) = 0 := by
        linear_combination (f x₀).2 * e1 - (f x₀).1 * e2
      exact (mul_eq_zero.1 this).resolve_right hN.ne'
    exact Prod.ext a0 b0
  have hcm : ContinuousAt (fun t => m * det2 (f (γ t)) (f x₀)) L := by
    have h1 : ContinuousAt (fun t => f (γ t)) L := hf.continuous.continuousAt.comp hcont
    unfold det2
    exact continuousAt_const.mul ((h1.fst.mul continuousAt_const).sub (h1.snd.mul continuousAt_const))
  have hpos : ∀ᶠ t in 𝓝 L, 0 < m * det2 (f (γ t)) (f x₀) := by
    have hLpos : 0 < m * det2 (f (γ L)) (f x₀) := by rw [← hm]; exact mul_self_pos.2 hm0
    exact hcm.eventually (lt_mem_nhds hLpos)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hpos
  obtain ⟨k, hk⟩ : ∃ k, L - ε < u k :=
    (hL.eventually (lt_mem_nhds (by linarith : L - ε < L))).exists
  have hab : u k < u (k + 1) := hu (Nat.lt_succ_self k)
  have hnear : ∀ t ∈ Icc (u k) (u (k + 1)), 0 < m * det2 (f (γ t)) (f x₀) := by
    intro t ht
    refine hεP ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hlt (k + 1)]
  have hγk : ∀ t ∈ Icc (u k) (u (k + 1)), HasDerivAt γ (f (γ t)) t := fun t ht =>
    hγ t ((hu.monotone (Nat.zero_le k)).trans ht.1)
  -- `m ψ ∘ γ` is monotone between the two crossings
  have hmono : MonotoneOn (fun t => m * psi f x₀ (γ t)) (Icc (u k) (u (k + 1))) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => m * det2 (f (γ t)) (f x₀))
      (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact ((hasDerivAt_psi_comp x₀ (hγk t ht)).const_mul m).continuousAt.continuousWithinAt
    · exact ((hasDerivAt_psi_comp x₀ (hγk t (interior_subset ht))).const_mul m).hasDerivWithinAt
    · exact (hnear t (interior_subset ht)).le
  -- both crossings go from `φ < 0` to `φ > 0`, so `φ ∘ γ` vanishes strictly between them
  have hdφ : ∀ t ∈ Icc (u k) (u (k + 1)),
      HasDerivAt (fun t => phi f x₀ (γ t)) (det2 (transDir f x₀) (f (γ t))) t :=
    fun t ht => hasDerivAt_phi_comp x₀ (hγk t ht)
  obtain ⟨s, hs, hs0⟩ := exists_zero_of_pos_deriv hab hdφ (hS k).2 (hS (k + 1)).2
    (hδ _ (hS k).1) (hδ _ (hS (k + 1)).1)
  have hsI : s ∈ Icc (u k) (u (k + 1)) := Ioo_subset_Icc_self hs
  have h1 : m * psi f x₀ (γ (u k)) ≤ m * psi f x₀ (γ s) :=
    hmono ⟨le_rfl, hab.le⟩ hsI hs.1.le
  have h2 : m * psi f x₀ (γ s) ≤ m * psi f x₀ (γ (u (k + 1))) :=
    hmono hsI ⟨hab.le, le_rfl⟩ hs.2.le
  have hbetween : psi f x₀ (γ s) ∈ uIcc (psi f x₀ (γ (u k))) (psi f x₀ (γ (u (k + 1)))) := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos'
    · exact mem_uIcc.2 (Or.inr ⟨(mul_le_mul_left_of_neg hneg).1 h2, (mul_le_mul_left_of_neg hneg).1 h1⟩)
    · exact mem_uIcc.2 (Or.inl ⟨le_of_mul_le_mul_left h1 hpos', le_of_mul_le_mul_left h2 hpos'⟩)
  exact hb k s hs
    (mem_transversal_of_psi_mem_uIcc x₀ hx₀ hs0 (hS k) (hS (k + 1)) hbetween)

end Accumulation

section Closed

/-- **The crossings of an orbit with a transversal are constant exactly when the orbit is periodic with period
the first return time**: all crossing points equal `γ (u 0)` if and only if `γ (t + (u 1 − u 0)) = γ t` for all
`t ≥ u 0`. -/
theorem crossings_const_iff_periodic {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ}
    {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ)
    (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ) :
    (∀ k, γ (u k) = γ (u 0)) ↔ ∀ t, u 0 ≤ t → γ (t + (u 1 - u 0)) = γ t := by
  constructor
  · intro h
    have hP : 0 < u 1 - u 0 := sub_pos.2 (hu zero_lt_one)
    refine periodic_of_return hf hγ hP ?_
    rw [show u 0 + (u 1 - u 0) = u 1 by ring]
    exact h 1
  · intro h
    have h1 : γ (u 1) = γ (u 0) := by
      have := h (u 0) le_rfl
      rwa [show u 0 + (u 1 - u 0) = u 1 by ring] at this
    rcases crossings_const_or_strictMono_or_strictAnti hf hx₀ hδ hu hγ hS hb with h' | h' | h'
    · exact h'
    · exact absurd (by simp only [h1]) (h' (zero_lt_one : (0 : ℕ) < 1)).ne
    · exact absurd (by simp only [h1]) (h' (zero_lt_one : (0 : ℕ) < 1)).ne'

/-- **A periodic orbit meets a transversal always at the same point**: if `γ (t + P) = γ t` for all `t ≥ u 0`,
for some period `P > 0` (not necessarily the first return time), then every crossing point equals `γ (u 0)`.
By the monotonicity of the crossings it suffices to exclude a strictly monotone sequence of crossing points:
`γ (u 0 + P) = γ (u 0)` is a crossing, which is some `u j` with `j ≥ 1` (it cannot lie strictly between two
successive crossings, and `false_of_bounded_crossing_times` excludes that all `u k` lie below it), repeating
the point `γ (u 0)`. -/
theorem crossings_const_of_periodic {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ}
    {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ)
    (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ) {P : ℝ} (hP : 0 < P)
    (hper : ∀ t, u 0 ≤ t → γ (t + P) = γ t) : ∀ k, γ (u k) = γ (u 0) := by
  have key : Function.Injective (fun k => psi f x₀ (γ (u k))) → False := by
    intro hinj
    classical
    have hx : γ (u 0 + P) = γ (u 0) := hper (u 0) le_rfl
    by_cases hlt : ∃ k, u 0 + P < u k
    · have hk := Nat.find_spec hlt
      have hk0 : Nat.find hlt ≠ 0 := by
        intro h0
        rw [h0] at hk
        linarith
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hjmin : ¬ u 0 + P < u j := Nat.find_min hlt (by rw [hj]; exact Nat.lt_succ_self j)
      rw [hj] at hk
      have hle : u j ≤ u 0 + P := not_lt.1 hjmin
      have heq : u j = u 0 + P := by
        by_contra hne
        exact hb j (u 0 + P) ⟨lt_of_le_of_ne hle hne, hk⟩ (hx ▸ hS 0)
      have hjj : γ (u j) = γ (u 0) := by rw [heq]; exact hx
      have : psi f x₀ (γ (u j)) = psi f x₀ (γ (u 0)) := by rw [hjj]
      have hj0 : j = 0 := hinj (a₁ := j) (a₂ := 0) this
      rw [hj0] at heq
      linarith
    · push Not at hlt
      exact false_of_bounded_crossing_times hf hx₀ hδ hu hγ hS hb hinj hlt
  rcases crossings_const_or_strictMono_or_strictAnti hf hx₀ hδ hu hγ hS hb with h | h | h
  · exact h
  · exact (key h.injective).elim
  · exact (key h.injective).elim

/-- **The crossings of an orbit with a transversal are constant exactly for a closed orbit**: all crossing points
equal `γ (u 0)` if and only if the solution is periodic from `u 0` on, `γ (t + P) = γ t` for all `t ≥ u 0`,
for some `P > 0`. -/
theorem crossings_const_iff_closed {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ}
    {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ)
    (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ) :
    (∀ k, γ (u k) = γ (u 0)) ↔ ∃ P > 0, ∀ t, u 0 ≤ t → γ (t + P) = γ t := by
  constructor
  · intro h
    exact ⟨u 1 - u 0, sub_pos.2 (hu zero_lt_one),
      (crossings_const_iff_periodic hf hx₀ hδ hu hγ hS hb).1 h⟩
  · rintro ⟨P, hP, hper⟩
    exact crossings_const_of_periodic hf hx₀ hδ hu hγ hS hb hP hper

end Closed

end Lightlike.PlanarDynamics
