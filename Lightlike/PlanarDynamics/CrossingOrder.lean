import Lightlike.PlanarDynamics.CrossingNear
import Lightlike.PlanarDynamics.OmegaLimit

/-!
# The order of all crossings, and a transversal meets an ω-limit set at most once

`crossings_monotone` orders three *successive* crossings of an orbit with a transversal. Here any three crossing
times `a ≤ b ≤ c` (with other crossings between them) are ordered weakly along the transversal:
`0 ≤ (ψ (γ b) − ψ (γ a)) (ψ (γ c) − ψ (γ b))` (`crossings_between`). The crossings in `[a, c]` are finitely many
(`finite_crossings`); in their sorted list every step that moves has the sign of the first step that moves
(`crossings_monotone`), so the two differences have the same sign (`between_of_chain`).

As a consequence a transversal meets the ω-limit set of a bounded forward orbit in at most one point
(`omegaSet_inter_transversal_subsingleton`): two points of it would be approached by crossings in the order near the
first, near the second, near the first again (`exists_crossing_near`), against the order. This is a step of the
Poincaré–Bendixson theorem.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

/-- **A chain whose moving steps keep their sign**: if each step `p (k + 1) − p k` that is not zero has the sign of the
next one, then any two later differences `p j − p i`, `p l − p j` (`i ≤ j ≤ l ≤ n`) have product `≥ 0`. -/
lemma between_of_chain {p : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ k, k + 1 < n → p (k + 1) ≠ p k → 0 < (p (k + 1) - p k) * (p (k + 2) - p (k + 1)))
    {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ n) : 0 ≤ (p j - p i) * (p l - p j) := by
  set d : ℕ → ℝ := fun k => p (k + 1) - p k with hd
  -- any two steps have product `≥ 0`
  have hpair : ∀ k < n, ∀ m < n, 0 ≤ d k * d m := by
    by_cases hz : ∃ k, k < n ∧ d k ≠ 0
    · classical
      set k0 := Nat.find hz
      obtain ⟨hk0n, hk0⟩ := Nat.find_spec hz
      have hlow : ∀ k < k0, k < n → d k = 0 := fun k hk hkn => by
        by_contra h; exact Nat.find_min hz hk ⟨hkn, h⟩
      have hpos : ∀ m, k0 ≤ m → m < n → 0 < d k0 * d m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => intro _; exact mul_self_pos.2 hk0
        | succ m hm ih =>
          intro hmn
          have ih' := ih (by omega)
          have hdm : d m ≠ 0 := fun h => by rw [h, mul_zero] at ih'; exact lt_irrefl _ ih'
          have h2 : 0 < d m * d (m + 1) := hstep m hmn (fun h => hdm (by simp only [hd, h, sub_self]))
          have h3 := mul_pos ih' h2
          rw [show d k0 * d m * (d m * d (m + 1)) = d m ^ 2 * (d k0 * d (m + 1)) by ring] at h3
          exact pos_of_mul_pos_right h3 (sq_nonneg _)
      intro k hk m hm
      by_cases hk' : k < k0
      · rw [hlow k hk' hk, zero_mul]
      by_cases hm' : m < k0
      · rw [hlow m hm' hm, mul_zero]
      have h3 := mul_pos (hpos k (by omega) hk) (hpos m (by omega) hm)
      rw [show d k0 * d k * (d k0 * d m) = d k0 ^ 2 * (d k * d m) by ring] at h3
      exact (pos_of_mul_pos_right h3 (sq_nonneg _)).le
    · push Not at hz
      intro k hk m hm
      rw [hz k hk, zero_mul]
  -- telescoping
  have htel : ∀ i j, i ≤ j → p j - p i = ∑ k ∈ Finset.Ico i j, d k := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ← ih]; simp only [hd]; ring
  rw [htel i j hij, htel j l hjl, Finset.sum_mul_sum]
  refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun m hm => hpair k ?_ m ?_
  · have := Finset.mem_Ico.1 hk; omega
  · have := Finset.mem_Ico.1 hm; omega

/-- **Any three crossings are ordered along the transversal**: for crossing times `a ≤ b ≤ c` of a solution with the
transversal of radius `δ' < δ`, `ψ (γ b)` lies weakly between `ψ (γ a)` and `ψ (γ c)`. -/
theorem crossings_between {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ δ' : ℝ} (hf : ContDiff ℝ 1 f) (hx₀ : f x₀ ≠ 0)
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) (hδ' : δ' < δ) {γ : ℝ → ℝ × ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hγ : ∀ t ∈ Icc a c, HasDerivAt γ (f (γ t)) t)
    (ha : γ a ∈ transversal f x₀ δ') (hb : γ b ∈ transversal f x₀ δ') (hc : γ c ∈ transversal f x₀ δ') :
    0 ≤ (psi f x₀ (γ b) - psi f x₀ (γ a)) * (psi f x₀ (γ c) - psi f x₀ (γ b)) := by
  have hδ'' : ∀ x ∈ ball x₀ δ', 0 < det2 (transDir f x₀) (f x) := fun x hx => hδ x (ball_subset_ball hδ'.le hx)
  have hC := finite_crossings hδ hδ' hγ
  set s := hC.toFinset
  set N := s.card
  set e := s.orderEmbOfFin rfl
  set u : ℕ → ℝ := fun k => if h : k < N then e ⟨k, h⟩ else c with hu
  have hue : ∀ k (h : k < N), u k = e ⟨k, h⟩ := fun k h => by simp only [hu, h, ↓reduceDIte]
  have hus : ∀ k < N, u k ∈ Icc a c ∧ γ (u k) ∈ transversal f x₀ δ' := fun k h => by
    rw [hue k h]; exact hC.mem_toFinset.1 (s.orderEmbOfFin_mem rfl _)
  have hsurj : ∀ t ∈ Icc a c, γ t ∈ transversal f x₀ δ' → ∃ k < N, u k = t := by
    intro t ht hγt
    have : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hC.mem_toFinset.2 ⟨ht, hγt⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    exact ⟨k, hk, hue k hk⟩
  have hlt : ∀ k m, k < N → m < N → (u k < u m ↔ k < m) := fun k m hk hm => by
    rw [hue k hk, hue m hm, e.lt_iff_lt, Fin.mk_lt_mk]
  have hle : ∀ k m, k < N → m < N → (u k ≤ u m ↔ k ≤ m) := fun k m hk hm => by
    rw [hue k hk, hue m hm, e.le_iff_le, Fin.mk_le_mk]
  obtain ⟨ia, hia, hua⟩ := hsurj a ⟨le_rfl, hab.trans hbc⟩ ha
  obtain ⟨ib, hib, hub⟩ := hsurj b ⟨hab, hbc⟩ hb
  obtain ⟨ic, hic, huc⟩ := hsurj c ⟨hab.trans hbc, le_rfl⟩ hc
  have h1 : ia ≤ ib := (hle ia ib hia hib).1 (by rw [hua, hub]; exact hab)
  have h2 : ib ≤ ic := (hle ib ic hib hic).1 (by rw [hub, huc]; exact hbc)
  set p : ℕ → ℝ := fun k => psi f x₀ (γ (u k)) with hp
  have hstep : ∀ k, k + 1 < N - 1 → p (k + 1) ≠ p k → 0 < (p (k + 1) - p k) * (p (k + 2) - p (k + 1)) := by
    intro k hk hne
    have hk0 : k < N := by omega
    have hk1 : k + 1 < N := by omega
    have hk2 : k + 2 < N := by omega
    have h01 : u k < u (k + 1) := (hlt _ _ hk0 hk1).2 (by omega)
    have h12 : u (k + 1) < u (k + 2) := (hlt _ _ hk1 hk2).2 (by omega)
    have hgap : ∀ m, ∀ t ∈ Ioo (u m) (u (m + 1)), m + 1 < N → γ t ∉ transversal f x₀ δ' := by
      intro m t ht hm hγt
      have hm0 : m < N := by omega
      have htac : t ∈ Icc a c := ⟨(hus m hm0).1.1.trans ht.1.le, ht.2.le.trans (hus (m + 1) hm).1.2⟩
      obtain ⟨j, hj, rfl⟩ := hsurj t htac hγt
      have := (hlt m j hm0 hj).1 ht.1
      have := (hlt j (m + 1) hj hm).1 ht.2
      omega
    refine crossings_monotone hf hx₀ hδ'' h01 h12 (fun t ht => hγ t ⟨(hus k hk0).1.1.trans ht.1,
      ht.2.trans (hus (k + 2) hk2).1.2⟩) (hus k hk0).2 (hus (k + 1) hk1).2 (hus (k + 2) hk2).2
      (fun t ht => hgap k t ht hk1) (fun t ht => hgap (k + 1) t ht hk2) (fun h => hne ?_)
    simp only [hp, h]
  have := between_of_chain hstep h1 h2 (by omega : ic ≤ N - 1)
  simp only [hp, hua, hub, huc] at this
  exact this

/-- **A transversal meets the ω-limit set of a bounded forward orbit in at most one point.** For a C¹ planar field,
a forward solution `γ` with bounded range and the transversal of radius `δ' < δ` at a regular point. -/
theorem omegaSet_inter_transversal_subsingleton {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ δ' : ℝ}
    (hf : ContDiff ℝ 1 f) (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x))
    (hδ' : δ' < δ) {γ : ℝ → ℝ × ℝ} (hγ : IsForwardSolution f γ)
    (hb : Bornology.IsBounded (γ '' Ici 0)) : (omegaSet γ ∩ transversal f x₀ δ').Subsingleton := by
  rintro y₁ ⟨hy₁, hs₁⟩ y₂ ⟨hy₂, hs₂⟩
  by_contra hne
  have hψ : psi f x₀ y₁ ≠ psi f x₀ y₂ := fun h => hne (by
    rw [eq_chart_of_phi_eq_zero f x₀ hx₀ hs₁.2, eq_chart_of_phi_eq_zero f x₀ hx₀ hs₂.2, h])
  set D := |psi f x₀ y₁ - psi f x₀ y₂|
  have hD : 0 < D := abs_pos.2 (sub_ne_zero.2 hψ)
  set L := |(f x₀).1| + |(f x₀).2|
  have hL : 0 ≤ L := by positivity
  set ε := D / (4 * (L + 1))
  have hε : 0 < ε := by positivity
  have hLε : L * ε ≤ D / 4 := by
    simp only [ε]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- a speed bound on the orbit
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ'' : ∀ x ∈ ball x₀ δ', 0 < det2 (transDir f x₀) (f x) := fun x hx => hδ x (ball_subset_ball hδ'.le hx)
  -- crossings near a point of `ω(γ) ∩ Σ'` after any time
  have hnear : ∀ y ∈ omegaSet γ, y ∈ transversal f x₀ δ' → ∀ T₀, 0 < T₀ →
      ∃ s, T₀ ≤ s ∧ γ s ∈ transversal f x₀ δ' ∧ |psi f x₀ (γ s) - psi f x₀ y| ≤ D / 4 := by
    intro y hy hys T₀ hT₀
    obtain ⟨ρ, hρ, T, hT, H⟩ := exists_crossing_near hf.continuous hδ'' hys hM' hε
    obtain ⟨t, ht, hdist⟩ := mem_omegaSet.1 hy (T₀ + T) (by linarith) ρ hρ
    obtain ⟨s, hs, hsS, hsd⟩ := H γ t (fun s hs => ⟨hγ.hasDerivAt s (by linarith [hs.1]),
      le_trans (hM _ (subset_closure ⟨s, mem_Ici.2 (by linarith [hs.1]), rfl⟩)) (le_max_left _ _)⟩) hdist
    refine ⟨s, by linarith [hs.1], hsS, ?_⟩
    calc |psi f x₀ (γ s) - psi f x₀ y| ≤ L * dist (γ s) y := abs_psi_sub_le f x₀ _ _
      _ ≤ L * ε := mul_le_mul_of_nonneg_left hsd.le hL
      _ ≤ D / 4 := hLε
  obtain ⟨sa, hsa, haS, ha⟩ := hnear y₁ hy₁ hs₁ 1 one_pos
  obtain ⟨sb, hsb, hbS, hb'⟩ := hnear y₂ hy₂ hs₂ sa (by linarith)
  obtain ⟨sc, hsc, hcS, hc⟩ := hnear y₁ hy₁ hs₁ sb (by linarith)
  have hord := crossings_between hf hx₀ hδ hδ' hsb hsc (fun t ht => hγ.hasDerivAt t (by linarith [ht.1])) haS hbS
    hcS
  rw [abs_le] at ha hb' hc
  rcases lt_or_gt_of_ne hψ with h | h
  · have hDe : D = psi f x₀ y₂ - psi f x₀ y₁ := by
      show |psi f x₀ y₁ - psi f x₀ y₂| = _
      rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    have hx : 0 < psi f x₀ (γ sb) - psi f x₀ (γ sa) := by linarith
    have hz : psi f x₀ (γ sc) - psi f x₀ (γ sb) < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg hx hz]
  · have hDe : D = psi f x₀ y₁ - psi f x₀ y₂ := abs_of_pos (by linarith)
    have hx : psi f x₀ (γ sb) - psi f x₀ (γ sa) < 0 := by linarith
    have hz : 0 < psi f x₀ (γ sc) - psi f x₀ (γ sb) := by linarith
    linarith [mul_neg_of_neg_of_pos hx hz]

end Lightlike.PlanarDynamics
