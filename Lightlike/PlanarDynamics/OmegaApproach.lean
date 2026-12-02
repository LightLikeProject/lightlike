import Lightlike.PlanarDynamics.OmegaLimit
import Mathlib.Topology.Sequences

/-!
# A bounded forward orbit approaches its ω-limit set

For a curve `γ` with bounded range on `[0, ∞)`, the distance from `γ t` to the ω-limit set `ω(γ)` tends to `0`
(`tendsto_infDist_omegaSet`): otherwise a sequence of times `t_n → ∞` keeps `γ t_n` at distance `≥ ε` from `ω(γ)`, a
subsequence converges by compactness, and its limit lies in `ω(γ)`. This is the convergence part of the
Poincaré–Bendixson theorem.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A bounded forward orbit approaches its ω-limit set**: `dist (γ t, ω(γ)) → 0` as `t → ∞`. -/
theorem tendsto_infDist_omegaSet {γ : ℝ → E} (hb : Bornology.IsBounded (γ '' Ici 0)) :
    Tendsto (fun t => infDist (γ t) (omegaSet γ)) atTop (𝓝 0) := by
  have hne := omegaSet_nonempty hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  rw [not_eventually] at h
  -- times `t n ≥ n` with `γ (t n)` at distance `≥ ε` from `ω(γ)`
  have h' : ∀ n : ℕ, ∃ t, (n : ℝ) ≤ t ∧ ε ≤ infDist (γ t) (omegaSet γ) := by
    intro n
    obtain ⟨t, ht, htd⟩ := (frequently_atTop.1 h) n
    refine ⟨t, ht, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at htd
    exact not_lt.1 htd
  choose t ht htd using h'
  have hK : IsCompact (closure (γ '' Ici 0)) := hb.isCompact_closure
  have hmem : ∀ n, γ (t n) ∈ closure (γ '' Ici 0) := fun n =>
    subset_closure ⟨t n, le_trans (Nat.cast_nonneg n) (ht n), rfl⟩
  obtain ⟨q, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  -- the limit is in `ω(γ)`
  have hq : q ∈ omegaSet γ := by
    rw [mem_omegaSet]
    intro T _ ε' hε'
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε' hε'
    obtain ⟨n, hn⟩ := exists_nat_ge T
    refine ⟨t (φ (max N n)), ?_, hN _ (le_max_left _ _)⟩
    calc T ≤ n := hn
      _ ≤ (max N n : ℕ) := by exact_mod_cast le_max_right N n
      _ ≤ φ (max N n) := by exact_mod_cast hφ.id_le _
      _ ≤ t (φ (max N n)) := ht _
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  have h1 := htd (φ N)
  have h2 := infDist_le_dist_of_mem (x := γ (t (φ N))) hq
  have h3 : dist (γ (t (φ N))) q < ε := hN N le_rfl
  linarith

end Lightlike.PlanarDynamics
