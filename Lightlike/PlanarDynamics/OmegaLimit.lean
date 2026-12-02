import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The ω-limit set of a bounded forward orbit

Let `f : E → E` be a `C¹` vector field on a finite-dimensional real normed space `E` (the plane `ℝ × ℝ` for the
Poincaré–Bendixson theorem), and `γ` a **forward solution** of `ẋ = f(x)`: continuous on `[0, ∞)` and with
`γ' (t) = f (γ t)` for `t > 0` (`IsForwardSolution`). By uniqueness of solutions for a `C¹` field, `γ` is the forward
orbit of `p = γ 0`. Its **ω-limit set** is `ω(γ) = ⋂_{T ≥ 0} closure (γ [T, ∞))` (`omegaSet`), which is Mathlib's
`omegaLimit atTop` of the curve (`omegaSet_eq_omegaLimit`).

## Main results

* `omegaSet_nonempty`, `isCompact_omegaSet`, `isConnected_omegaSet`: if the forward orbit is bounded, `ω(γ)` is
  non-empty, compact and connected.
* `omegaSet_invariant`: `ω(γ)` is invariant: through every `q ∈ ω(γ)` there is a solution `η` of `ẋ = f(x)` defined
  on all of `ℝ`, with `η 0 = q` and `η t ∈ ω(γ)` for all `t`.
* `omegaLimit_props`: the four properties together.

The invariance uses a cut-off field `f̃ = χ f`, equal to `f` near the closure of the orbit, with compact support, so
globally Lipschitz and bounded (`exists_cutoff`): its solutions exist on `ℝ` (`exists_global_solution`, from Mathlib's
Picard–Lindelöf theorem on `[-n, n]` and uniqueness), and Grönwall's inequality, forwards and backwards in time,
gives `dist (γ (t + s)) (η s) ≤ dist (γ t) q · e^{K|s|}`, so `η s ∈ ω(γ)`.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

variable {E : Type*} [NormedAddCommGroup E]

/-- A **forward solution** of `ẋ = f(x)`: continuous on `[0, ∞)`, with derivative `f (γ t)` at every `t > 0`. -/
structure IsForwardSolution [NormedSpace ℝ E] (f : E → E) (γ : ℝ → E) : Prop where
  /-- Continuity on `[0, ∞)`. -/
  continuousOn : ContinuousOn γ (Ici 0)
  /-- The differential equation for positive times. -/
  hasDerivAt : ∀ t, 0 < t → HasDerivAt γ (f (γ t)) t

/-- The **ω-limit set** `⋂_{T ≥ 0} closure (γ [T, ∞))` of a curve. -/
def omegaSet (γ : ℝ → E) : Set E := ⋂ T ∈ Ici (0 : ℝ), closure (γ '' Ici T)

lemma mem_omegaSet {γ : ℝ → E} {q : E} :
    q ∈ omegaSet γ ↔ ∀ T, 0 ≤ T → ∀ ε > 0, ∃ t, T ≤ t ∧ dist (γ t) q < ε := by
  simp only [omegaSet, mem_iInter, mem_Ici, Metric.mem_closure_iff, mem_image]
  constructor
  · intro h T hT ε hε
    obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := h T hT ε hε
    exact ⟨t, ht, by rwa [dist_comm]⟩
  · intro h T hT ε hε
    obtain ⟨t, ht, hd⟩ := h T hT ε hε
    exact ⟨_, ⟨t, ht, rfl⟩, by rwa [dist_comm]⟩

/-- **`ω(γ)` is Mathlib's `omegaLimit atTop`** of the curve, seen as a flow on a one-point space. -/
theorem omegaSet_eq_omegaLimit (γ : ℝ → E) :
    omegaSet γ = omegaLimit atTop (fun t (_ : Unit) => γ t) univ := by
  ext q
  rw [mem_omegaSet, mem_omegaLimit_iff_frequently]
  constructor
  · intro h n hn
    rw [frequently_atTop]
    intro T
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
    obtain ⟨t, ht, hd⟩ := h (max T 0) (le_max_right _ _) ε hε
    exact ⟨t, le_trans (le_max_left _ _) ht, ⟨(), mem_univ _, hball (by rwa [mem_ball])⟩⟩
  · intro h T _ ε hε
    obtain ⟨t, ht, u, -, hu⟩ := frequently_atTop.1 (h (ball q ε) (ball_mem_nhds q hε)) T
    exact ⟨t, ht, by rwa [mem_preimage, mem_ball] at hu⟩

section Topology

variable {γ : ℝ → E}

lemma omegaSet_subset_closure : omegaSet γ ⊆ closure (γ '' Ici 0) :=
  biInter_subset_of_mem (mem_Ici.2 le_rfl)

omit [NormedAddCommGroup E] in
lemma image_Ici_mono {S T : ℝ} (h : S ≤ T) : γ '' Ici T ⊆ γ '' Ici S :=
  image_mono (Ici_subset_Ici.2 h)

lemma omegaSet_eq_iInter (γ : ℝ → E) :
    omegaSet γ = ⋂ T : Ici (0 : ℝ), closure (γ '' Ici (T : ℝ)) := by
  simp [omegaSet, iInter_subtype]

lemma directed_tails (γ : ℝ → E) {P : Set E} :
    Directed (· ⊇ ·) fun T : Ici (0 : ℝ) => closure (γ '' Ici (T : ℝ)) \ P := by
  intro S T
  refine ⟨⟨max S T, mem_Ici.2 (le_trans (mem_Ici.1 S.2) (le_max_left _ _))⟩, ?_, ?_⟩ <;>
    exact sdiff_subset_sdiff_left (closure_mono (image_Ici_mono (by simp)))

lemma isConnected_closure_tail (hγ : ContinuousOn γ (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IsConnected (closure (γ '' Ici T)) :=
  ((isConnected_Ici).image γ (hγ.mono (Ici_subset_Ici.2 hT))).closure

variable [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma isCompact_closure_tail (hb : Bornology.IsBounded (γ '' Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (closure (γ '' Ici T)) :=
  (hb.subset (image_Ici_mono hT)).isCompact_closure

/-- **`ω(γ)` is compact** for a bounded orbit. -/
theorem isCompact_omegaSet (hb : Bornology.IsBounded (γ '' Ici 0)) : IsCompact (omegaSet γ) :=
  (isCompact_closure_tail hb le_rfl).of_isClosed_subset
    (isClosed_biInter fun _ _ => isClosed_closure) omegaSet_subset_closure

/-- **`ω(γ)` is non-empty** for a bounded orbit of a curve continuous on `[0, ∞)`. -/
theorem omegaSet_nonempty (hb : Bornology.IsBounded (γ '' Ici 0)) :
    (omegaSet γ).Nonempty := by
  have : omegaSet γ = ⋂ T : Ici (0 : ℝ), closure (γ '' Ici (T : ℝ)) := by
    simp [omegaSet, iInter_subtype]
  rw [this]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
  · intro S T
    refine ⟨⟨max S T, mem_Ici.2 (le_trans (mem_Ici.1 S.2) (le_max_left _ _))⟩, ?_, ?_⟩ <;>
      exact closure_mono (image_Ici_mono (by simp))
  · exact fun T => ((nonempty_Ici).image γ).closure
  · exact fun T => isCompact_closure_tail hb T.2
  · exact fun _ => isClosed_closure

/-- **`ω(γ)` is connected** for a bounded orbit: a decreasing intersection of compact connected sets. -/
theorem isConnected_omegaSet (hγ : ContinuousOn γ (Ici 0)) (hb : Bornology.IsBounded (γ '' Ici 0)) :
    IsConnected (omegaSet γ) := by
  refine ⟨omegaSet_nonempty hb, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hcov hdisj
  have hωc : IsClosed (omegaSet γ) := (isCompact_omegaSet hb).isClosed
  by_cases hA0 : (omegaSet γ ∩ A).Nonempty
  swap
  · right; intro x hx
    exact (hcov hx).resolve_left fun h => hA0 ⟨x, hx, h⟩
  by_cases hB0 : (omegaSet γ ∩ B).Nonempty
  swap
  · left; intro x hx
    exact (hcov hx).resolve_right fun h => hB0 ⟨x, hx, h⟩
  exfalso
  have hdis : Disjoint (omegaSet γ ∩ A) (omegaSet γ ∩ B) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hx, ha⟩, -, hb'⟩
    have : x ∈ omegaSet γ ∩ (A ∩ B) := ⟨hx, ha, hb'⟩
    rwa [hdisj] at this
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation (hωc.inter hA) (hωc.inter hB) hdis
  obtain ⟨a, haω, haA⟩ := hA0
  obtain ⟨b, hbω, hbB⟩ := hB0
  -- every tail closure leaves `U ∪ V`
  have hne : ∀ T : Ici (0 : ℝ), (closure (γ '' Ici (T : ℝ)) \ (U ∪ V)).Nonempty := by
    intro T
    by_contra h0
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h0
    have hmem : ∀ x ∈ omegaSet γ, x ∈ closure (γ '' Ici (T : ℝ)) := fun x hx =>
      (omegaSet_eq_iInter γ ▸ hx : x ∈ ⋂ T : Ici (0 : ℝ), _) |> mem_iInter.1 <| T
    rcases (isConnected_closure_tail hγ T.2).isPreconnected.subset_or_subset hU hV hUV h0 with h | h
    · exact Set.disjoint_left.1 hUV (h (hmem b hbω)) (hBV ⟨hbω, hbB⟩)
    · exact Set.disjoint_left.1 hUV (hAU ⟨haω, haA⟩) (h (hmem a haω))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (directed_tails γ) hne (fun T => (isCompact_closure_tail hb T.2).diff (hU.union hV))
    (fun _ => isClosed_closure.sdiff (hU.union hV))
  have hxω : x ∈ omegaSet γ := by
    rw [omegaSet_eq_iInter]; exact mem_iInter.2 fun T => (mem_iInter.1 hx T).1
  have hxn : x ∉ U ∪ V := (mem_iInter.1 hx ⟨0, mem_Ici.2 le_rfl⟩).2
  rcases hcov hxω with h | h
  · exact hxn (Or.inl (hAU ⟨hxω, h⟩))
  · exact hxn (Or.inr (hBV ⟨hxω, h⟩))

end Topology

section Invariance

open scoped NNReal

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A cut-off of a `C¹` field**: a field `g`, globally Lipschitz and bounded, equal to `f` on a closed ball. -/
lemma exists_cutoff {f : E → E} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ (g : E → E) (K L : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ L) ∧
      ∀ x ∈ closedBall (0 : E) R, g x = f x := by
  let χ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hg : ContDiff ℝ 1 fun x => χ x • f x := χ.contDiff.smul hf
  have hs : HasCompactSupport fun x => χ x • f x := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuous hg.continuous
  refine ⟨fun x => χ x • f x, K, ⟨max L 0, le_max_right _ _⟩, hK, fun x => (hL x).trans (le_max_left _ _),
    fun x hx => ?_⟩
  have : χ x = 1 := χ.one_of_mem_closedBall (closedBall_subset_closedBall (show R ≤ max R 0 + 1 by linarith [le_max_left R 0]) hx)
  show χ x • f x = f x
  rw [this, one_smul]

/-- **Global solutions of a globally Lipschitz, bounded field**: Picard–Lindelöf on `[-(n+1), n+1]` for every `n`,
glued by uniqueness. -/
lemma exists_global_solution {g : E → E} {K L : ℝ≥0} (hK : LipschitzWith K g) (hL : ∀ x, ‖g x‖ ≤ L)
    (x₀ : E) : ∃ η : ℝ → E, η 0 = x₀ ∧ ∀ t, HasDerivAt η (g (η t)) t := by
  have hP : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
      HasDerivWithinAt α (g (α t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := by
    intro n
    have h0 : (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨by linarith [n.cast_nonneg (α := ℝ)],
      by linarith [n.cast_nonneg (α := ℝ)]⟩
    have hPL : IsPicardLindelof (fun _ => g) (⟨0, h0⟩ : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) x₀
        (L * ((n : ℝ≥0) + 1)) 0 L K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hL x
        mul_max_le := by simp }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hP
  -- the solutions on `[-(n+1), n+1]` agree where both are defined
  have hint : ∀ n : ℕ, ∀ t, |t| < (n : ℝ) + 1 → HasDerivAt (α n) (g (α n t)) t := by
    intro n t ht
    have ht' := abs_lt.1 ht
    exact (hα n t ⟨ht'.1.le, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  have hcons : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => g) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => (hα m t ht).continuousWithinAt) (fun t ht => hint m t (abs_lt.2 ⟨ht.1, ht.2⟩))
      (fun _ _ => mem_univ _) (fun t ht => ((hα n t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono
        (Icc_subset_Icc (by linarith) (by linarith))).continuousWithinAt)
      (fun t ht => hint n t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (fun _ _ => mem_univ _)
      (by rw [hα0, hα0])
  have hagree : ∀ m n : ℕ, ∀ t, |t| ≤ (m : ℝ) + 1 → |t| ≤ (n : ℝ) + 1 → α m t = α n t := by
    intro m n t hm hn
    rcases le_total m n with h | h
    · exact hcons m n h (abs_le.1 hm)
    · exact (hcons n m h (abs_le.1 hn)).symm
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [hα0], fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1
  have hN : |t| < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil |t|]
  have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α N := by
    have : ∀ᶠ s in 𝓝 t, |s| < (N : ℝ) := (continuous_abs.tendsto t).eventually (gt_mem_nhds hN)
    filter_upwards [this] with s hs
    exact hagree _ _ s (by linarith [Nat.le_ceil |s|]) (by linarith)
  have hd := hint N t (by linarith)
  have e : α ⌈|t|⌉₊ t = α N t := hev.eq_of_nhds
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  show g (α N t) = g (α ⌈|t|⌉₊ t)
  rw [e]

/-- **`ω(γ)` is invariant**: through every `q ∈ ω(γ)` there is a solution of `ẋ = f(x)` on all of `ℝ` that stays
in `ω(γ)`. -/
theorem omegaSet_invariant {f : E → E} (hf : ContDiff ℝ 1 f) {γ : ℝ → E} (hγ : IsForwardSolution f γ)
    (hb : Bornology.IsBounded (γ '' Ici 0)) {q : E} (hq : q ∈ omegaSet γ) :
    ∃ η : ℝ → E, η 0 = q ∧ ∀ t, HasDerivAt η (f (η t)) t ∧ η t ∈ omegaSet γ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hωR : omegaSet γ ⊆ closedBall 0 R :=
    omegaSet_subset_closure.trans (isClosed_closedBall.closure_subset_iff.2 hR)
  obtain ⟨g, K, L, hK, hL, hgf⟩ := exists_cutoff hf R
  have hγg : ∀ t, 0 < t → HasDerivAt γ (g (γ t)) t := fun t ht => by
    rw [hgf _ (hR ⟨t, mem_Ici.2 ht.le, rfl⟩)]; exact hγ.hasDerivAt t ht
  obtain ⟨η, hη0, hη⟩ := exists_global_solution hK hL q
  have key : ∀ s, η s ∈ omegaSet γ := by
    intro s
    rw [mem_omegaSet]
    intro T hT ε hε
    set δ := ε / (2 * Real.exp (K * |s|))
    have hδ : 0 < δ := by positivity
    obtain ⟨t', ht', hd⟩ := mem_omegaSet.1 hq (T + |s| + 1) (by positivity) δ hδ
    have hbound : δ * Real.exp (K * |s|) < ε := by
      have : δ * Real.exp (K * |s|) = ε / 2 := by
        simp only [δ]; field_simp
      linarith
    refine ⟨t' + s, by linarith [neg_abs_le s], ?_⟩
    rcases le_total 0 s with hs | hs
    · have := dist_le_of_trajectories_ODE (v := fun _ => g) (K := K) (a := 0) (b := s) (δ := δ)
        (f := fun u => γ (t' + u)) (g := η) (fun _ => hK)
        (fun u hu => ((hγg (t' + u) (by linarith [hu.1, abs_nonneg s])).comp_const_add t' u
          |>.continuousAt).continuousWithinAt)
        (fun u hu => ((hγg (t' + u) (by linarith [hu.1, abs_nonneg s])).comp_const_add t' u).hasDerivWithinAt)
        (fun u _ => (hη u).continuousAt.continuousWithinAt) (fun u _ => (hη u).hasDerivWithinAt)
        (by simpa [hη0] using hd.le) s ⟨hs, le_rfl⟩
      rw [sub_zero] at this
      exact lt_of_le_of_lt this (by rwa [abs_of_nonneg hs] at hbound)
    · have := dist_le_of_trajectories_ODE (v := fun _ => -g) (K := K) (a := 0) (b := -s) (δ := δ)
        (f := fun u => γ (t' - u)) (g := fun u => η (0 - u)) (fun _ => hK.neg)
        (fun u hu => ((hγg (t' - u) (by linarith [hu.2, neg_abs_le s])).comp_const_sub t' u
          |>.continuousAt).continuousWithinAt)
        (fun u hu => ((hγg (t' - u) (by linarith [hu.2, neg_abs_le s])).comp_const_sub t' u).hasDerivWithinAt)
        (fun u _ => ((hη (0 - u)).comp_const_sub 0 u).continuousAt.continuousWithinAt)
        (fun u _ => ((hη (0 - u)).comp_const_sub 0 u).hasDerivWithinAt)
        (by simpa [hη0] using hd.le) (-s) ⟨by linarith, le_rfl⟩
      simp only [sub_neg_eq_add, zero_add, sub_zero] at this
      exact lt_of_le_of_lt this (by rwa [abs_of_nonpos hs] at hbound)
  refine ⟨η, hη0, fun t => ⟨?_, key t⟩⟩
  rw [← hgf _ (hωR (key t))]
  exact hη t

/-- **The ω-limit set of a bounded forward orbit** of a `C¹` field is non-empty, compact, connected and invariant. -/
theorem omegaLimit_props {f : E → E} (hf : ContDiff ℝ 1 f) {γ : ℝ → E} (hγ : IsForwardSolution f γ)
    (hb : Bornology.IsBounded (γ '' Ici 0)) :
    (omegaSet γ).Nonempty ∧ IsCompact (omegaSet γ) ∧ IsConnected (omegaSet γ) ∧
      ∀ q ∈ omegaSet γ, ∃ η : ℝ → E, η 0 = q ∧ ∀ t, HasDerivAt η (f (η t)) t ∧ η t ∈ omegaSet γ :=
  ⟨omegaSet_nonempty hb, isCompact_omegaSet hb, isConnected_omegaSet hγ.continuousOn hb,
    fun _ hq => omegaSet_invariant hf hγ hb hq⟩

end Invariance

/-- **Non-vacuity** in the plane: for `ẋ = −x` the orbit `e^{−t} p` is a bounded forward solution, so its ω-limit set
has the four properties. -/
example (p : ℝ × ℝ) :
    let γ : ℝ → ℝ × ℝ := fun t => Real.exp (-t) • p
    (omegaSet γ).Nonempty ∧ IsCompact (omegaSet γ) ∧ IsConnected (omegaSet γ) ∧
      ∀ q ∈ omegaSet γ, ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧ ∀ t, HasDerivAt η (-(η t)) t ∧ η t ∈ omegaSet γ := by
  intro γ
  have hsol : IsForwardSolution (fun x : ℝ × ℝ => -x) γ :=
    { continuousOn := (Real.continuous_exp.comp continuous_neg).smul continuous_const |>.continuousOn
      hasDerivAt := fun t _ => by
        have := ((hasDerivAt_neg t).exp).smul_const p
        convert this using 1
        simp [γ, neg_smul] }
  have hb : Bornology.IsBounded (γ '' Ici 0) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := ‖p‖)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by simpa using ht))
  exact omegaLimit_props (f := fun x : ℝ × ℝ => -x) contDiff_neg hsol hb

end Lightlike.PlanarDynamics
