import Lightlike.Gauge.Connection.Transport

/-!
# Parallel transport along a piecewise `C¹` path

Svetlichny, *Preparation for Gauge Theory*, arXiv:math-ph/9902027v1, p. 40: parallel transport along a curve `x(t)`
solves `df/dt = -Γ(x(t), f) dx/dt`. Here the curve is a piecewise `C¹` map `γ : [0, 1] → E` (`PiecewiseC1`) and the
transport is a solution `U` of `U' = -A(γ t)(γ' t) U`, `U 0 = 1` (`IsPathTransport`). At the finitely many break points
`γ'` jumps, so the equation is asked with right derivatives (`γ'` the right derivative of `γ`) and `U` continuous; off
the break points this is the ordinary equation.

* `IsLinSol a c d U`: `U` is continuous on `[c, d]` and has right derivative `-(a t) (U t)` at every `t ∈ [c, d)`.
  `IsLinSol.glue` joins two solutions; `exists_isLinSol` solves the equation on any interval for a continuous
  coefficient (Picard–Lindelöf on short steps, Mathlib's `IsPicardLindelof`, then gluing).
* `exists_pathTransport`, `pathTransport_unique`: the transport along a piecewise `C¹` path exists and is unique on
  `[0, 1]` (Mathlib's `ODE_solution_unique_of_mem_Icc_right`).
* `IsSegmentTransport.isPathTransport`: along the segment `t ↦ x + t ξ` the segment transport of `Transport.lean` is
  the path transport.
* `pathTransport_trans`: the transport along a concatenation `pathConcat γ₁ γ₂` is `U₂(1) U₁(1)`.
-/

open Set Metric NNReal Filter Topology

noncomputable section

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]

/-! ### The linear equation `U' = -a U` with right derivatives -/

/-- `U` solves `U' = -a U` on `[c, d]`: `U` is continuous on `[c, d]` and has right derivative `-(a t * U t)` at
every `t ∈ [c, d)`. -/
def IsLinSol (a : ℝ → 𝔄) (c d : ℝ) (U : ℝ → 𝔄) : Prop :=
  ContinuousOn U (Icc c d) ∧ ∀ t ∈ Ico c d, HasDerivWithinAt U (-(a t * U t)) (Ici t) t

lemma IsLinSol.congr_coef {a a' : ℝ → 𝔄} {c d : ℝ} {U : ℝ → 𝔄} (h : IsLinSol a c d U)
    (heq : EqOn a a' (Ico c d)) : IsLinSol a' c d U :=
  ⟨h.1, fun t ht => by rw [← heq ht]; exact h.2 t ht⟩

lemma IsLinSol.mul_const {a : ℝ → 𝔄} {c d : ℝ} {U : ℝ → 𝔄} (h : IsLinSol a c d U) (u : 𝔄) :
    IsLinSol a c d (fun t => U t * u) := by
  refine ⟨h.1.mul continuousOn_const, fun t ht => ?_⟩
  have := (h.2 t ht).mul_const u
  rwa [neg_mul, mul_assoc] at this

/-- **Gluing.** Solutions on `[c, m]` and `[m, d]` that agree at `m` give a solution on `[c, d]`. -/
lemma IsLinSol.glue {a : ℝ → 𝔄} {c m d : ℝ} {U₁ U₂ : ℝ → 𝔄} (h₁ : IsLinSol a c m U₁)
    (h₂ : IsLinSol a m d U₂) (hcm : c ≤ m) (hmd : m ≤ d) (heq : U₁ m = U₂ m) :
    IsLinSol a c d (fun t => if t ≤ m then U₁ t else U₂ t) := by
  have e₁ : EqOn (fun t => if t ≤ m then U₁ t else U₂ t) U₁ (Icc c m) := fun t ht => by simp only [ht.2, ↓reduceIte]
  have e₂ : EqOn (fun t => if t ≤ m then U₁ t else U₂ t) U₂ (Ici m) := by
    intro t ht
    by_cases htm : t ≤ m
    · have : t = m := le_antisymm htm ht
      subst this
      simp [heq]
    · simp only [htm, ↓reduceIte]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hcm hmd]
    exact (h₁.1.congr e₁).union_of_isClosed (h₂.1.congr fun t ht => e₂ ht.1) isClosed_Icc isClosed_Icc
  · by_cases htm : t < m
    · have hU := h₁.2 t ⟨ht.1, htm⟩
      have hev : (fun t => if t ≤ m then U₁ t else U₂ t) =ᶠ[𝓝[Ici t] t] U₁ :=
        Filter.mem_of_superset (Icc_mem_nhdsGE htm) fun s hs => by
          show (if s ≤ m then U₁ s else U₂ s) = U₁ s; simp only [hs.2, ↓reduceIte]
      have hval : (if t ≤ m then U₁ t else U₂ t) = U₁ t := by simp only [htm.le, ↓reduceIte]
      beta_reduce
      rw [hval]
      exact hU.congr_of_eventuallyEq hev hval
    · replace htm := not_lt.1 htm
      have hU := h₂.2 t ⟨htm, ht.2⟩
      have hev : (fun t => if t ≤ m then U₁ t else U₂ t) =ᶠ[𝓝[Ici t] t] U₂ :=
        Filter.mem_of_superset self_mem_nhdsWithin fun s hs => e₂ (le_trans htm hs)
      have hval : (if t ≤ m then U₁ t else U₂ t) = U₂ t := e₂ htm
      beta_reduce
      rw [hval]
      exact hU.congr_of_eventuallyEq hev hval

/-- **Short step.** If `‖a‖ ≤ K` on `[c, d]` and `2 K (d - c) ≤ 1`, a solution with `U c = 1` exists. -/
lemma exists_isLinSol_short [CompleteSpace 𝔄] [NormOneClass 𝔄] {a : ℝ → 𝔄} {c d : ℝ} (hcd : c ≤ d)
    (ha : ContinuousOn a (Icc c d)) {K : ℝ≥0} (hK : ∀ t ∈ Icc c d, ‖a t‖ ≤ K)
    (hKcd : 2 * (K : ℝ) * (d - c) ≤ 1) :
    ∃ U : ℝ → 𝔄, U c = 1 ∧ IsLinSol a c d U := by
  set f : ℝ → 𝔄 → 𝔄 := fun t u => -(a t * u) with hf
  have hPL : IsPicardLindelof f (⟨c, left_mem_Icc.2 hcd⟩ : Icc c d) (1 : 𝔄) 1 0 (2 * K) K := by
    refine ⟨fun t ht => ?_, fun u _ => ?_, fun t ht u hu => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun u v => ?_)
      simp only [hf, dist_eq_norm, neg_sub_neg, ← mul_sub]
      rw [norm_sub_rev u v]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
    · exact (ha.mul continuousOn_const).neg
    · have hu' : ‖u‖ ≤ 2 := by
        have := mem_closedBall.1 hu
        rw [dist_eq_norm] at this
        calc ‖u‖ = ‖(u - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖u - 1‖ + ‖(1 : 𝔄)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; push_cast at this; linarith
          _ = 2 := by norm_num
      simp only [hf, norm_neg]
      calc ‖a t * u‖ ≤ ‖a t‖ * ‖u‖ := norm_mul_le _ _
        _ ≤ K * 2 := mul_le_mul (hK t ht) hu' (norm_nonneg _) K.2
        _ = ((2 * K : ℝ≥0) : ℝ) := by push_cast; ring
    · simp only [sub_self, NNReal.coe_one, NNReal.coe_zero, sub_zero]
      have : max (d - c) 0 = d - c := max_eq_left (by linarith)
      push_cast
      rw [this]
      linarith
  obtain ⟨U, hU0, hU⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨U, hU0, fun t ht => (hU t ht).continuousWithinAt, fun t ht => ?_⟩
  exact (hU t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- **Existence on any interval.** For a coefficient continuous on `[c, d]` and any initial value. -/
theorem exists_isLinSol [CompleteSpace 𝔄] [NormOneClass 𝔄] {a : ℝ → 𝔄} {c d : ℝ} (hcd : c ≤ d)
    (ha : ContinuousOn a (Icc c d)) (u₀ : 𝔄) :
    ∃ U : ℝ → 𝔄, U c = u₀ ∧ IsLinSol a c d U := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  set K : ℝ≥0 := Real.toNNReal C
  have hK : ∀ t ∈ Icc c d, ‖a t‖ ≤ K := fun t ht => (hC t ht).trans (Real.le_coe_toNNReal C)
  set h : ℝ := 1 / (2 * (K : ℝ) + 1) with hh
  have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hKh : 2 * (K : ℝ) * h ≤ 1 := by
    rw [hh, mul_one_div, div_le_one hpos]; linarith
  -- solutions on `[c, d']` for `d' - c ≤ n h`
  have key : ∀ n : ℕ, ∀ d', c ≤ d' → d' ≤ d → d' - c ≤ n * h →
      ∃ U : ℝ → 𝔄, U c = 1 ∧ IsLinSol a c d' U := by
    intro n
    induction n with
    | zero =>
      intro d' hcd' _ hn
      have : d' = c := by simp at hn; linarith
      subst this
      exact ⟨fun _ => 1, rfl, continuousOn_const, fun t ht => absurd ht.2 (not_lt.2 ht.1)⟩
    | succ n ih =>
      intro d' hcd' hd'd hn
      set m := max c (d' - h) with hm
      have hcm : c ≤ m := le_max_left _ _
      have hmd' : m ≤ d' := max_le hcd' (by linarith)
      have hmn : m - c ≤ n * h := by
        rcases le_total c (d' - h) with h1 | h1
        · rw [hm, max_eq_right h1]; push_cast at hn; linarith
        · rw [hm, max_eq_left h1, sub_self]; positivity
      obtain ⟨U₁, hU₁0, hU₁⟩ := ih m hcm (hmd'.trans hd'd) hmn
      obtain ⟨V, hV0, hV⟩ := exists_isLinSol_short (a := a) hmd'
        (ha.mono (Icc_subset_Icc hcm hd'd)) (fun t ht => hK t ⟨hcm.trans ht.1, ht.2.trans hd'd⟩)
        (by
          have : d' - m ≤ h := by have := le_max_right c (d' - h); linarith
          calc 2 * (K : ℝ) * (d' - m) ≤ 2 * K * h := by gcongr
            _ ≤ 1 := hKh)
      refine ⟨_, ?_, hU₁.glue (hV.mul_const (U₁ m)) hcm hmd' (by simp [hV0])⟩
      simp [hcm, hU₁0]
  obtain ⟨n, hn⟩ := exists_nat_ge ((d - c) / h)
  obtain ⟨U, hU0, hU⟩ := key n d hcd le_rfl (by rwa [div_le_iff₀ hh0] at hn)
  exact ⟨fun t => U t * u₀, by simp [hU0], hU.mul_const u₀⟩

/-! ### Piecewise `C¹` paths -/

/-- `γ` is piecewise `C¹` on `[0, 1]`: a strictly increasing `p` with `p 0 = 0`, `p n = 1`, and `C¹` maps `g k`
with `γ = g k` on `[p k, p (k + 1)]` for `k < n`. -/
def PiecewiseC1 (γ : ℝ → E) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℝ) (g : ℕ → ℝ → E), StrictMono p ∧ p 0 = 0 ∧ p n = 1 ∧
    ∀ k < n, ContDiff ℝ 1 (g k) ∧ EqOn γ (g k) (Icc (p k) (p (k + 1)))

/-- The velocity of a path: its right derivative. -/
def pathVel (γ : ℝ → E) (t : ℝ) : E := derivWithin γ (Ici t) t

/-- On a piece `[s, s')` where `γ = g`, `γ` has right derivative `g'`. -/
lemma hasDerivWithinAt_of_eqOn {γ g : ℝ → E} (hg : ContDiff ℝ 1 g) {s s' t : ℝ}
    (heq : EqOn γ g (Icc s s')) (ht : t ∈ Ico s s') : HasDerivWithinAt γ (deriv g t) (Ici t) t := by
  have hd : HasDerivAt g (deriv g t) t :=
    ((hg.differentiable one_ne_zero) t).hasDerivAt
  have hev : γ =ᶠ[𝓝[Ici t] t] g :=
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun u hu => heq ⟨ht.1.trans hu.1, hu.2⟩
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (heq (Ico_subset_Icc_self ht))

/-- On the piece `[p k, p (k + 1))` the velocity is that of `g k`. -/
lemma pathVel_eq_of_eqOn {γ g : ℝ → E} (hg : ContDiff ℝ 1 g) {s s' t : ℝ}
    (heq : EqOn γ g (Icc s s')) (ht : t ∈ Ico s s') : pathVel γ t = deriv g t :=
  (hasDerivWithinAt_of_eqOn hg heq ht).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Every `t ∈ [0, 1)` lies in a piece `[p k, p (k + 1))`, `k < n`. -/
lemma exists_piece {n : ℕ} {p : ℕ → ℝ} (hp0 : p 0 = 0) (hpn : p n = 1) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ∃ k < n, t ∈ Ico (p k) (p (k + 1)) := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [hp0] at hpn; exact absurd hpn (by norm_num)
    · exact h
  have hex : ∃ k, t < p (k + 1) := ⟨n - 1, by rw [Nat.sub_add_cancel hn, hpn]; exact ht.2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hk
    replace hk := not_lt.1 hk
    have : Nat.find hex ≤ n - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hn, hpn]; exact ht.2)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, hp0]; exact ht.1
    · have hmin := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at hmin
      exact not_lt.1 hmin

/-- A piecewise `C¹` path has right derivative `pathVel γ t` at every `t ∈ [0, 1)`. -/
lemma PiecewiseC1.hasDerivWithinAt {γ : ℝ → E} (hγ : PiecewiseC1 γ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt γ (pathVel γ t) (Ici t) t := by
  obtain ⟨n, p, g, -, hp0, hpn, hg⟩ := hγ
  obtain ⟨k, hk, htk⟩ := exists_piece hp0 hpn ht
  rw [pathVel_eq_of_eqOn (hg k hk).1 (hg k hk).2 htk]
  exact hasDerivWithinAt_of_eqOn (hg k hk).1 (hg k hk).2 htk

/-- A piecewise `C¹` path is continuous on `[0, 1]`. -/
lemma PiecewiseC1.continuousOn {γ : ℝ → E} (hγ : PiecewiseC1 γ) : ContinuousOn γ (Icc 0 1) := by
  obtain ⟨n, p, g, hp, hp0, hpn, hg⟩ := hγ
  have key : ∀ k ≤ n, ContinuousOn γ (Icc 0 (p k)) := by
    intro k
    induction k with
    | zero => intro _; rw [hp0, Icc_self]; exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      have h0k : 0 ≤ p k := hp0 ▸ hp.monotone (Nat.zero_le k)
      rw [← Icc_union_Icc_eq_Icc h0k (hp (Nat.lt_succ_self k)).le]
      exact (ih (Nat.le_of_succ_le hk)).union_of_isClosed
        (((hg k hk).1.continuous.continuousOn).congr (hg k hk).2) isClosed_Icc isClosed_Icc
  exact hpn ▸ key n le_rfl

/-! ### Transport along a path -/

/-- `U` is the parallel transport of `A` along `γ`: `U 0 = 1`, `U` continuous on `[0, 1]`, and
`U' t = -A(γ t)(γ' t) U t` with right derivatives (`pathVel`) on `[0, 1)` (Svetlichny p. 40). -/
def IsPathTransport (A : E → E →L[ℝ] 𝔄) (γ : ℝ → E) (U : ℝ → 𝔄) : Prop :=
  U 0 = 1 ∧ IsLinSol (fun t => A (γ t) (pathVel γ t)) 0 1 U

/-- The coefficient of a piece is continuous. -/
lemma continuous_piece_coef {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {g : ℝ → E} (hg : ContDiff ℝ 1 g) :
    Continuous fun t => A (g t) (deriv g t) :=
  (hA.comp hg.continuous).clm_apply (hg.continuous_deriv le_rfl)

/-- **Existence of the transport along a piecewise `C¹` path.** -/
theorem exists_pathTransport [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : Continuous A)
    {γ : ℝ → E} (hγ : PiecewiseC1 γ) : ∃ U : ℝ → 𝔄, IsPathTransport A γ U := by
  obtain ⟨n, p, g, hp, hp0, hpn, hg⟩ := hγ
  have key : ∀ k ≤ n, ∃ U : ℝ → 𝔄, U 0 = 1 ∧ IsLinSol (fun t => A (γ t) (pathVel γ t)) 0 (p k) U := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => 1, rfl, continuousOn_const, fun t ht => by rw [hp0] at ht; exact absurd ht.2 (not_lt.2 ht.1)⟩
    | succ k ih =>
      intro hk
      obtain ⟨U₁, hU₁0, hU₁⟩ := ih (Nat.le_of_succ_le hk)
      have hlt : p k < p (k + 1) := hp (Nat.lt_succ_self k)
      obtain ⟨hgk, heq⟩ := hg k hk
      obtain ⟨V, hV0, hV⟩ := exists_isLinSol (a := fun t => A (g k t) (deriv (g k) t)) hlt.le
        (continuous_piece_coef hA hgk).continuousOn (U₁ (p k))
      have hV' : IsLinSol (fun t => A (γ t) (pathVel γ t)) (p k) (p (k + 1)) V :=
        hV.congr_coef fun t ht => by
          simp only [heq (Ico_subset_Icc_self ht), pathVel_eq_of_eqOn hgk heq ht]
      have h0k : 0 ≤ p k := hp0 ▸ hp.monotone (Nat.zero_le k)
      exact ⟨_, by simp [h0k, hU₁0], hU₁.glue hV' h0k hlt.le hV0.symm⟩
  obtain ⟨U, hU0, hU⟩ := key n le_rfl
  exact ⟨U, hU0, hpn ▸ hU⟩

/-- The coefficient `A(γ t)(γ' t)` of a piecewise `C¹` path is bounded on `[0, 1)`. -/
lemma PiecewiseC1.exists_bound_coef {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {γ : ℝ → E}
    (hγ : PiecewiseC1 γ) : ∃ K : ℝ≥0, ∀ t ∈ Ico (0 : ℝ) 1, ‖A (γ t) (pathVel γ t)‖ ≤ K := by
  obtain ⟨n, p, g, hp, hp0, hpn, hg⟩ := hγ
  have hb : ∀ k, ∃ C : ℝ, k < n → ∀ t ∈ Icc (p k) (p (k + 1)), ‖A (g k t) (deriv (g k) t)‖ ≤ C := by
    intro k
    by_cases hk : k < n
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_piece_coef hA (hg k hk).1).continuousOn
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using hb
  refine ⟨Real.toNNReal (∑ k ∈ Finset.range n, |C k|), fun t ht => ?_⟩
  obtain ⟨k, hk, htk⟩ := exists_piece hp0 hpn ht
  obtain ⟨hgk, heq⟩ := hg k hk
  rw [heq (Ico_subset_Icc_self htk), pathVel_eq_of_eqOn hgk heq htk]
  calc ‖A (g k t) (deriv (g k) t)‖ ≤ C k := hC k hk t (Ico_subset_Icc_self htk)
    _ ≤ |C k| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range n, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hk)
    _ ≤ _ := Real.le_coe_toNNReal _

/-- **Uniqueness of the transport along a piecewise `C¹` path**, on `[0, 1]`. -/
theorem pathTransport_unique {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {γ : ℝ → E} (hγ : PiecewiseC1 γ)
    {U V : ℝ → 𝔄} (hU : IsPathTransport A γ U) (hV : IsPathTransport A γ V) : EqOn U V (Icc 0 1) := by
  obtain ⟨K, hK⟩ := hγ.exists_bound_coef hA
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith K (fun u : 𝔄 => -(A (γ t) (pathVel γ t) * u)) univ := by
    intro t ht
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun u v => ?_)
    simp only [dist_eq_norm, neg_sub_neg, ← mul_sub]
    rw [norm_sub_rev u v]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) hLip hU.2.1 hU.2.2
    (fun _ _ => mem_univ _) hV.2.1 hV.2.2 (fun _ _ => mem_univ _) (hU.1.trans hV.1.symm)

/-! ### Segments -/

lemma piecewiseC1_segment (x ξ : E) : PiecewiseC1 (fun t : ℝ => x + t • ξ) := by
  refine ⟨1, fun k => k, fun _ t => x + t • ξ, Nat.strictMono_cast, by simp, by simp, fun k hk => ⟨?_, fun _ _ => rfl⟩⟩
  fun_prop

lemma pathVel_segment (x ξ : E) (t : ℝ) : pathVel (fun t : ℝ => x + t • ξ) t = ξ := by
  have : HasDerivAt (fun t : ℝ => x + t • ξ) ξ t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
  exact this.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

/-- Along a segment, the segment transport is the path transport. -/
theorem IsSegmentTransport.isPathTransport {A : E → E →L[ℝ] 𝔄} {x ξ : E} {U : ℝ → 𝔄}
    (hU : IsSegmentTransport A x ξ U) : IsPathTransport A (fun t : ℝ => x + t • ξ) U := by
  refine ⟨hU.1, fun t ht => (hU.2 t ht).continuousWithinAt, fun t ht => ?_⟩
  simp only [pathVel_segment]
  exact (hU.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-! ### Concatenation -/

/-- The concatenation of two paths: `γ₁` on `[0, 1/2]` and `γ₂` on `[1/2, 1]`, each at double speed. -/
def pathConcat (γ₁ γ₂ : ℝ → E) (t : ℝ) : E := if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma pathConcat_of_le {γ₁ γ₂ : ℝ → E} {t : ℝ} (ht : t ≤ 1 / 2) : pathConcat γ₁ γ₂ t = γ₁ (2 * t) := by
  simp only [pathConcat, ht, ↓reduceIte]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma pathConcat_of_ge {γ₁ γ₂ : ℝ → E} (h : γ₁ 1 = γ₂ 0) {t : ℝ} (ht : 1 / 2 ≤ t) :
    pathConcat γ₁ γ₂ t = γ₂ (2 * t - 1) := by
  by_cases h' : t ≤ 1 / 2
  · have : t = 1 / 2 := le_antisymm h' ht
    subst this
    simp only [pathConcat, le_refl, ↓reduceIte]
    norm_num [h]
  · simp only [pathConcat, h', ↓reduceIte]

/-- A right derivative composed with `s ↦ 2 s - b`. -/
lemma hasDerivWithinAt_comp_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {v : F}
    {t b : ℝ} (hf : HasDerivWithinAt f v (Ici (2 * t - b)) (2 * t - b)) :
    HasDerivWithinAt (fun s => f (2 * s - b)) ((2 : ℝ) • v) (Ici t) t := by
  have hh : HasDerivWithinAt (fun s : ℝ => 2 * s - b) 2 (Ici t) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const b).hasDerivWithinAt
  exact hf.scomp t hh (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)

lemma hasDerivWithinAt_comp_two' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {v : F}
    {t : ℝ} (hf : HasDerivWithinAt f v (Ici (2 * t)) (2 * t)) :
    HasDerivWithinAt (fun s => f (2 * s)) ((2 : ℝ) • v) (Ici t) t := by
  have := hasDerivWithinAt_comp_two (b := 0) (t := t) (by simpa using hf)
  simpa using this

lemma pathVel_concat_left {γ₁ γ₂ : ℝ → E} (hγ₁ : PiecewiseC1 γ₁) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    pathVel (pathConcat γ₁ γ₂) t = (2 : ℝ) • pathVel γ₁ (2 * t) := by
  have h1 := hasDerivWithinAt_comp_two' (hγ₁.hasDerivWithinAt (t := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hev : pathConcat γ₁ γ₂ =ᶠ[𝓝[Ici t] t] fun s => γ₁ (2 * s) :=
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun s hs => pathConcat_of_le hs.2
  exact (h1.congr_of_eventuallyEq hev (pathConcat_of_le ht.2.le)).derivWithin (uniqueDiffWithinAt_Ici t)

lemma pathVel_concat_right {γ₁ γ₂ : ℝ → E} (hγ₂ : PiecewiseC1 γ₂) (h : γ₁ 1 = γ₂ 0) {t : ℝ}
    (ht : t ∈ Ico (1 / 2 : ℝ) 1) : pathVel (pathConcat γ₁ γ₂) t = (2 : ℝ) • pathVel γ₂ (2 * t - 1) := by
  have h1 := hasDerivWithinAt_comp_two (b := 1)
    (hγ₂.hasDerivWithinAt (t := 2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hev : pathConcat γ₁ γ₂ =ᶠ[𝓝[Ici t] t] fun s => γ₂ (2 * s - 1) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun s hs => pathConcat_of_ge h (ht.1.trans hs)
  exact (h1.congr_of_eventuallyEq hev (pathConcat_of_ge h ht.1)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- The concatenation of piecewise `C¹` paths that meet is piecewise `C¹`. -/
lemma piecewiseC1_concat {γ₁ γ₂ : ℝ → E} (hγ₁ : PiecewiseC1 γ₁) (hγ₂ : PiecewiseC1 γ₂) (h : γ₁ 1 = γ₂ 0) :
    PiecewiseC1 (pathConcat γ₁ γ₂) := by
  obtain ⟨n₁, p₁, g₁, hp₁, h10, h1n, hg₁⟩ := hγ₁
  obtain ⟨n₂, p₂, g₂, hp₂, h20, h2n, hg₂⟩ := hγ₂
  have hn₂ : 0 < n₂ := by
    rcases Nat.eq_zero_or_pos n₂ with h0 | h0
    · subst h0; rw [h20] at h2n; exact absurd h2n (by norm_num)
    · exact h0
  have hp₁le : ∀ k ≤ n₁, p₁ k ≤ 1 := fun k hk => h1n ▸ hp₁.monotone hk
  have hp₂0 : ∀ k, 0 ≤ p₂ k := fun k => h20 ▸ hp₂.monotone (Nat.zero_le k)
  set p : ℕ → ℝ := fun k => if k ≤ n₁ then p₁ k / 2 else 1 / 2 + p₂ (k - n₁) / 2 with hp
  have hpR : ∀ k, n₁ ≤ k → p k = 1 / 2 + p₂ (k - n₁) / 2 := by
    intro k hk
    by_cases hk' : k ≤ n₁
    · have : k = n₁ := le_antisymm hk' hk
      subst this; simp [hp, h1n, h20]
    · simp only [hp, hk', ↓reduceIte]
  refine ⟨n₁ + n₂, p, fun k => if k < n₁ then fun t => g₁ k (2 * t) else fun t => g₂ (k - n₁) (2 * t - 1),
    strictMono_nat_of_lt_succ fun k => ?_, by simp [hp, h10], ?_, fun k hk => ?_⟩
  · by_cases hk : k + 1 ≤ n₁
    · simp only [hp, hk, (Nat.le_succ k).trans hk, ↓reduceIte]
      linarith [hp₁ (Nat.lt_succ_self k)]
    · rw [hpR (k + 1) (by omega)]
      by_cases hk' : k < n₁
      · have : k = n₁ - 1 + 0 := by omega
        simp only [hp, show k ≤ n₁ by omega, ↓reduceIte]
        have e : k + 1 - n₁ = 0 + 1 := by omega
        rw [e]
        have : p₁ k ≤ 1 := hp₁le k (by omega)
        linarith [hp₂ (Nat.lt_succ_self 0), hp₂0 0]
      · rw [hpR k (by omega), show k + 1 - n₁ = (k - n₁) + 1 by omega]
        linarith [hp₂ (Nat.lt_succ_self (k - n₁))]
  · rw [hpR _ (by omega), show n₁ + n₂ - n₁ = n₂ by omega, h2n]; norm_num
  · by_cases hk1 : k < n₁
    · simp only [hk1, ↓reduceIte]
      obtain ⟨hgk, heq⟩ := hg₁ k hk1
      refine ⟨hgk.comp (contDiff_const.mul contDiff_id), fun t ht => ?_⟩
      have hpk : p k = p₁ k / 2 := by simp only [hp, hk1.le, ↓reduceIte]
      have hpk1 : p (k + 1) = p₁ (k + 1) / 2 := by simp only [hp, show k + 1 ≤ n₁ by omega, ↓reduceIte]
      rw [hpk, hpk1] at ht
      have h1 : p₁ (k + 1) ≤ 1 := hp₁le _ (by omega)
      rw [pathConcat_of_le (by linarith [ht.2])]
      exact heq ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [hk1, ↓reduceIte]
      obtain ⟨hgk, heq⟩ := hg₂ (k - n₁) (by omega)
      refine ⟨hgk.comp ((contDiff_const.mul contDiff_id).sub contDiff_const), fun t ht => ?_⟩
      rw [hpR k (by omega), hpR (k + 1) (by omega), show k + 1 - n₁ = (k - n₁) + 1 by omega] at ht
      have h0 := hp₂0 (k - n₁)
      rw [pathConcat_of_ge h (by linarith [ht.1])]
      exact heq ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The transport along a concatenation, built from the two transports. -/
theorem isPathTransport_concat {A : E → E →L[ℝ] 𝔄} {γ₁ γ₂ : ℝ → E} (hγ₁ : PiecewiseC1 γ₁) (hγ₂ : PiecewiseC1 γ₂)
    (h : γ₁ 1 = γ₂ 0) {U₁ U₂ : ℝ → 𝔄} (hU₁ : IsPathTransport A γ₁ U₁) (hU₂ : IsPathTransport A γ₂ U₂) :
    IsPathTransport A (pathConcat γ₁ γ₂) (fun t => if t ≤ 1 / 2 then U₁ (2 * t) else U₂ (2 * t - 1) * U₁ 1) := by
  refine ⟨by simp [hU₁.1], ?_⟩
  have hL : IsLinSol (fun t => A (pathConcat γ₁ γ₂ t) (pathVel (pathConcat γ₁ γ₂) t)) 0 (1 / 2)
      (fun t => U₁ (2 * t)) := by
    refine ⟨hU₁.2.1.comp (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun t ht => ?_⟩
    have hd := hasDerivWithinAt_comp_two' (hU₁.2.2 (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    convert hd using 1
    beta_reduce
    rw [pathConcat_of_le ht.2.le, pathVel_concat_left hγ₁ ht, map_smul, smul_mul_assoc, smul_neg]
  have hR : IsLinSol (fun t => A (pathConcat γ₁ γ₂ t) (pathVel (pathConcat γ₁ γ₂) t)) (1 / 2) 1
      (fun t => U₂ (2 * t - 1)) := by
    refine ⟨hU₂.2.1.comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun t ht => ?_⟩
    have hd := hasDerivWithinAt_comp_two (b := 1) (hU₂.2.2 (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    convert hd using 1
    beta_reduce
    rw [pathConcat_of_ge h ht.1, pathVel_concat_right hγ₂ h ht, map_smul, smul_mul_assoc, smul_neg]
  exact hL.glue (hR.mul_const (U₁ 1)) (by norm_num) (by norm_num) (by norm_num [hU₂.1])

/-- **Transport along a concatenation is the product of the transports**: `U(1) = U₂(1) U₁(1)`. -/
theorem pathTransport_trans {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {γ₁ γ₂ : ℝ → E} (hγ₁ : PiecewiseC1 γ₁)
    (hγ₂ : PiecewiseC1 γ₂) (h : γ₁ 1 = γ₂ 0) {U₁ U₂ U : ℝ → 𝔄} (hU₁ : IsPathTransport A γ₁ U₁)
    (hU₂ : IsPathTransport A γ₂ U₂) (hU : IsPathTransport A (pathConcat γ₁ γ₂) U) : U 1 = U₂ 1 * U₁ 1 := by
  rw [pathTransport_unique hA (piecewiseC1_concat hγ₁ hγ₂ h) hU (isPathTransport_concat hγ₁ hγ₂ h hU₁ hU₂)
    ⟨zero_le_one, le_rfl⟩]
  norm_num

end Lightlike.Gauge
