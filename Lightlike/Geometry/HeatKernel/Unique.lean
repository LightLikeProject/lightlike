import Lightlike.Geometry.HeatKernel.Expansion

/-!
# Uniqueness of heat-trace coefficients

If `HasHeatExpansionTo n m K a` and `HasHeatExpansionTo n m K b`, then `a k = b k` for all
`k < m`. This makes the coefficients `a₀, a₁, …` of a heat-trace expansion well defined.

## Main results

* `Lightlike.HeatKernel.HasHeatExpansionTo.coeff_unique`
* `Lightlike.HeatKernel.HasHeatExpansion.coeff_unique`
* `Lightlike.HeatKernel.IsAsymptoticExpansion.coeff_unique`: for any asymptotic expansion
  `f - Σ_{n ≤ N} c n • φ n = o(φ N)` (every `N`) along a filter, with values in a normed field (real or
  complex), the coefficients are unique if no `φ n` vanishes eventually; an asymptotic sequence
  (`φ (n + 1) = o(φ n)`) is not needed.
* `Lightlike.HeatKernel.HasHeatExpansion.isAsymptoticExpansion`: a heat-trace expansion is such an
  expansion for `φ k t = t^{k - n/2}` as `t → 0⁺`; `HasHeatExpansion.coeff_unique_of_asymptotic` recovers the
  heat-trace uniqueness from the general one.
-/

open Filter Topology Asymptotics

noncomputable section

namespace Lightlike.HeatKernel

/-- `t^{m+1-n/2} = O(t^{m-n/2})` as `t → 0⁺`. -/
lemma rpow_succ_isBigO (n m : ℕ) :
    (fun t : ℝ => t ^ (((m + 1 : ℕ) : ℝ) - n / 2)) =O[𝓝[>] (0 : ℝ)]
      fun t => t ^ ((m : ℝ) - n / 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h0 : t ^ (((m + 1 : ℕ) : ℝ) - n / 2) = t ^ ((m : ℝ) - n / 2) * t := by
    rw [← Real.rpow_add_one ht.1.ne']
    congr 1
    push_cast
    ring
  rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
  have := mul_le_of_le_one_right (abs_nonneg (t ^ ((m : ℝ) - n / 2))) ht.2
  linarith

/-- A finite combination `Σ_{k<m} d k t^{k-n/2}` that is `O(t^{m-n/2})` has all coefficients zero. -/
lemma coeff_eq_zero_of_isBigO (n : ℕ) :
    ∀ (m : ℕ) (d : ℕ → ℝ),
      (fun t : ℝ => ∑ k ∈ Finset.range m, d k * t ^ ((k : ℝ) - n / 2)) =O[𝓝[>] (0 : ℝ)]
        (fun t => t ^ ((m : ℝ) - n / 2)) → ∀ k < m, d k = 0
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, d, h, k, hk => by
    have hm : (fun t : ℝ => ∑ k ∈ Finset.range m, d k * t ^ ((k : ℝ) - n / 2))
        =O[𝓝[>] (0 : ℝ)] fun t => t ^ ((m : ℝ) - n / 2) := by
      have h1 := h.trans (rpow_succ_isBigO n m)
      have h2 : (fun t : ℝ => d m * t ^ ((m : ℝ) - n / 2)) =O[𝓝[>] (0 : ℝ)]
          fun t => t ^ ((m : ℝ) - n / 2) := (isBigO_refl _ _).const_mul_left _
      refine (h1.sub h2).congr_left ?_
      intro t
      simp [Finset.sum_range_succ]
    have hk0 := coeff_eq_zero_of_isBigO n m d hm
    have hdm : d m = 0 := by
      by_contra hne
      have hs : ∀ t : ℝ, ∑ k ∈ Finset.range (m + 1), d k * t ^ ((k : ℝ) - n / 2)
          = d m * t ^ ((m : ℝ) - n / 2) := by
        intro t
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
          rw [hk0 j (Finset.mem_range.mp hj), zero_mul]), zero_add]
      obtain ⟨C, hC⟩ := h.bound
      have hpos : 0 < |d m| / (|C| + 1) := div_pos (abs_pos.mpr hne) (by positivity)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
        filter_upwards [hC, Ioo_mem_nhdsGT hpos] with t ht htt
        obtain ⟨ht0, htc⟩ := htt
        rw [hs t] at ht
        set x := t ^ ((m : ℝ) - n / 2) with hx
        have hxp : 0 < x := Real.rpow_pos_of_pos ht0 _
        have h0 : t ^ (((m + 1 : ℕ) : ℝ) - n / 2) = x * t := by
          rw [hx, ← Real.rpow_add_one ht0.ne']
          congr 1
          push_cast
          ring
        rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hxp,
          abs_of_pos ht0] at ht
        have h3 : |d m| * x ≤ (C * t) * x := by nlinarith
        have h4 : |d m| ≤ C * t := le_of_mul_le_mul_right h3 hxp
        have h5 : t * (|C| + 1) < |d m| := (lt_div_iff₀ (by positivity)).mp htc
        nlinarith [le_abs_self C, abs_nonneg C]
      obtain ⟨t, ht⟩ := hev.exists
      exact ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact hk0 k hlt
    · rw [heq]; exact hdm

/-- **Uniqueness of heat-trace coefficients.** Two finite-order expansions of the same `K` to
order `m` have the same coefficients `a k = b k` for `k < m`. -/
theorem HasHeatExpansionTo.coeff_unique {n m : ℕ} {K : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : HasHeatExpansionTo n m K a) (hb : HasHeatExpansionTo n m K b) :
    ∀ k < m, a k = b k := by
  have h := coeff_eq_zero_of_isBigO n m (fun k => b k - a k) (by
    refine (ha.sub hb).congr_left ?_
    intro t
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring)
  intro k hk
  have := h k hk
  linarith

/-- Coefficients of a full heat-trace expansion are unique. -/
theorem HasHeatExpansion.coeff_unique {n : ℕ} {K : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : HasHeatExpansion n K a) (hb : HasHeatExpansion n K b) : a = b := by
  funext k
  exact HasHeatExpansionTo.coeff_unique (ha (k + 1)) (hb (k + 1)) k (Nat.lt_succ_self k)

section Asymptotic

variable {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α}

/-- **Asymptotic expansion** of `f` along `l` with respect to `φ`, with coefficients `c`: for every
`N`, `f - Σ_{n ≤ N} c n φ n = o(φ N)`. -/
def IsAsymptoticExpansion (l : Filter α) (φ : ℕ → α → 𝕜) (f : α → 𝕜) (c : ℕ → 𝕜) : Prop :=
  ∀ N : ℕ, (fun x => f x - ∑ n ∈ Finset.range (N + 1), c n * φ n x) =o[l] φ N

/-- If `k • g = o(g)` and `g` does not vanish eventually, then `k = 0`. -/
lemma eq_zero_of_const_mul_isLittleO {g : α → 𝕜} {k : 𝕜} (hg : ¬ g =ᶠ[l] 0)
    (h : (fun x => k * g x) =o[l] g) : k = 0 := by
  by_contra hk
  apply hg
  have hk' : 0 < ‖k‖ := norm_pos_iff.mpr hk
  filter_upwards [h.bound (half_pos hk')] with x hx
  rw [norm_mul] at hx
  have : ‖g x‖ ≤ 0 := by nlinarith [norm_nonneg (g x)]
  simpa using norm_le_zero_iff.mp this

/-- **Uniqueness of the coefficients of an asymptotic expansion.** Two asymptotic expansions of the
same function along `l` with respect to `φ`, none of whose terms `φ n` vanishes eventually along
`l`, have the same coefficients. -/
theorem IsAsymptoticExpansion.coeff_unique {φ : ℕ → α → 𝕜} {f : α → 𝕜} {c d : ℕ → 𝕜}
    (hφ : ∀ n, ¬ φ n =ᶠ[l] 0) (hc : IsAsymptoticExpansion l φ f c)
    (hd : IsAsymptoticExpansion l φ f d) : c = d := by
  have key : ∀ N, ∀ n ≤ N, c n = d n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      have h := (hd 0).sub (hc 0)
      have h' : (fun x => (c 0 - d 0) * φ 0 x) =o[l] φ 0 :=
        h.congr_left fun x => by simp; ring
      exact sub_eq_zero.mp (eq_zero_of_const_mul_isLittleO (hφ 0) h')
    | succ N ih =>
      intro n hn
      rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · exact ih n (Nat.lt_succ_iff.mp hlt)
      · have h := (hd (N + 1)).sub (hc (N + 1))
        have hs : ∀ x, ∑ n ∈ Finset.range (N + 1), c n * φ n x =
            ∑ n ∈ Finset.range (N + 1), d n * φ n x := fun x =>
          Finset.sum_congr rfl fun n hn => by
            rw [ih n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
        have h' : (fun x => (c (N + 1) - d (N + 1)) * φ (N + 1) x) =o[l] φ (N + 1) :=
          h.congr_left fun x => by
            rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => c n * φ n x), hs x]
            ring
        exact sub_eq_zero.mp (eq_zero_of_const_mul_isLittleO (hφ (N + 1)) h')
  funext n
  exact key n n le_rfl

end Asymptotic

/-- `t^{k+1-n/2} = o(t^{k-n/2})` as `t → 0⁺`. -/
lemma rpow_succ_isLittleO (n k : ℕ) :
    (fun t : ℝ => t ^ (((k + 1 : ℕ) : ℝ) - n / 2)) =o[𝓝[>] (0 : ℝ)]
      fun t => t ^ ((k : ℝ) - n / 2) := by
  have h1 : (fun t : ℝ => t) =o[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h2 := h1.mul_isBigO (isBigO_refl (fun t : ℝ => t ^ ((k : ℝ) - n / 2)) (𝓝[>] (0 : ℝ)))
  refine h2.congr' ?_ (Eventually.of_forall fun t => one_mul _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [show ((k + 1 : ℕ) : ℝ) - n / 2 = ((k : ℝ) - n / 2) + 1 by push_cast; ring,
    Real.rpow_add_one (ne_of_gt ht)]
  ring

/-- The powers `t^{k - n/2}` do not vanish eventually as `t → 0⁺`. -/
lemma rpow_not_eventuallyEq_zero (n k : ℕ) :
    ¬ (fun t : ℝ => t ^ ((k : ℝ) - n / 2)) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
  intro h
  obtain ⟨t, ht, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  exact (Real.rpow_pos_of_pos hpos _).ne' ht

/-- **A heat-trace expansion is an asymptotic expansion** with respect to the powers `t^{k - n/2}`
as `t → 0⁺`: the error after the terms `k ≤ N` is `O(t^{N+1-n/2})`, hence `o(t^{N-n/2})`. -/
theorem HasHeatExpansion.isAsymptoticExpansion {n : ℕ} {K : ℝ → ℝ} {a : ℕ → ℝ}
    (h : HasHeatExpansion n K a) :
    IsAsymptoticExpansion (𝓝[>] (0 : ℝ)) (fun k t => t ^ ((k : ℝ) - n / 2)) K a :=
  fun N => (h (N + 1)).trans_isLittleO (by simpa using rpow_succ_isLittleO n N)

/-- The uniqueness of heat-trace coefficients (`HasHeatExpansion.coeff_unique`) as the case
`φ k t = t^{k - n/2}`, `t → 0⁺`, of `IsAsymptoticExpansion.coeff_unique`. -/
theorem HasHeatExpansion.coeff_unique_of_asymptotic {n : ℕ} {K : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : HasHeatExpansion n K a) (hb : HasHeatExpansion n K b) : a = b :=
  IsAsymptoticExpansion.coeff_unique (fun k => rpow_not_eventuallyEq_zero n k)
    ha.isAsymptoticExpansion hb.isAsymptoticExpansion

end Lightlike.HeatKernel
