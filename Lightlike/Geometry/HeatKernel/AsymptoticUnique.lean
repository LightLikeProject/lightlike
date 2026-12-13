import Lightlike.Geometry.HeatKernel.Unique

/-!
# Uniqueness of the coefficients of an asymptotic expansion

An asymptotic expansion of `f` along a filter `l` with respect to functions `φ 0, φ 1, …` is a
sequence of coefficients `c` with `f - Σ_{n ≤ N} c n • φ n = o(φ N)` for every `N`, with values in any
normed field `𝕜` (real or complex functions on any domain). If no `φ n` vanishes eventually along `l`,
the coefficients are unique. Requiring `φ (n + 1) = o(φ n)` (an
asymptotic sequence) is not needed for uniqueness. The heat-trace expansions of
`Lightlike/Geometry/HeatKernel/Expansion.lean` are expansions of this kind for `φ k t = t^{k - n/2}`
as `t → 0⁺`.

## Main results

* `Lightlike.HeatKernel.IsAsymptoticExpansion.coeff_unique`: the coefficients are unique.
* `Lightlike.HeatKernel.HasHeatExpansion.isAsymptoticExpansion`: a heat-trace expansion is an
  asymptotic expansion with respect to the powers `t^{k - n/2}`.
-/

open Filter Topology Asymptotics

noncomputable section

namespace Lightlike.HeatKernel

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
