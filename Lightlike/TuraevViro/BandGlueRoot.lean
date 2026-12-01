import Lightlike.TuraevViro.FusionRootGlue

/-!
# Gluing two closed networks along a pair of bands

Two closed networks that each pass through the bands `a, b` (as `Q(a,b) M₁` and `Q(a,b) M₂`) are glued into one,
`tr (Q M₁ Q M₂)`, which is the sum over the channels of `Δ_i⁻¹ tr (E_i M₁) tr (E_i M₂)`: in the dumbbell form the
weight is `Δ_c / θ(a, b, c)²`. At generic `q` the remainder after a splitting of the channels is a combination of
power sums of the junction element (`mtr_glue_sub`). At `q = e^{±iπ/r}`, with the coefficients of the cyclic vector
converging and the power sums above the level vanishing in the limit, only the channels within the level remain
(`mtr_glue_root`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- `Q J^t Q = Q J^t`. -/
lemma Qab_mul_pow_junctionOp_mul_Qab (q : kˣ) {a b : ℕ} (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (t : ℕ) :
    Qab q a b * junctionOp q a b ^ t * Qab q a b = Qab q a b * junctionOp q a b ^ t := by
  have hQ2 := Qab_idem (k := k) q a b fun j hj => hd j (by omega)
  rcases t with _ | t
  · simp [hQ2]
  · rw [pow_succ, mul_assoc, mul_assoc, show junctionOp q a b * Qab q a b = junctionOp q a b by
      unfold junctionOp; rw [mul_assoc, hQ2], ← mul_assoc]

/-- **The generic gluing of two closed networks along a pair of bands.** If `Q M₁ Q = Σ_t c_t Q J^t` and
`Q M₂ Q = Σ_s c'_s Q J^s`, then for any splitting `P` of the channels,
`tr (Q M₁ Q M₂) - Σ_{i ∈ P} Δ_i⁻¹ tr (E_i M₁) tr (E_i M₂) = Σ_{t,s} c_t c'_s Σ_{i ∉ P} λ_i^{t+s} Δ_i`. -/
theorem mtr_glue_sub [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (P : ℕ → Prop) [DecidablePred P] {M₁ M₂ : Module.End k (ModelSpace k)} (hM₁ : M₁ ∈ CSub q (a + b - 1))
    (hM₂ : M₂ ∈ CSub q (a + b - 1)) (c c' : Fin (min a b + 1) → k)
    (hc : Qab q a b * M₁ * Qab q a b = ∑ t, c t • (Qab q a b * junctionOp q a b ^ (t : ℕ)))
    (hc' : Qab q a b * M₂ * Qab q a b = ∑ s, c' s • (Qab q a b * junctionOp q a b ^ (s : ℕ))) :
    mtr q (a + b) (Qab q a b * M₁ * Qab q a b * M₂) -
        ∑ i ∈ (Finset.range (min a b + 1)).filter P, (chebD (loopVal q) (a + b - 2 * i))⁻¹ *
          (mtr q (a + b) (Eop q a b i * M₁) * mtr q (a + b) (Eop q a b i * M₂)) =
      ∑ t, ∑ s, c t * c' s * ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => ¬ P i),
        lamRec q a b i ^ ((t : ℕ) + s) * chebD (loopVal q) (a + b - 2 * i) := by
  have hn : 1 ≤ a + b := by omega
  have hQm := Qab_mem (k := k) q a b
  have hQ2 := Qab_idem (k := k) q a b fun j hj => hd j (by omega)
  -- `tr (Q M₁ Q M₂) = tr (Q M₁ Q · Q M₂ Q)`
  have key : ∀ X : Module.End k (ModelSpace k), X * Qab q a b * Qab q a b = X * Qab q a b := fun X => by
    rw [mul_assoc, hQ2]
  have h1 : mtr q (a + b) (Qab q a b * M₁ * Qab q a b * M₂) =
      mtr q (a + b) ((Qab q a b * M₁ * Qab q a b) * (Qab q a b * M₂ * Qab q a b)) := by
    have hX : Qab q a b * M₁ * Qab q a b * M₂ ∈ CSub q (a + b - 1) :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hQm hM₁) hQm) hM₂
    symm
    calc mtr q (a + b) ((Qab q a b * M₁ * Qab q a b) * (Qab q a b * M₂ * Qab q a b))
        = mtr q (a + b) ((Qab q a b * M₁ * Qab q a b * M₂) * Qab q a b) := by
          congr 1; simp only [← mul_assoc, key]
      _ = mtr q (a + b) (Qab q a b * (Qab q a b * M₁ * Qab q a b * M₂)) := (mtr_mul_comm q hn hQm hX).symm
      _ = _ := by congr 1; simp only [← mul_assoc, hQ2]
  -- `tr (E_i M) = Σ_t c_t λ_i^t Δ_i`
  have hE : ∀ (M : Module.End k (ModelSpace k)), M ∈ CSub q (a + b - 1) → ∀ (d : Fin (min a b + 1) → k),
      Qab q a b * M * Qab q a b = ∑ t, d t • (Qab q a b * junctionOp q a b ^ (t : ℕ)) →
      ∀ i ∈ Finset.range (min a b + 1), mtr q (a + b) (Eop q a b i * M) =
        ∑ t, d t * (lamRec q a b i ^ (t : ℕ) * chebD (loopVal q) (a + b - 2 * i)) := by
    intro M hM d hd' i hi
    have hi' := Finset.mem_range.mp hi
    have hEm := Eop_mem (k := k) q hδ (a := a) (b := b) (i := i) (by omega) (by omega)
    have e : mtr q (a + b) (Eop q a b i * M) = mtr q (a + b) (Eop q a b i * (Qab q a b * M * Qab q a b)) := by
      have e2 : Eop q a b i * (Qab q a b * M * Qab q a b) = (Eop q a b i * M) * Qab q a b := by
        rw [← mul_assoc, ← mul_assoc, Eop_mul_Qab q a b hd]
      rw [e2, ← mtr_mul_comm q hn hQm (Subalgebra.mul_mem _ hEm hM), ← mul_assoc, Qab_mul_Eop q a b hd]
    rw [e, hd', Finset.mul_sum, mtr_sum']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_smul_comm, mtr_smul, ← mul_assoc, Eop_mul_Qab q a b hd,
      mtr_Eop_mul_pow q hδ ha hb (by omega) (by omega) hd hq2]
  -- `tr (Q J^t Q J^s) = Σ_i λ_i^{t+s} Δ_i`
  have hJJ : ∀ t s : ℕ, mtr q (a + b) ((Qab q a b * junctionOp q a b ^ t) * (Qab q a b * junctionOp q a b ^ s)) =
      ∑ i ∈ Finset.range (min a b + 1), lamRec q a b i ^ (t + s) * chebD (loopVal q) (a + b - 2 * i) := by
    intro t s
    rw [← mul_assoc, Qab_mul_pow_junctionOp_mul_Qab q hd t, mul_assoc, ← pow_add, mtr_Qab_mul_pow q hδ ha hb hd hq2]
  have hL : mtr q (a + b) ((∑ t, c t • (Qab q a b * junctionOp q a b ^ (t : ℕ))) *
      (∑ s, c' s • (Qab q a b * junctionOp q a b ^ (s : ℕ)))) =
      ∑ t, ∑ s, c t * c' s * ∑ i ∈ Finset.range (min a b + 1),
        lamRec q a b i ^ ((t : ℕ) + s) * chebD (loopVal q) (a + b - 2 * i) := by
    rw [Finset.sum_mul, mtr_sum']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, mtr_sum']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_smul_comm, mtr_smul, hJJ]
  have hR : ∀ i ∈ (Finset.range (min a b + 1)).filter P, (chebD (loopVal q) (a + b - 2 * i))⁻¹ *
      (mtr q (a + b) (Eop q a b i * M₁) * mtr q (a + b) (Eop q a b i * M₂)) =
      ∑ t, ∑ s, c t * c' s * (lamRec q a b i ^ ((t : ℕ) + s) * chebD (loopVal q) (a + b - 2 * i)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    have hΔ : chebD (loopVal q) (a + b - 2 * i) ≠ 0 := hd _ (by omega)
    rw [hE M₁ hM₁ c hc i hi', hE M₂ hM₂ c' hc' i hi', Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_add]; field_simp
  rw [h1, hc, hc', hL, Finset.sum_congr rfl hR, Finset.sum_comm (s := (Finset.range (min a b + 1)).filter P),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm (s := (Finset.range (min a b + 1)).filter P), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_filter_add_sum_filter_not (Finset.range (min a b + 1)) P,
    add_sub_cancel_left]

end Lightlike.TemperleyLieb

open Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- **Gluing two closed networks along a pair of bands at the root of unity.** At `q = e^{±iπ/r}`,
`1 ≤ a, b ≤ r - 2`, for families `M₁(θ)`, `M₂(θ)` in the Temperley–Lieb algebra with continuous entries,
`tr (Q M₁ Q M₂) = Σ_{i within the level} Δ_i⁻¹ tr (E_i M₁) tr (E_i M₂)`. -/
theorem mtr_glue_root {r a b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {M₁ M₂ : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hM₁ : ∀ θ, M₁ θ ∈ CSub (qE θ) (a + b - 1)) (hM₂ : ∀ θ, M₂ θ ∈ CSub (qE θ) (a + b - 1))
    (hM₁n : EntryCont (a + b) (a + b) M₁ θ₀) (hM₂n : EntryCont (a + b) (a + b) M₂ θ₀)
    (hM₁2 : EntryCont (2 * (a + b)) (2 * (a + b)) M₁ θ₀) (hM₂2 : EntryCont (2 * (a + b)) (2 * (a + b)) M₂ θ₀) :
    mtr (qE θ₀) (a + b) (Qab (qE θ₀) a b * M₁ θ₀ * Qab (qE θ₀) a b * M₂ θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (chebD (loopVal (qE θ₀)) (a + b - 2 * i))⁻¹ *
          (mtr (qE θ₀) (a + b) (Eop (qE θ₀) a b i * M₁ θ₀) * mtr (qE θ₀) (a + b) (Eop (qE θ₀) a b i * M₂ θ₀)) := by
  classical
  have hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set In := (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2) with hIn
  set Out := (Finset.range (min a b + 1)).filter (fun i => ¬ (a + b - i ≤ r - 2)) with hOut
  let F : ℝ → ℂ := fun θ => mtr (qE θ) (a + b) (Qab (qE θ) a b * M₁ θ * Qab (qE θ) a b * M₂ θ) -
    ∑ i ∈ In, (chebD (loopVal (qE θ)) (a + b - 2 * i))⁻¹ *
      (mtr (qE θ) (a + b) (Eop (qE θ) a b i * M₁ θ) * mtr (qE θ) (a + b) (Eop (qE θ) a b i * M₂ θ))
  let g : ℝ → ℕ → ℂ := fun θ t =>
    ∑ i ∈ Out, lamRec (qE θ) a b i ^ t * chebD (loopVal (qE θ)) (a + b - 2 * i)
  have hQ2 := entryCont_Qab (N := 2 * (a + b)) (by omega) θ₀ hd
  have hFc : ContinuousAt F θ₀ := by
    refine (continuousAt_mtr (((hQ2.mul hM₁2).mul hQ2).mul hM₂2)).sub ?_
    refine tendsto_finset_sum _ fun i hi => ?_
    have hi' := Finset.mem_filter.mp hi
    have := Finset.mem_range.mp hi'.1
    have hE := entryCont_Eop (N := 2 * (a + b)) hθ₀ hr (by omega) (by omega) (by omega) ha' hb' hi'.2
    exact ((continuous_chebD_qE _).continuousAt.inv₀ (hθ₀.chebD_ne hr (by omega))).mul
      ((continuousAt_mtr (hE.mul hM₁2)).mul (continuousAt_mtr (hE.mul hM₂2)))
  have hgen := eventually_generic θ₀ (a + b)
  have hspan : ∀ (M : ℝ → Module.End ℂ (ModelSpace ℂ)), (∀ θ, M θ ∈ CSub (qE θ) (a + b - 1)) → ∀ θ,
      ((∀ t, t ≤ a + b → chebD (loopVal (qE θ)) t ≠ 0) ∧
      (∀ j, 1 ≤ j → j ≤ a + b + 1 → ((qE θ : ℂˣ) : ℂ) ^ (2 * j) ≠ 1) ∧ loopVal (qE θ) ≠ 0) →
      ∃ c : Fin (min a b + 1) → ℂ, ∑ t, c t • (Qab (qE θ) a b * junctionOp (qE θ) a b ^ (t : ℕ)) =
        Qab (qE θ) a b * M θ * Qab (qE θ) a b := fun M hM θ hG =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (Qab_sandwich_mem_span (qE θ) hG.2.2 ha hb hG.1 hG.2.1 (hM θ))
  choose! c₁ hc₁ using hspan M₁ hM₁
  choose! c₂ hc₂ using hspan M₂ hM₂
  have hexp : ∀ᶠ θ in 𝓝[≠] θ₀, F θ = ∑ t, ∑ s, c₁ θ t * c₂ θ s * g θ ((t : ℕ) + s) := by
    filter_upwards [hgen] with θ hG
    exact mtr_glue_sub (qE θ) hG.2.2 ha hb hG.1 hG.2.1 (fun i => a + b - i ≤ r - 2) (hM₁ θ) (hM₂ θ) (c₁ θ) (c₂ θ)
      (hc₁ θ hG).symm (hc₂ θ hG).symm
  have hl₁ := tendsto_coef_root hθ₀ hr ha hb ha' hb' hM₁n c₁
    (by filter_upwards [hgen] with θ hG; exact (hc₁ θ hG).symm)
  have hl₂ := tendsto_coef_root hθ₀ hr ha hb ha' hb' hM₂n c₂
    (by filter_upwards [hgen] with θ hG; exact (hc₂ θ hG).symm)
  choose L₁ hL₁ using hl₁
  choose L₂ hL₂ using hl₂
  have hg : ∀ t, Tendsto (fun θ => g θ t) (𝓝[≠] θ₀) (𝓝 0) := by
    intro t
    have h0 : g θ₀ t = 0 := by
      rcases hθ₀ with h | h
      · rw [h]; exact power_sum_above_root hr ha' hb' t
      · simp only [g, h, lamRec_qE_neg, loopVal_qE_neg]; exact power_sum_above_root hr ha' hb' t
    rw [← h0]
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine tendsto_finset_sum _ fun i hi => ?_
    exact ((continuousAt_lamRec θ₀ i a b hd).pow t).mul (continuous_chebD_qE _).continuousAt
  have hT : Tendsto F (𝓝[≠] θ₀) (𝓝 0) := by
    have : Tendsto (fun θ => ∑ t, ∑ s, c₁ θ t * c₂ θ s * g θ ((t : ℕ) + s)) (𝓝[≠] θ₀)
        (𝓝 (∑ t : Fin (min a b + 1), ∑ s : Fin (min a b + 1), L₁ t * L₂ s * 0)) :=
      tendsto_finset_sum _ fun t _ => tendsto_finset_sum _ fun s _ => ((hL₁ t).mul (hL₂ s)).mul (hg _)
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this.congr' (hexp.mono fun θ h => h.symm)
  have hF0 : F θ₀ = 0 := tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT
  exact sub_eq_zero.mp hF0

end Lightlike.TV
