import Lightlike.TemperleyLieb.JunctionGrading

/-!
# A cyclic vector of the junction element

Let `Q = p_a ⊗ p_b` and `J = Q e_{a-1} Q`, `v = Q |0^a 1^m 0…⟩` with `m ≤ a, b`. Below the root of unity
(`[i] ≠ 0` up to `max a b` and `q^{2i} ≠ 1` below `max a b`, which holds at `q = e^{iπ/r}` for `a, b ≤ r - 2`) the
Dicke functional of the sector with `t` ones in the first block does not vanish on `J^t v` for `t ≤ m`
(`dickeFun_junctionOp_pow_ne`). Since `J^t v` has at most `t` ones in the first block (`SuppA.of_junctionOp_pow`),
the vectors `v, J v, …, J^m v` are triangular against these functionals.

The steps: the common kernel of the block generators on one sector is the line of the Dicke vector
(`kernel_sector_ratio`); the hop of that line across the junction pairs with the next Dicke functional to a
constrained Gaussian sum (`dickeFun_hop`); that sum is a product of two Gaussian binomials in `q²`
(`junction_sum`, `qGaussSum_eq_sum`, `qGaussSum_mul`), which do not vanish below the root (`qGaussSum_ne_zero`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The swap of the bits at `j, j+1`. -/
abbrev swapAt (j : ℕ) (σ : ℕ → Bool) : ℕ → Bool := set2 σ j (σ (j + 1)) (σ j)

/-- **Vanishing on a swap-invariant set of sequences is kept by `e_j`.** -/
lemma modelE_vanish (q : kˣ) {j : ℕ} {Z : (ℕ → Bool) → Prop} (hZ : ∀ σ, Z (swapAt j σ) ↔ Z σ)
    {w : ModelSpace k} (hw : ∀ σ, Z σ → w σ = 0) : ∀ σ, Z σ → modelE q j w σ = 0 := by
  intro σ hσ
  have hsw : Z (swapAt j σ) := (hZ σ).mpr hσ
  rcases h0 : σ j with _ | _ <;> rcases h1 : σ (j + 1) with _ | _
  · exact modelE_coeff_eq q w (by rw [h0, h1])
  · rw [modelE_coeff_FT q w h0 h1, hw σ hσ, mul_zero, sub_zero]
    simp only [swapAt, h0, h1] at hsw; exact hw _ hsw
  · rw [modelE_coeff_TF q w h0 h1, hw σ hσ, mul_zero, sub_zero]
    simp only [swapAt, h0, h1] at hsw; exact hw _ hsw
  · exact modelE_coeff_eq q w (by rw [h0, h1])

/-- **Restriction to a swap-invariant set commutes with `e_j`.** -/
lemma modelE_filter (q : kˣ) {j : ℕ} {Z : (ℕ → Bool) → Prop} [DecidablePred Z]
    (hZ : ∀ σ, Z (swapAt j σ) ↔ Z σ) (w : ModelSpace k) :
    modelE q j (Finsupp.filter Z w) = Finsupp.filter Z (modelE q j w) := by
  ext σ
  rw [Finsupp.filter_apply]
  have hsw := hZ σ
  rcases h0 : σ j with _ | _ <;> rcases h1 : σ (j + 1) with _ | _
  · rw [modelE_coeff_eq q _ (by rw [h0, h1]), modelE_coeff_eq q _ (by rw [h0, h1])]; simp
  · simp only [swapAt, h0, h1] at hsw
    rw [modelE_coeff_FT q _ h0 h1, modelE_coeff_FT q _ h0 h1, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hz : Z σ
    · rw [if_pos (hsw.mpr hz), if_pos hz, if_pos hz]
    · rw [if_neg (fun h => hz (hsw.mp h)), if_neg hz, if_neg hz]; ring
  · simp only [swapAt, h0, h1] at hsw
    rw [modelE_coeff_TF q _ h0 h1, modelE_coeff_TF q _ h0 h1, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hz : Z σ
    · rw [if_pos (hsw.mpr hz), if_pos hz, if_pos hz]
    · rw [if_neg (fun h => hz (hsw.mp h)), if_neg hz, if_neg hz]; ring
  · rw [modelE_coeff_eq q _ (by rw [h0, h1]), modelE_coeff_eq q _ (by rw [h0, h1])]; simp

/-- **A property kept by the generators is kept by the Jones–Wenzl projector.** -/
lemma jwAt_induction (q : kˣ) (s : ℕ) {P : ModelSpace k → Prop} (hadd : ∀ v w, P v → P w → P (v + w))
    (hsmul : ∀ (c : k) w, P w → P (c • w)) : ∀ n, (∀ j, j + 2 ≤ n → ∀ w, P w → P (modelE q (j + s) w)) →
    ∀ w, P w → P (jwAt q s n w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hE w hw
    match n, ih, hE with
    | 0, _, _ => simpa [jwAt, jw_zero] using hw
    | 1, _, _ => simpa [jwAt, jw_one] using hw
    | m + 2, ih, hE =>
      have h1 := ih (m + 1) (by omega) (fun j hj => hE j (by omega))
      have e : jwAt q s (m + 2) w = jwAt q s (m + 1) w +
          (-(chebD (loopVal q) m / chebD (loopVal q) (m + 1))) •
            jwAt q s (m + 1) (modelE q (m + s) (jwAt q s (m + 1) w)) := by
        show (jw (loopVal q) (fun j => modelE q (j + s)) (m + 1) -
            (chebD (loopVal q) m / chebD (loopVal q) (m + 1)) •
              (jw (loopVal q) (fun j => modelE q (j + s)) (m + 1) * modelE q (m + s) *
                jw (loopVal q) (fun j => modelE q (j + s)) (m + 1))) w = _
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, neg_smul,
          sub_eq_add_neg]
        rfl
      rw [e]
      exact hadd _ _ (h1 w hw) (hsmul _ _ (h1 _ (hE m (by omega) _ (h1 w hw))))

/-- Vanishing on a set invariant under the swaps inside `[s, s + n)` is kept by `p_n` there. -/
lemma jwAt_vanish (q : kˣ) {s n : ℕ} {Z : (ℕ → Bool) → Prop}
    (hZ : ∀ j, j + 2 ≤ n → ∀ σ, Z (swapAt (j + s) σ) ↔ Z σ) {w : ModelSpace k} (hw : ∀ σ, Z σ → w σ = 0) :
    ∀ σ, Z σ → jwAt q s n w σ = 0 :=
  jwAt_induction q s (P := fun w => ∀ σ, Z σ → w σ = 0)
    (fun v w hv hw σ h => by rw [Finsupp.add_apply, hv σ h, hw σ h, add_zero])
    (fun c w hw σ h => by rw [Finsupp.smul_apply, hw σ h, smul_zero])
    n (fun j hj w hw => modelE_vanish q (hZ j hj) hw) w hw

/-- `p_n` at `[s, s + n)` commutes with the restriction to a set invariant under the swaps there. -/
lemma jwAt_filter (q : kˣ) {s n : ℕ} {Z : (ℕ → Bool) → Prop} [DecidablePred Z]
    (hZ : ∀ j, j + 2 ≤ n → ∀ σ, Z (swapAt (j + s) σ) ↔ Z σ) (w : ModelSpace k) :
    jwAt q s n (Finsupp.filter Z w) = Finsupp.filter Z (jwAt q s n w) := by
  have key : ∀ x : ModelSpace k, (∀ σ, ¬ Z σ → x σ = 0) → ∀ σ, ¬ Z σ → jwAt q s n x σ = 0 :=
    fun x hx => jwAt_vanish q (Z := fun σ => ¬ Z σ) (fun j hj σ => not_congr (hZ j hj σ)) hx
  have key2 : ∀ x : ModelSpace k, (∀ σ, Z σ → x σ = 0) → ∀ σ, Z σ → jwAt q s n x σ = 0 :=
    fun x hx => jwAt_vanish q hZ hx
  have hsplit : w = Finsupp.filter Z w + Finsupp.filter (fun σ => ¬ Z σ) w := (Finsupp.filter_add_filter_not _ _).symm
  ext σ
  rw [Finsupp.filter_apply]
  conv_rhs => rw [hsplit, map_add]
  by_cases hz : Z σ
  · rw [if_pos hz, Finsupp.add_apply, key2 (Finsupp.filter (fun σ => ¬ Z σ) w)
      (fun τ hτ => by rw [Finsupp.filter_apply, if_neg (not_not.mpr hτ)]) σ hz, add_zero]
  · rw [if_neg hz]
    exact key (Finsupp.filter Z w) (fun τ hτ => by rw [Finsupp.filter_apply, if_neg hτ]) σ hz

lemma onesIn_add (A B : ℕ) (σ : ℕ → Bool) : onesIn 0 (A + B) σ = onesIn 0 A σ + onesIn A B σ := by
  unfold onesIn
  rw [zero_add, zero_add, ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
  · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 A (A + B))

/-- The swaps inside the two blocks keep the numbers of ones in both blocks. -/
lemma onesIn_swap_Jab {a b j : ℕ} (hj : Jab a b j) (σ : ℕ → Bool) :
    onesIn 0 a (swapAt j σ) = onesIn 0 a σ ∧ onesIn a b (swapAt j σ) = onesIn a b σ := by
  have h1 : onesIn 0 a (swapAt j σ) = onesIn 0 a σ :=
    onesIn_swap (by rcases hj with h | h; exact Or.inl h; exact Or.inr h.1) σ
  have h2 : onesIn 0 (a + b) (swapAt j σ) = onesIn 0 (a + b) σ :=
    onesIn_swap (by rcases hj with h | h; exact Or.inl (by omega); exact Or.inl h.2) σ
  rw [onesIn_add, onesIn_add] at h2
  exact ⟨h1, by omega⟩

/-- **Two sorted sequences of the window with the same numbers of ones in the blocks are equal.** -/
lemma sorted_unique {a b : ℕ} {σ τ : ℕ → Bool} (hσ : σ ∈ tailZero (a + b)) (hτ : τ ∈ tailZero (a + b))
    (hsσ : SortedAt (Jab a b) σ) (hsτ : SortedAt (Jab a b) τ) (h1 : onesIn 0 a σ = onesIn 0 a τ)
    (h2 : onesIn a b σ = onesIn a b τ) : σ = τ := by
  have mono : ∀ ρ : ℕ → Bool, SortedAt (Jab a b) ρ → ∀ p, Jab a b p → ρ p = true → ρ (p + 1) = true := by
    intro ρ hρ p hp h
    by_contra hc
    exact hρ p hp ⟨h, by simpa using hc⟩
  funext p
  by_cases hpa : p < a
  · exact block_ext 0 a (fun r _ hr => mono σ hsσ r (Or.inl (by omega)))
      (fun r _ hr => mono τ hsτ r (Or.inl (by omega))) h1 p (Nat.zero_le _) (by omega)
  · by_cases hpb : p < a + b
    · exact block_ext a b (fun r hr hr' => mono σ hsσ r (Or.inr ⟨hr, by omega⟩))
        (fun r hr hr' => mono τ hsτ r (Or.inr ⟨hr, by omega⟩)) h2 p (by omega) hpb
    · rw [hσ p (by omega), hτ p (by omega)]

lemma posSum_le_sq (N : ℕ) (σ : ℕ → Bool) : posSum N σ ≤ N * N := by
  unfold posSum
  calc ∑ p ∈ Finset.range N, (if σ p then p else 0) ≤ ∑ p ∈ Finset.range N, N := by
        refine Finset.sum_le_sum fun p hp => ?_
        split_ifs
        · exact (Finset.mem_range.mp hp).le
        · exact Nat.zero_le _
    _ = N * N := by simp [mul_comm]

/-- **The common kernel of the block generators, on one sector, is the Dicke line**: the coefficients are
proportional to `q^{pos σ}`. -/
theorem kernel_sector_ratio (q : kˣ) {a b s u : ℕ} {w : ModelSpace k}
    (hk : ∀ j, Jab a b j → modelE q j w = 0) :
    ∀ σ τ, (σ ∈ tailZero (a + b) ∧ onesIn 0 a σ = s ∧ onesIn a b σ = u) →
      (τ ∈ tailZero (a + b) ∧ onesIn 0 a τ = s ∧ onesIn a b τ = u) →
      w σ * (q : k) ^ posSum (a + b) τ = w τ * (q : k) ^ posSum (a + b) σ := by
  set n := a + b
  have hq : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by simp
  -- swapping an unsorted pair stays in the sector and raises `posSum`
  have step : ∀ ρ, (ρ ∈ tailZero n ∧ onesIn 0 a ρ = s ∧ onesIn a b ρ = u) → ¬ SortedAt (Jab a b) ρ →
      ∃ ρ', (ρ' ∈ tailZero n ∧ onesIn 0 a ρ' = s ∧ onesIn a b ρ' = u) ∧ posSum n ρ' = posSum n ρ + 1 ∧
        w ρ = ((q⁻¹ : kˣ) : k) * w ρ' := by
    intro ρ hρ hns
    simp only [SortedAt, not_forall, not_not] at hns
    obtain ⟨j, hjJ, h0, h1⟩ := hns
    have hjn : j + 2 ≤ n := by rcases hjJ with h | h <;> omega
    have hsw : set2 ρ j false true = swapAt j ρ := by simp only [swapAt, h0, h1]
    have hc := onesIn_swap_Jab hjJ ρ
    rw [← hsw] at hc
    refine ⟨set2 ρ j false true, ⟨set2_mem_tailZero hjn hρ.1 _ _, by rw [hc.1, hρ.2.1], by rw [hc.2, hρ.2.2]⟩,
      posSum_swap hjn h0 h1, kernel_relation q (hk j hjJ) h0 h1⟩
  have key : ∀ M, ∀ σ τ, (σ ∈ tailZero n ∧ onesIn 0 a σ = s ∧ onesIn a b σ = u) →
      (τ ∈ tailZero n ∧ onesIn 0 a τ = s ∧ onesIn a b τ = u) →
      (n * n - posSum n σ) + (n * n - posSum n τ) = M →
      w σ * (q : k) ^ posSum n τ = w τ * (q : k) ^ posSum n σ := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro σ τ hσ hτ hM
      by_cases hsσ : SortedAt (Jab a b) σ
      · by_cases hsτ : SortedAt (Jab a b) τ
        · rw [sorted_unique hσ.1 hτ.1 hsσ hsτ (hσ.2.1.trans hτ.2.1.symm) (hσ.2.2.trans hτ.2.2.symm)]
        · obtain ⟨τ', hτ', hp, hw⟩ := step τ hτ hsτ
          have hb := posSum_le_sq n τ'
          have := ih _ (by omega) σ τ' hσ hτ' rfl
          rw [hp, pow_succ] at this
          rw [hw]
          linear_combination ((q⁻¹ : kˣ) : k) * this - (w σ * (q : k) ^ posSum n τ) * hq
      · obtain ⟨σ', hσ', hp, hw⟩ := step σ hσ hsσ
        have hb := posSum_le_sq n σ'
        have := ih _ (by omega) σ' τ hσ' hτ rfl
        rw [hp, pow_succ] at this
        rw [hw]
        linear_combination ((q⁻¹ : kˣ) : k) * this + (w τ * (q : k) ^ posSum n σ) * hq
  exact fun σ τ hσ hτ => key _ σ τ hσ hτ rfl

/-- Moving the last one of the first block across the junction lowers its count by one. -/
lemma onesIn_junction_down {a : ℕ} (ha : 1 ≤ a) {ρ : ℕ → Bool} (h : ρ (a - 1) = true) (x : Bool) :
    onesIn 0 a (set2 ρ (a - 1) false x) + 1 = onesIn 0 a ρ := by
  rw [onesIn_eq_sum, onesIn_eq_sum]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ p ∈ Finset.range c, (if set2 ρ c false x p then 1 else 0) =
      ∑ p ∈ Finset.range c, (if ρ p then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    simp [set2, Function.update_apply, show p ≠ c by omega, show p ≠ c + 1 by omega]
  rw [hrest, h]
  simp [set2]

lemma onesIn_junction_up {a : ℕ} (ha : 1 ≤ a) {ρ : ℕ → Bool} (h : ρ (a - 1) = false) (x : Bool) :
    onesIn 0 a (set2 ρ (a - 1) true x) = onesIn 0 a ρ + 1 := by
  rw [onesIn_eq_sum, onesIn_eq_sum]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ p ∈ Finset.range c, (if set2 ρ c true x p then 1 else 0) =
      ∑ p ∈ Finset.range c, (if ρ p then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    simp [set2, Function.update_apply, show p ≠ c by omega, show p ≠ c + 1 by omega]
  rw [hrest, h]
  simp [set2]

/-- The hop `(1,0) → (0,1)` at the junction raises the count of the second block by one. -/
lemma onesIn_junction_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ρ : ℕ → Bool} (h0 : ρ (a - 1) = true)
    (h1 : ρ a = false) : onesIn a b (set2 ρ (a - 1) false true) = onesIn a b ρ + 1 := by
  have hsw : set2 ρ (a - 1) false true = swapAt (a - 1) ρ := by
    simp only [swapAt, h0, show a - 1 + 1 = a by omega, h1]
  have ht : onesIn 0 (a + b) (set2 ρ (a - 1) false true) = onesIn 0 (a + b) ρ := by
    rw [hsw]; exact onesIn_swap (Or.inl (by omega)) ρ
  have hd := onesIn_junction_down ha h0 true
  rw [onesIn_add, onesIn_add] at ht
  omega

open Classical in
lemma dickeFun_apply (q : kˣ) (n a s : ℕ) (w : ModelSpace k) :
    dickeFun q n a s w = ∑ σ ∈ winSet n, (if onesIn 0 a σ = s then (q : k) ^ posSum n σ else 0) * w σ := by
  simp only [dickeFun, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]

lemma dickeFun_eq_zero_of (q : kˣ) {n a s : ℕ} {w : ModelSpace k} (hw : ∀ σ, onesIn 0 a σ = s → w σ = 0) :
    dickeFun q n a s w = 0 := by
  classical
  rw [dickeFun_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h
  · rw [hw σ h, mul_zero]
  · rw [zero_mul]

open Classical in
/-- **The Dicke functional of the next sector on the hop of a Dicke line.** If `T` lives on the sector
`(t, u+1)` of the window with coefficients proportional to `q^{pos}`, then the functional of the sector `t+1`
on `e_{a-1} T` is a constrained Gaussian sum in `q²`. -/
theorem dickeFun_hop (q : kˣ) {a b t u : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {T : ModelSpace k}
    (hT : ∀ σ, ¬(σ ∈ tailZero (a + b) ∧ onesIn 0 a σ = t ∧ onesIn a b σ = u + 1) → T σ = 0)
    (hrat : ∀ σ τ, (σ ∈ tailZero (a + b) ∧ onesIn 0 a σ = t ∧ onesIn a b σ = u + 1) →
      (τ ∈ tailZero (a + b) ∧ onesIn 0 a τ = t ∧ onesIn a b τ = u + 1) →
      T σ * (q : k) ^ posSum (a + b) τ = T τ * (q : k) ^ posSum (a + b) σ)
    {τ₀ : ℕ → Bool} (hτ₀ : τ₀ ∈ tailZero (a + b) ∧ onesIn 0 a τ₀ = t ∧ onesIn a b τ₀ = u + 1) :
    (q : k) ^ posSum (a + b) τ₀ * dickeFun q (a + b) a (t + 1) (modelE q (a - 1) T) =
      T τ₀ * (q : k) * ∑ ρ ∈ winSet (a + b),
        (if onesIn 0 a ρ = t + 1 ∧ onesIn a b ρ = u ∧ ρ (a - 1) = true ∧ ρ a = false then
          (q : k) ^ (2 * posSum (a + b) ρ) else 0) := by
  rw [dickeFun_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρw => ?_
  have hρ := mem_winSet.mp hρw
  have hj : a - 1 + 1 = a := by omega
  by_cases hc : onesIn 0 a ρ = t + 1
  · rw [if_pos hc]
    have hTρ : T ρ = 0 := hT ρ (fun h => by omega)
    rcases h0 : ρ (a - 1) with _ | _ <;> rcases h1 : ρ a with _ | _
    · rw [modelE_coeff_eq q _ (by rw [h0, hj, h1])]; simp
    · rw [if_neg (by simp)]
      have h1' : ρ (a - 1 + 1) = true := by rw [hj, h1]
      rw [modelE_coeff_FT q _ h0 h1', hTρ, hT _ (fun h => by
        have := onesIn_junction_up ha h0 false; omega)]
      simp
    · have h1' : ρ (a - 1 + 1) = false := by rw [hj, h1]
      rw [modelE_coeff_TF q _ h0 h1', hTρ, mul_zero, sub_zero]
      have hdn := onesIn_junction_down ha h0 true
      have hrt := onesIn_junction_right ha hb h0 h1
      by_cases hu : onesIn a b ρ = u
      · rw [if_pos ⟨hc, hu, rfl, rfl⟩]
        have hmem : set2 ρ (a - 1) false true ∈ tailZero (a + b) ∧ onesIn 0 a (set2 ρ (a - 1) false true) = t ∧
            onesIn a b (set2 ρ (a - 1) false true) = u + 1 :=
          ⟨set2_mem_tailZero (by omega) hρ _ _, by omega, by omega⟩
        have hr := hrat _ τ₀ hmem hτ₀
        rw [posSum_swap (by omega) h0 h1'] at hr
        linear_combination (q : k) ^ posSum (a + b) ρ * hr
      · rw [if_neg (fun h => hu h.2.1), hT _ (fun h => by omega)]
        simp
    · rw [modelE_coeff_eq q _ (by rw [h0, hj, h1])]; simp
  · rw [if_neg hc, if_neg (fun h => hc h.1)]; simp

/-! ### Gaussian sums -/



/-- The Gaussian sums `Σ x^{pos σ}` over the sequences of length `L` with `c` ones, by the Pascal recursion. -/
def qGaussSum (x : k) : ℕ → ℕ → k
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | L + 1, 0 => qGaussSum x L 0
  | L + 1, c + 1 => qGaussSum x L (c + 1) + x ^ L * qGaussSum x L c

/-- The `q`-factorial `F(n) = Π_{i<n} (1 - x^{i+1})`. -/
def qfacG (x : k) (n : ℕ) : k := ∏ i ∈ Finset.range n, (1 - x ^ (i + 1))

lemma qGaussSum_zero_right (x : k) : ∀ L, qGaussSum x L 0 = 1
  | 0 => rfl
  | L + 1 => by rw [qGaussSum, qGaussSum_zero_right x L]

lemma qGaussSum_of_lt (x : k) : ∀ L c, L < c → qGaussSum x L c = 0
  | 0, c + 1, _ => rfl
  | L + 1, c + 1, h => by rw [qGaussSum, qGaussSum_of_lt x L (c + 1) (by omega), qGaussSum_of_lt x L c (by omega), mul_zero, add_zero]

/-- **The closed form of the Gaussian sums**: `G(L,c) F(c) F(L-c) = x^{c(c-1)/2} F(L)`. -/
theorem qGaussSum_mul (x : k) : ∀ L c, c ≤ L → qGaussSum x L c * qfacG x c * qfacG x (L - c) = x ^ (c * (c - 1) / 2) * qfacG x L
  | L, 0, _ => by simp [qGaussSum_zero_right, qfacG]
  | L + 1, c + 1, h => by
    rcases Nat.lt_or_ge c L with hc | hc
    · obtain ⟨d, rfl⟩ : ∃ d, L = d + c + 1 := ⟨L - c - 1, by omega⟩
      have ih1 := qGaussSum_mul x (d + c + 1) (c + 1) (by omega)
      have ih2 := qGaussSum_mul x (d + c + 1) c (by omega)
      rw [show d + c + 1 - (c + 1) = d by omega] at ih1
      rw [show d + c + 1 - c = d + 1 by omega] at ih2
      rw [qGaussSum, show d + c + 1 + 1 - (c + 1) = d + 1 by omega]
      have hF : ∀ n, qfacG x (n + 1) = qfacG x n * (1 - x ^ (n + 1)) := fun n => by
        rw [qfacG, Finset.prod_range_succ]; rfl
      have hT : ∀ c : ℕ, (c + 1) * (c + 1 - 1) / 2 = c * (c - 1) / 2 + c := fun c => by
        rcases c with _ | c
        · simp
        · have h2 : (c + 1 + 1) * (c + 1 + 1 - 1) = (c + 1) * (c + 1 - 1) + 2 * (c + 1) := by
            rw [show c + 1 + 1 - 1 = c + 1 by omega, show c + 1 - 1 = c by omega]; ring
          rw [h2, Nat.add_mul_div_left _ _ (by norm_num)]
      rw [hT c] at ih1 ⊢
      set e := c * (c - 1) / 2
      have key : (qGaussSum x (d + c + 1) (c + 1) + x ^ (d + c + 1) * qGaussSum x (d + c + 1) c) * qfacG x (c + 1) *
          qfacG x (d + 1) = (qGaussSum x (d + c + 1) (c + 1) * qfacG x (c + 1) * qfacG x d) * (1 - x ^ (d + 1)) +
          x ^ (d + c + 1) * (qGaussSum x (d + c + 1) c * qfacG x c * qfacG x (d + 1)) * (1 - x ^ (c + 1)) := by
        rw [hF d, hF c]; ring
      rw [key, ih1, ih2, hF (d + c + 1)]
      ring
    · have hcL : c = L := by omega
      subst hcL
      rw [qGaussSum, qGaussSum_of_lt x c (c + 1) (by omega), zero_add, Nat.sub_self]
      have ih := qGaussSum_mul x c c le_rfl
      rw [Nat.sub_self] at ih
      have hF2 : qfacG x (c + 1) = qfacG x c * (1 - x ^ (c + 1)) := by rw [qfacG, Finset.prod_range_succ]; rfl
      have hpow : x ^ c * x ^ (c * (c - 1) / 2) = x ^ ((c + 1) * (c + 1 - 1) / 2) := by
        rw [← pow_add]; congr 1
        rcases c with _ | c
        · simp
        · have h2 : (c + 1 + 1) * (c + 1 + 1 - 1) = (c + 1) * (c + 1 - 1) + 2 * (c + 1) := by
            rw [show c + 1 + 1 - 1 = c + 1 by omega, show c + 1 - 1 = c by omega]; ring
          rw [h2, Nat.add_mul_div_left _ _ (by norm_num)]; omega
      calc x ^ c * qGaussSum x c c * qfacG x (c + 1) * qfacG x 0
          = x ^ c * (qGaussSum x c c * qfacG x c * qfacG x 0) * (1 - x ^ (c + 1)) := by rw [hF2]; ring
        _ = x ^ ((c + 1) * (c + 1 - 1) / 2) * qfacG x (c + 1) := by
            rw [ih, hF2, ← mul_assoc, ← mul_assoc, hpow]

/-- **The Gaussian sums do not vanish** when `x^i ≠ 1` for `1 ≤ i ≤ L`. -/
theorem qGaussSum_ne_zero {x : k} {L c : ℕ} (hx0 : x ≠ 0) (hc : c ≤ L) (hx : ∀ i, 1 ≤ i → i ≤ L → x ^ i ≠ 1) :
    qGaussSum x L c ≠ 0 := by
  have hF : ∀ n, n ≤ L → qfacG x n ≠ 0 := by
    intro n hn
    unfold qfacG
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := Finset.mem_range.mp hi
    exact sub_ne_zero.mpr (Ne.symm (hx (i + 1) (by omega) (by omega)))
  intro h0
  have := qGaussSum_mul x L c hc
  rw [h0, zero_mul, zero_mul] at this
  exact mul_ne_zero (pow_ne_zero _ hx0) (hF L le_rfl) this.symm


/-! ### Concatenation of window sequences -/


/-- Concatenation of a sequence on `[0, A)` with a sequence placed at `[A, ∞)`. -/
def seqCat (A : ℕ) (α β : ℕ → Bool) : ℕ → Bool := fun p => if p < A then α p else β (p - A)

lemma seqCat_lt {A p : ℕ} (α β : ℕ → Bool) (h : p < A) : seqCat A α β p = α p := if_pos h

lemma seqCat_ge {A p : ℕ} (α β : ℕ → Bool) (h : A ≤ p) : seqCat A α β p = β (p - A) := if_neg (by omega)

lemma seqCat_mem {A B : ℕ} {α β : ℕ → Bool} (hα : α ∈ tailZero A) (hβ : β ∈ tailZero B) :
    seqCat A α β ∈ tailZero (A + B) := by
  intro p hp; rw [seqCat_ge α β (by omega)]; exact hβ (p - A) (by omega)

lemma onesIn_seqCat_left (A : ℕ) (α β : ℕ → Bool) : onesIn 0 A (seqCat A α β) = onesIn 0 A α := by
  unfold onesIn; congr 1
  apply Finset.filter_congr
  intro p hp
  rw [seqCat_lt α β (by simp only [Finset.mem_Ico] at hp; omega)]

lemma onesIn_seqCat_right (A B : ℕ) (α β : ℕ → Bool) : onesIn A B (seqCat A α β) = onesIn 0 B β := by
  unfold onesIn
  refine Finset.card_bij (fun p _ => p - A) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
    rw [seqCat_ge α β (by omega)] at hp; exact ⟨⟨by omega, by omega⟩, hp.2⟩
  · intro p hp p' hp' h
    rw [Finset.mem_filter, Finset.mem_Ico] at hp hp'; omega
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    refine ⟨p + A, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico, seqCat_ge α β (by omega), Nat.add_sub_cancel]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩

lemma seqCat_split (A : ℕ) (σ : ℕ → Bool) :
    seqCat A (fun p => if p < A then σ p else false) (fun p => σ (p + A)) = σ := by
  funext p
  by_cases h : p < A
  · rw [seqCat_lt _ _ h, if_pos h]
  · rw [seqCat_ge _ _ (by omega), Nat.sub_add_cancel (by omega)]

lemma posSum_seqCat (A B : ℕ) (α β : ℕ → Bool) :
    posSum (A + B) (seqCat A α β) = posSum A α + (posSum B β + A * onesIn 0 B β) := by
  unfold posSum
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp [seqCat, Finset.mem_range.mp hp]
  · rw [onesIn_eq_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [seqCat, show ¬ (A + p < A) by omega, if_false, Nat.add_sub_cancel_left]
    split_ifs <;> ring

open Classical in
/-- **Splitting a window sum** into the sums over the two blocks. -/
theorem sum_winSet_add {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : (ℕ → Bool) → M) :
    ∑ σ ∈ winSet (A + B), f σ = ∑ α ∈ winSet A, ∑ β ∈ winSet B, f (seqCat A α β) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun σ => (fun p => if p < A then σ p else false, fun p => σ (p + A)))
    (fun x => seqCat A x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσ' := mem_winSet.mp hσ
    simp only [Finset.mem_product, mem_winSet]
    exact ⟨fun p hp => by simp [show ¬ p < A by omega], fun p hp => hσ' (p + A) (by omega)⟩
  · intro x hx
    simp only [Finset.mem_product, mem_winSet] at hx
    exact mem_winSet.mpr (seqCat_mem hx.1 hx.2)
  · intro σ _
    exact seqCat_split A σ
  · intro x hx
    simp only [Finset.mem_product, mem_winSet] at hx
    ext p
    · simp only [seqCat]; split_ifs with h
      · rfl
      · exact (hx.1 p (by omega)).symm
    · simp [seqCat]
  · intro σ _; rw [seqCat_split]

/-- The sequence with a single one at position `0`. -/
def bitZero : ℕ → Bool := fun p => decide (p = 0)

open Classical in
lemma winSet_one : winSet 1 = ({vacSeq, bitZero} : Finset (ℕ → Bool)) := by
  ext γ
  rw [mem_winSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h0 : γ 0 with _ | _
    · left; funext p; simp only [vacSeq]; rcases p with _ | p
      · exact h0
      · exact h (p + 1) (by omega)
    · right; funext p; rcases p with _ | p
      · simp [bitZero, h0]
      · simp [bitZero, h (p + 1) (by omega)]
  · rintro (rfl | rfl) p hp
    · rfl
    · simp [bitZero]; omega

lemma sum_winSet_one {M : Type*} [AddCommMonoid M] (g : (ℕ → Bool) → M) :
    ∑ γ ∈ winSet 1, g γ = g vacSeq + g bitZero := by
  classical
  rw [winSet_one, Finset.sum_pair]
  intro h; have := congrFun h 0; simp [bitZero, vacSeq] at this

lemma onesIn_seqCat_add (A B : ℕ) (α β : ℕ → Bool) :
    onesIn 0 (A + B) (seqCat A α β) = onesIn 0 A α + onesIn 0 B β := by
  rw [onesIn_add, onesIn_seqCat_left, onesIn_seqCat_right]

/-- **The Gaussian sums are the sums of `x^{pos}` over the window sequences with `c` ones.** -/
theorem qGaussSum_eq_sum (x : k) : ∀ L c, qGaussSum x L c =
    ∑ α ∈ winSet L, (if onesIn 0 L α = c then x ^ posSum L α else 0) := by
  intro L
  induction L with
  | zero =>
    intro c
    rw [winSet_zero, Finset.sum_singleton]
    have h0 : onesIn 0 0 vacSeq = 0 := by simp [onesIn]
    rcases c with _ | c
    · rw [if_pos h0]; simp [qGaussSum, posSum]
    · rw [if_neg (by rw [h0]; omega)]; rfl
  | succ L ih =>
    intro c
    rw [sum_winSet_add L 1]
    simp only [sum_winSet_one, onesIn_seqCat_add, posSum_seqCat]
    have o0 : onesIn 0 1 vacSeq = 0 := by simp [onesIn, vacSeq]
    have o1 : onesIn 0 1 bitZero = 1 := by rw [onesIn_eq_sum]; simp [bitZero]
    have p0 : posSum 1 vacSeq = 0 := by simp [posSum, vacSeq]
    have p1 : posSum 1 bitZero = 0 := by simp [posSum]
    rw [o0, o1, p0, p1]
    simp only [add_zero, zero_add, mul_zero, mul_one]
    rw [Finset.sum_add_distrib]
    rcases c with _ | c
    · rw [qGaussSum, ih 0]
      have : ∑ α ∈ winSet L, (if onesIn 0 L α + 1 = 0 then x ^ (posSum L α + L) else 0) = 0 :=
        Finset.sum_eq_zero fun α _ => if_neg (by omega)
      rw [this, add_zero]
    · rw [qGaussSum, ih (c + 1), ih c, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : onesIn 0 L α = c
      · rw [if_pos h, if_pos (show onesIn 0 L α + 1 = c + 1 by omega), pow_add, mul_comm]
      · rw [if_neg h, if_neg (show ¬ (onesIn 0 L α + 1 = c + 1) by omega), mul_zero]

/-- **The constrained Gaussian sum at the junction**: the sequences with the bits `(1, 0)` at `A, A + 1`, `t + 1`
ones in `[0, A + 1)` and `u` ones in `[A + 1, A + B + 2)`. -/
theorem junction_sum (x : k) (A B t u : ℕ) :
    ∑ ρ ∈ winSet (A + 1 + (B + 1)), (if onesIn 0 (A + 1) ρ = t + 1 ∧ onesIn (A + 1) (B + 1) ρ = u ∧
      ρ A = true ∧ ρ (A + 1) = false then x ^ posSum (A + 1 + (B + 1)) ρ else 0) =
      x ^ (A + (A + 2) * u) * qGaussSum x A t * qGaussSum x B u := by
  have hN : A + 1 + (B + 1) = A + (2 + B) := by ring
  have htot : ∀ ρ, onesIn (A + 1) (B + 1) ρ = onesIn 0 (A + (2 + B)) ρ - onesIn 0 (A + 1) ρ := by
    intro ρ; have := onesIn_add (A + 1) (B + 1) ρ; rw [hN] at this; omega
  simp only [htot]
  rw [hN, sum_winSet_add A (2 + B), qGaussSum_eq_sum, qGaussSum_eq_sum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sum_winSet_add 2 B]
  have hδ : ∀ δ ∈ winSet 2, δ ≠ bitZero → ∑ β ∈ winSet B,
      (if onesIn 0 (A + 1) (seqCat A α (seqCat 2 δ β)) = t + 1 ∧
        onesIn 0 (A + (2 + B)) (seqCat A α (seqCat 2 δ β)) - onesIn 0 (A + 1) (seqCat A α (seqCat 2 δ β)) = u ∧
        seqCat A α (seqCat 2 δ β) A = true ∧ seqCat A α (seqCat 2 δ β) (A + 1) = false then
        x ^ posSum (A + (2 + B)) (seqCat A α (seqCat 2 δ β)) else 0) = 0 := by
    intro δ hδw hne
    refine Finset.sum_eq_zero fun β _ => if_neg ?_
    rintro ⟨-, -, h0, h1⟩
    rw [seqCat_ge _ _ le_rfl, Nat.sub_self, seqCat_lt _ _ (by norm_num)] at h0
    rw [seqCat_ge _ _ (by omega), show A + 1 - A = 1 by omega, seqCat_lt _ _ (by norm_num)] at h1
    apply hne; funext p
    rcases p with _ | p
    · simp [bitZero, h0]
    · rcases p with _ | p
      · simp [bitZero, h1]
      · simp only [bitZero]; rw [mem_winSet.mp hδw (p + 2) (by omega)]; simp
  have hzmem : bitZero ∈ winSet 2 := mem_winSet.mpr (fun p hp => by simp [bitZero]; omega)
  rw [Finset.sum_eq_single bitZero hδ (fun h => absurd hzmem h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e1 : onesIn 0 (A + 1) (seqCat A α (seqCat 2 bitZero β)) = onesIn 0 A α + 1 := by
    have h : onesIn 0 1 (seqCat 2 bitZero β) = 1 := by
      rw [onesIn_eq_sum, Finset.sum_range_one, seqCat_lt _ _ (by norm_num)]; rfl
    rw [onesIn_add, onesIn_seqCat_left, onesIn_seqCat_right, h]
  have e2 : onesIn 0 (A + (2 + B)) (seqCat A α (seqCat 2 bitZero β)) = onesIn 0 A α + (1 + onesIn 0 B β) := by
    rw [onesIn_seqCat_add, onesIn_seqCat_add]
    congr 2
  have e3 : posSum (A + (2 + B)) (seqCat A α (seqCat 2 bitZero β)) =
      posSum A α + posSum B β + (A + (A + 2) * onesIn 0 B β) := by
    rw [posSum_seqCat, posSum_seqCat, onesIn_seqCat_add]
    have : posSum 2 bitZero = 0 := by simp [posSum, Finset.sum_range_succ, bitZero]
    have h2 : onesIn 0 2 bitZero = 1 := by rw [onesIn_eq_sum]; simp [Finset.sum_range_succ, bitZero]
    rw [this, h2]; ring
  have e4 : seqCat A α (seqCat 2 bitZero β) A = true := by
    rw [seqCat_ge _ _ le_rfl, Nat.sub_self, seqCat_lt _ _ (by norm_num)]; rfl
  have e5 : seqCat A α (seqCat 2 bitZero β) (A + 1) = false := by
    rw [seqCat_ge _ _ (by omega), show A + 1 - A = 1 by omega, seqCat_lt _ _ (by norm_num)]; rfl
  rw [e1, e2, e3, e4, e5]
  by_cases ht : onesIn 0 A α = t
  · by_cases hu : onesIn 0 B β = u
    · rw [if_pos ⟨by omega, by omega, rfl, rfl⟩, if_pos ht, if_pos hu, pow_add, pow_add, hu]; ring
    · rw [if_neg (fun h => hu (by omega)), if_neg hu]; ring
  · rw [if_neg (fun h => ht (by omega)), if_neg ht]; ring

/-! ### The cyclic vector of the junction element -/

lemma swapAt_tailZero {n j : ℕ} (hj : j + 2 ≤ n) (σ : ℕ → Bool) : swapAt j σ ∈ tailZero n ↔ σ ∈ tailZero n := by
  constructor
  · intro h p hp; have := h p hp; rwa [swapAt, set2_ne σ (by omega) (by omega)] at this
  · intro h p hp; rw [swapAt, set2_ne σ (by omega) (by omega)]; exact h p hp

/-- Vanishing on a set invariant under the swaps of the window is kept by `Q`. -/
lemma Qab_vanish (q : kˣ) {a b : ℕ} {Z : (ℕ → Bool) → Prop}
    (hZ : ∀ j, j + 2 ≤ a + b → ∀ σ, Z (swapAt j σ) ↔ Z σ) {w : ModelSpace k} (hw : ∀ σ, Z σ → w σ = 0) :
    ∀ σ, Z σ → Qab q a b w σ = 0 := by
  unfold Qab
  rw [Module.End.mul_apply]
  refine jwAt_vanish q (fun j hj σ => by rw [add_zero]; exact hZ j (by omega) σ) ?_
  exact jwAt_vanish q (fun j hj σ => hZ (j + a) (by omega) σ) hw

lemma junctionOp_vanish (q : kˣ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {Z : (ℕ → Bool) → Prop}
    (hZ : ∀ j, j + 2 ≤ a + b → ∀ σ, Z (swapAt j σ) ↔ Z σ) {w : ModelSpace k} (hw : ∀ σ, Z σ → w σ = 0) :
    ∀ σ, Z σ → junctionOp q a b w σ = 0 := by
  unfold junctionOp
  simp only [Module.End.mul_apply]
  exact Qab_vanish q hZ (modelE_vanish q (hZ (a - 1) (by omega)) (Qab_vanish q hZ hw))

/-- The junction generator maps the vectors without ones beyond `t - 1` in the first block to vectors without
ones beyond `t` there. -/
lemma modelE_junction_low (q : kˣ) {a t : ℕ} (ha : 1 ≤ a) {R : ModelSpace k}
    (hR : ∀ σ, t ≤ onesIn 0 a σ → R σ = 0) : ∀ σ, t + 1 ≤ onesIn 0 a σ → modelE q (a - 1) R σ = 0 := by
  intro σ hσ
  have hj : a - 1 + 1 = a := by omega
  have hsw := onesIn_swap_junction ha σ
  rcases h0 : σ (a - 1) with _ | _ <;> rcases h1 : σ (a - 1 + 1) with _ | _
  · exact modelE_coeff_eq q R (by rw [h0, h1])
  · rw [modelE_coeff_FT q R h0 h1, hR σ (by omega), mul_zero, sub_zero]
    rw [hj] at h1; rw [h0, h1] at hsw; exact hR _ (by omega)
  · rw [modelE_coeff_TF q R h0 h1, hR σ (by omega), mul_zero, sub_zero]
    rw [hj] at h1; rw [h0, h1] at hsw; exact hR _ (by omega)
  · exact modelE_coeff_eq q R (by rw [h0, h1])

/-- The start sequence `0^a 1^m 0…`. -/
def startSeq (a m : ℕ) : ℕ → Bool := fun p => decide (a ≤ p ∧ p < a + m)

lemma startSeq_mem {a b m : ℕ} (hm : m ≤ b) : startSeq a m ∈ tailZero (a + b) := by
  intro p hp; simp only [startSeq]; exact decide_eq_false (by omega)

lemma onesIn_startSeq_left (a m : ℕ) : onesIn 0 a (startSeq a m) = 0 := by
  rw [onesIn_eq_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.mem_range.mp hp
  have h : startSeq a m p = false := decide_eq_false (by omega)
  rw [h]; rfl

lemma onesIn_startSeq_total {a b m : ℕ} (hm : m ≤ b) : onesIn 0 (a + b) (startSeq a m) = m := by
  rw [onesIn_add, onesIn_startSeq_left, zero_add]
  unfold onesIn
  have : (Finset.Ico a (a + b)).filter (fun p => startSeq a m p = true) = Finset.Ico a (a + m) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, startSeq, decide_eq_true_eq]; omega
  rw [this, Nat.card_Ico]; omega

/-- The junction Gaussian sum does not vanish below the root. -/
lemma junction_sum_ne (q : kˣ) {a b t u : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : t + 1 ≤ a) (hu : u + 1 ≤ b)
    (hq : ∀ i, 1 ≤ i → i < max a b → (q : k) ^ (2 * i) ≠ 1) :
    ∑ ρ ∈ winSet (a + b), (if onesIn 0 a ρ = t + 1 ∧ onesIn a b ρ = u ∧ ρ (a - 1) = true ∧ ρ a = false then
      (q : k) ^ (2 * posSum (a + b) ρ) else 0) ≠ 0 := by
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_mul]
  rw [junction_sum]
  have hx0 : (q : k) ^ 2 ≠ 0 := pow_ne_zero _ q.ne_zero
  have hx : ∀ L, L < max (A + 1) (B + 1) → ∀ i, 1 ≤ i → i ≤ L → ((q : k) ^ 2) ^ i ≠ 1 := by
    intro L hL i hi hiL; rw [← pow_mul]; exact hq i hi (by omega)
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx0) (qGaussSum_ne_zero hx0 (by omega) (hx A ?_))) (qGaussSum_ne_zero hx0
    (by omega) (hx B ?_))
  · exact lt_of_lt_of_le (Nat.lt_succ_self A) (le_max_left _ _)
  · exact lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_right _ _)

/-- **The cyclic vector of the junction element.** Let `v = Q |0^a 1^m 0…⟩` with `m ≤ a, b`. Below the root
(`[i]_{q} ≠ 0` up to `max a b` and `q^{2i} ≠ 1` below `max a b`) the Dicke functional of the sector `t` does not
vanish on `J^t v` for `t ≤ m`. Together with `SuppA.of_junctionOp_pow` (`J^t v` has at most `t` ones in the first
block) this makes the vectors `v, J v, …, J^m v` triangular against the Dicke functionals. -/
theorem dickeFun_junctionOp_pow_ne (q : kˣ) {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hma : m ≤ a) (hmb : m ≤ b)
    (hd : ∀ i, i ≤ max a b → chebD (loopVal q) i ≠ 0) (hq : ∀ i, 1 ≤ i → i < max a b → (q : k) ^ (2 * i) ≠ 1) :
    ∀ t, t ≤ m → dickeFun q (a + b) a t ((junctionOp q a b ^ t) (Qab q a b (Finsupp.single (startSeq a m) 1))) ≠ 0 := by
  classical
  set v : ModelSpace k := Qab q a b (Finsupp.single (startSeq a m) 1) with hv
  -- the window and the total number of ones
  set Z : (ℕ → Bool) → Prop := fun σ => ¬(σ ∈ tailZero (a + b) ∧ onesIn 0 (a + b) σ = m) with hZdef
  have hZ : ∀ j, j + 2 ≤ a + b → ∀ σ, Z (swapAt j σ) ↔ Z σ := by
    intro j hj σ
    have h2 : onesIn 0 (a + b) (swapAt j σ) = onesIn 0 (a + b) σ := onesIn_swap (Or.inl hj) σ
    simp only [hZdef]
    rw [swapAt_tailZero hj, h2]
  have hDQ : ∀ s (y : ModelSpace k), dickeFun q (a + b) a s (Qab q a b y) = dickeFun q (a + b) a s y := fun s y => by
    have := LinearMap.congr_fun (dickeFun_Qab (k := k) q (n := a + b) (a := a) (b := b) (s := s) le_rfl) y
    simpa using this
  have hkill : ∀ y : ModelSpace k, ∀ j, Jab a b j → modelE q j (Qab q a b y) = 0 := fun y j hj => by
    have := LinearMap.congr_fun (modelE_mul_Qab (k := k) q hd hj) y
    simpa using this
  -- invariants of `J^t v`
  have hsupp0 : ∀ σ, Z σ → (Finsupp.single (startSeq a m) (1 : k) : ModelSpace k) σ = 0 := by
    intro σ hσ
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; exact hσ ⟨startSeq_mem hmb, onesIn_startSeq_total hmb⟩
  have hZpow : ∀ t, ∀ σ, Z σ → (junctionOp q a b ^ t) v σ = 0 := by
    intro t
    induction t with
    | zero => simpa [hv] using Qab_vanish q hZ hsupp0
    | succ t ih => rw [pow_succ', Module.End.mul_apply]; exact junctionOp_vanish q ha hb hZ ih
  have hA0 : SuppA a 0 v := by
    refine SuppA.of_Qab q fun σ hσ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; rw [onesIn_startSeq_left] at hσ; omega
  have hApow := SuppA.of_junctionOp_pow (b := b) q ha hA0
  intro t
  induction t with
  | zero =>
    intro _
    rw [pow_zero, Module.End.one_apply, hv, hDQ, dickeFun_single, if_pos ⟨startSeq_mem hmb, onesIn_startSeq_left a m⟩,
      one_mul]
    exact pow_ne_zero _ q.ne_zero
  | succ t ih =>
    intro htm
    have hne := ih (by omega)
    set w := (junctionOp q a b ^ t) v with hw
    set y := Qab q a b w with hy
    have hy_ne : dickeFun q (a + b) a t y ≠ 0 := by rw [hy, hDQ]; exact hne
    have hyA : SuppA a t y := (hApow t).of_Qab q
    have hyZ : ∀ σ, Z σ → y σ = 0 := Qab_vanish q hZ (hZpow t)
    have hstep : (junctionOp q a b ^ (t + 1)) v = Qab q a b (modelE q (a - 1) y) := by
      rw [pow_succ', Module.End.mul_apply, ← hw]; unfold junctionOp; simp only [Module.End.mul_apply]; rfl
    rw [hstep, hDQ]
    -- split off the top sector
    set T := Finsupp.filter (fun σ => onesIn 0 a σ = t) y with hT
    set R := Finsupp.filter (fun σ => ¬ onesIn 0 a σ = t) y with hR
    have hsplit : y = T + R := (Finsupp.filter_add_filter_not _ _).symm
    have hRlow : ∀ σ, t ≤ onesIn 0 a σ → R σ = 0 := by
      intro σ hσ
      rw [hR, Finsupp.filter_apply]
      by_cases h : onesIn 0 a σ = t
      · rw [if_neg (not_not.mpr h)]
      · rw [if_pos h]; exact hyA σ (by omega)
    have hER : dickeFun q (a + b) a (t + 1) (modelE q (a - 1) R) = 0 :=
      dickeFun_eq_zero_of q fun σ hσ => modelE_junction_low q ha hRlow σ (by omega)
    rw [hsplit, map_add, map_add, hER, add_zero]
    -- the top sector is a Dicke line
    have hTk : ∀ j, Jab a b j → modelE q j T = 0 := by
      intro j hj
      rw [hT, modelE_filter q (fun σ => by rw [(onesIn_swap_Jab hj σ).1]), hy, hkill w j hj]
      ext σ; rw [Finsupp.filter_apply]; split_ifs <;> rfl
    have hTs : ∀ σ, ¬(σ ∈ tailZero (a + b) ∧ onesIn 0 a σ = t ∧ onesIn a b σ = (m - t - 1) + 1) → T σ = 0 := by
      intro σ hσ
      rw [hT, Finsupp.filter_apply]
      split_ifs with h
      · refine hyZ σ fun ⟨h1, h2⟩ => hσ ⟨h1, h, ?_⟩
        have := onesIn_add a b σ; omega
      · rfl
    have hrat := kernel_sector_ratio q (s := t) (u := m - t - 1 + 1) hTk
    -- a sequence where `T` does not vanish
    have hTne : dickeFun q (a + b) a t T ≠ 0 := by
      have hRt : dickeFun q (a + b) a t R = 0 := dickeFun_eq_zero_of q fun σ hσ => hRlow σ (by omega)
      intro h0; apply hy_ne; rw [hsplit, map_add, h0, hRt, add_zero]
    rw [dickeFun_apply] at hTne
    obtain ⟨τ₀, -, hτ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTne
    have hTτ : T τ₀ ≠ 0 := fun h => hτ₀ (by rw [h, mul_zero])
    have hmem : τ₀ ∈ tailZero (a + b) ∧ onesIn 0 a τ₀ = t ∧ onesIn a b τ₀ = m - t - 1 + 1 := by
      by_contra hc; exact hTτ (hTs τ₀ hc)
    have hop := dickeFun_hop q ha hb hTs hrat hmem
    intro h0
    rw [h0, mul_zero] at hop
    exact mul_ne_zero (mul_ne_zero hTτ q.ne_zero) (junction_sum_ne q ha hb (by omega) (by omega) hq) hop.symm

end Lightlike.TemperleyLieb
