import Lightlike.TemperleyLieb.QTLQ
import Lightlike.TemperleyLieb.Rank
import Lightlike.TemperleyLieb.MarkovTrace

/-!
# The junction element on two blocks: grading and the Dicke functionals

`SuppA a t w`: `w` vanishes on the sequences with more than `t` ones in the first block `[0, a)`. The generators inside
the blocks and the projectors of the blocks keep it (`SuppA.modelE_block`, `SuppA.of_jwAt`, `SuppA.of_Qab`), the junction
generator raises it by at most one (`SuppA.modelE_junction`), so `J^t w` has at most `t` ones in the first block when
`w` has none (`SuppA.of_junctionOp_pow`). The Dicke functional `dickeFun` of the sector with `s` ones in the first
block (`Σ q^{pos σ} u(σ)`) is killed by the block generators from the right (`dickeFun_modelE`) and fixed by the block
projectors (`dickeFun_Qab`). These are the steps towards a cyclic vector of `J` at a root of unity.
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- `w` vanishes on the sequences with more than `t` ones in the block `[0, a)`. -/
def SuppA (a t : ℕ) (w : ModelSpace k) : Prop := ∀ σ, t < onesIn 0 a σ → w σ = 0

lemma onesIn_eq_sum (a : ℕ) (σ : ℕ → Bool) : onesIn 0 a σ = ∑ p ∈ Finset.range a, if σ p then 1 else 0 := by
  unfold onesIn
  rw [Finset.card_filter, zero_add, Finset.range_eq_Ico]

/-- Swapping two adjacent bits inside the block or outside it keeps the number of ones in the block. -/
lemma onesIn_swap {a j : ℕ} (hj : j + 2 ≤ a ∨ a ≤ j) (σ : ℕ → Bool) :
    onesIn 0 a (set2 σ j (σ (j + 1)) (σ j)) = onesIn 0 a σ := by
  rw [onesIn_eq_sum, onesIn_eq_sum]
  rcases hj with hj | hj
  · have e : set2 σ j (σ (j + 1)) (σ j) = σ ∘ Equiv.swap j (j + 1) := by
      funext t
      simp only [set2, Function.update_apply, Function.comp_apply]
      by_cases h1 : t = j + 1
      · subst h1; simp
      · by_cases h2 : t = j
        · subst h2; simp
        · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
    rw [e]
    exact Equiv.Perm.sum_comp (Equiv.swap j (j + 1)) (Finset.range a) (fun t => if σ t then 1 else 0) (by
      intro t ht
      have : t = j ∨ t = j + 1 := by
        by_contra hc; push_neg at hc; exact ht (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
      rcases this with rfl | rfl <;> simp <;> omega)
  · refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    simp [set2, Function.update_apply, show p ≠ j by omega, show p ≠ j + 1 by omega]

/-- At the junction the number of ones in the block changes by at most one. -/
lemma onesIn_swap_junction {a : ℕ} (ha : 1 ≤ a) (σ : ℕ → Bool) :
    onesIn 0 a σ ≤ onesIn 0 a (set2 σ (a - 1) (σ a) (σ (a - 1))) + 1 := by
  rw [onesIn_eq_sum, onesIn_eq_sum]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ p ∈ Finset.range c, (if set2 σ (c + 1 - 1) (σ (c + 1)) (σ (c + 1 - 1)) p then 1 else 0) =
      ∑ p ∈ Finset.range c, (if σ p then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    simp [set2, Function.update_apply, show p ≠ c by omega, show p ≠ c + 1 by omega]
  rw [hrest]
  split_ifs <;> omega

/-- The generators inside a block keep the support. -/
lemma SuppA.modelE_block (q : kˣ) {a t j : ℕ} (hj : j + 2 ≤ a ∨ a ≤ j) {w : ModelSpace k} (hw : SuppA a t w) :
    SuppA a t (modelE q j w) := by
  intro σ hσ
  have hsw : t < onesIn 0 a (set2 σ j (σ (j + 1)) (σ j)) := by rw [onesIn_swap hj]; exact hσ
  rcases h0 : σ j with _ | _ <;> rcases h1 : σ (j + 1) with _ | _
  · exact modelE_coeff_eq q w (by rw [h0, h1])
  · rw [modelE_coeff_FT q w h0 h1, hw σ hσ, mul_zero, sub_zero]
    rw [h0, h1] at hsw; exact hw _ hsw
  · rw [modelE_coeff_TF q w h0 h1, hw σ hσ, mul_zero, sub_zero]
    rw [h0, h1] at hsw; exact hw _ hsw
  · exact modelE_coeff_eq q w (by rw [h0, h1])

/-- The junction generator raises the support by at most one. -/
lemma SuppA.modelE_junction (q : kˣ) {a t : ℕ} (ha : 1 ≤ a) {w : ModelSpace k} (hw : SuppA a t w) :
    SuppA a (t + 1) (modelE q (a - 1) w) := by
  intro σ hσ
  have hj : a - 1 + 1 = a := by omega
  have hsw := onesIn_swap_junction ha σ
  rcases h0 : σ (a - 1) with _ | _ <;> rcases h1 : σ (a - 1 + 1) with _ | _
  · exact modelE_coeff_eq q w (by rw [h0, h1])
  · rw [modelE_coeff_FT q w h0 h1, hw σ (by omega), mul_zero, sub_zero]
    rw [hj] at h1; rw [h0, h1] at hsw; exact hw _ (by omega)
  · rw [modelE_coeff_TF q w h0 h1, hw σ (by omega), mul_zero, sub_zero]
    rw [hj] at h1; rw [h0, h1] at hsw; exact hw _ (by omega)
  · exact modelE_coeff_eq q w (by rw [h0, h1])

lemma SuppA.add {a t : ℕ} {v w : ModelSpace k} (hv : SuppA a t v) (hw : SuppA a t w) : SuppA a t (v + w) :=
  fun σ hσ => by rw [Finsupp.add_apply, hv σ hσ, hw σ hσ, add_zero]

lemma SuppA.smul {a t : ℕ} (c : k) {w : ModelSpace k} (hw : SuppA a t w) : SuppA a t (c • w) :=
  fun σ hσ => by rw [Finsupp.smul_apply, hw σ hσ, smul_zero]

lemma SuppA.mono {a t t' : ℕ} (h : t ≤ t') {w : ModelSpace k} (hw : SuppA a t w) : SuppA a t' w :=
  fun σ hσ => hw σ (by omega)

/-- The Jones–Wenzl projectors inside the block or outside it keep the support. -/
lemma SuppA.of_jwAt (q : kˣ) {a t s : ℕ} : ∀ n, (s + n ≤ a ∨ a ≤ s) →
    ∀ w : ModelSpace k, SuppA a t w → SuppA a t (jwAt q s n w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hb w hw
    match n, ih, hb with
    | 0, _, _ => simpa [jwAt, jw_zero] using hw
    | 1, _, _ => simpa [jwAt, jw_one] using hw
    | m + 2, ih, hb =>
      have h1 := ih (m + 1) (by omega) (by omega)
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
      exact (h1 w hw).add ((h1 _ ((h1 w hw).modelE_block q (by omega))).smul _)

lemma SuppA.of_Qab (q : kˣ) {a b t : ℕ} {w : ModelSpace k} (hw : SuppA a t w) : SuppA a t (Qab q a b w) := by
  unfold Lightlike.TemperleyLieb.Qab
  rw [Module.End.mul_apply]
  exact SuppA.of_jwAt q a (Or.inl (by omega)) _ (SuppA.of_jwAt q b (Or.inr le_rfl) w hw)

/-- **The junction element raises the number of ones in the first block by at most one.** -/
lemma SuppA.of_junctionOp (q : kˣ) {a b t : ℕ} (ha : 1 ≤ a) {w : ModelSpace k} (hw : SuppA a t w) :
    SuppA a (t + 1) (junctionOp q a b w) := by
  unfold junctionOp
  simp only [Module.End.mul_apply]
  exact ((hw.of_Qab q).modelE_junction q ha).of_Qab q

lemma SuppA.of_junctionOp_pow (q : kˣ) {a b : ℕ} (ha : 1 ≤ a) {w : ModelSpace k} (hw : SuppA a 0 w) :
    ∀ t, SuppA a t ((junctionOp q a b ^ t) w) := by
  intro t
  induction t with
  | zero => simpa using hw
  | succ t ih => rw [pow_succ', Module.End.mul_apply]; exact ih.of_junctionOp q ha

open Classical in
/-- The Dicke functional of the sector with `s` ones in the first block: `Σ q^{pos σ} u(σ)` over the window. -/
noncomputable def dickeFun (q : kˣ) (n a s : ℕ) : ModelSpace k →ₗ[k] k :=
  ∑ σ ∈ winSet n, (if onesIn 0 a σ = s then (q : k) ^ posSum n σ else 0) • Finsupp.lapply σ

open Classical in
lemma dickeFun_single (q : kˣ) (n a s : ℕ) (ρ : ℕ → Bool) (c : k) :
    dickeFun q n a s (single ρ c) =
      if ρ ∈ tailZero n ∧ onesIn 0 a ρ = s then c * (q : k) ^ posSum n ρ else 0 := by
  classical
  simp only [dickeFun, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  by_cases hρ : ρ ∈ winSet n
  · rw [Finset.sum_eq_single ρ (fun σ _ hσ => by rw [Finsupp.single_eq_of_ne hσ, mul_zero])
      (fun h => absurd hρ h), Finsupp.single_eq_same]
    have := mem_winSet.mp hρ
    by_cases hs : onesIn 0 a ρ = s
    · rw [if_pos hs, if_pos ⟨this, hs⟩, mul_comm]
    · rw [if_neg hs, if_neg (fun h => hs h.2), zero_mul]
  · rw [Finset.sum_eq_zero (fun σ hσ => by
      rw [Finsupp.single_eq_of_ne (by rintro rfl; exact hρ hσ), mul_zero]), if_neg (fun h => hρ (mem_winSet.mpr h.1))]

open Classical in
/-- **The Dicke functional is killed by the generators inside the blocks** (from the right). -/
lemma dickeFun_modelE (q : kˣ) {n a s j : ℕ} (hjn : j + 2 ≤ n) (hj : j + 2 ≤ a ∨ a ≤ j) :
    (dickeFun q n a s).comp (modelE q j) = 0 := by
  classical
  refine Finsupp.lhom_ext fun ρ c => ?_
  simp only [LinearMap.comp_apply, modelE_single, LinearMap.zero_apply, map_smul, smul_eq_mul]
  have hq : (q : k) ≠ 0 := q.ne_zero
  have hwin : ∀ x y, (set2 ρ j x y ∈ tailZero n ↔ ρ ∈ tailZero n) := by
    intro x y
    constructor
    · intro h t ht; have := h t ht; simpa [set2, Function.update_apply, show t ≠ j by omega,
        show t ≠ j + 1 by omega] using this
    · intro h t ht; simp [set2, Function.update_apply, show t ≠ j by omega, show t ≠ j + 1 by omega, h t ht]
  rcases h0 : ρ j with _ | _ <;> rcases h1 : ρ (j + 1) with _ | _
  · simp [eBasis, h0, h1]
  · -- (0,1) at j: e ρ = ρ[10] - q⁻¹ ρ
    have hsw : set2 ρ j true false = set2 ρ j (ρ (j + 1)) (ρ j) := by rw [h0, h1]
    have hcnt : onesIn 0 a (set2 ρ j true false) = onesIn 0 a ρ := by rw [hsw, onesIn_swap hj]
    have hpos : posSum n ρ = posSum n (set2 ρ j true false) + 1 := by
      have := posSum_swap hjn (σ := set2 ρ j true false) (by simp [set2, Function.update_apply])
        (by simp [set2])
      rw [← this]; congr 1; funext t; simp only [set2, Function.update_apply]
      split_ifs with ha hb <;> subst_vars <;> simp_all
    simp only [eBasis, h0, h1, map_sub, map_smul, dickeFun_single, hwin, hcnt, smul_eq_mul]
    split_ifs
    · rw [hpos, pow_succ, Units.val_inv_eq_inv_val]; field_simp; ring
    · ring
  · -- (1,0) at j: e ρ = ρ[01] - q ρ
    have hsw : set2 ρ j false true = set2 ρ j (ρ (j + 1)) (ρ j) := by rw [h0, h1]
    have hcnt : onesIn 0 a (set2 ρ j false true) = onesIn 0 a ρ := by rw [hsw, onesIn_swap hj]
    have hpos : posSum n (set2 ρ j false true) = posSum n ρ + 1 := posSum_swap hjn h0 h1
    simp only [eBasis, h0, h1, map_sub, map_smul, dickeFun_single, hwin, hcnt, smul_eq_mul]
    split_ifs
    · rw [hpos, pow_succ]; ring
    · ring
  · simp [eBasis, h0, h1]

/-- **The Dicke functional is fixed by the projectors of the blocks.** -/
lemma dickeFun_jwAt (q : kˣ) {n a s s₀ : ℕ} : ∀ m, s₀ + m ≤ n → (s₀ + m ≤ a ∨ a ≤ s₀) →
    (dickeFun q n a s).comp (jwAt q s₀ m) = dickeFun q n a s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hn hb
    match m, ih, hn, hb with
    | 0, _, _, _ => simp only [jwAt, jw_zero]; exact LinearMap.comp_id _
    | 1, _, _, _ => simp only [jwAt, jw_one]; exact LinearMap.comp_id _
    | m + 2, ih, hn, hb =>
      have h1 := ih (m + 1) (by omega) (by omega) (by omega)
      have he := dickeFun_modelE (k := k) q (n := n) (a := a) (s := s) (j := m + s₀) (by omega) (by omega)
      have e : (jwAt q s₀ (m + 2) : Module.End k (ModelSpace k)) = jwAt q s₀ (m + 1) -
          (chebD (loopVal q) m / chebD (loopVal q) (m + 1)) •
            (jwAt q s₀ (m + 1) * modelE q (m + s₀) * jwAt q s₀ (m + 1)) := rfl
      rw [e, LinearMap.comp_sub, LinearMap.comp_smul, h1]
      have : (dickeFun q n a s).comp (jwAt q s₀ (m + 1) * modelE q (m + s₀) * jwAt q s₀ (m + 1)) = 0 := by
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h1, he,
          LinearMap.zero_comp]
      rw [this, smul_zero, sub_zero]

lemma dickeFun_Qab (q : kˣ) {n a b s : ℕ} (hn : a + b ≤ n) :
    (dickeFun q n a s).comp (Qab q a b) = dickeFun q n a s := by
  unfold Qab
  rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    dickeFun_jwAt (n := n) (a := a) (s := s) (s₀ := 0) q a (by omega) (Or.inl (by omega)),
    dickeFun_jwAt (n := n) (a := a) (s := s) (s₀ := a) q b (by omega) (Or.inr le_rfl)]

end Lightlike.TemperleyLieb
