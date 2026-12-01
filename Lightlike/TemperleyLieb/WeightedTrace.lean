import Lightlike.TemperleyLieb.QTLQ
import Lightlike.TemperleyLieb.MarkovTrace
import Lightlike.TemperleyLieb.Closed

/-!
# The weighted trace across windows and the traces of the channels

`WtInt q n m X`: `X` maps the window `m` to the window `n` and intertwines the weights of the sequences. The
Temperley–Lieb elements (`WtInt.of_mem`), the cups (`WtInt.of_cupOp`, `WtInt.of_nestCup`) and their products
(`WtInt.mul`) do. For such `V` the weighted trace is cyclic across windows (`wtr_mul_swap`), which gives the trace of
a channel idempotent `tr E_i = Δ_{a+b-2i}` (`mtr_Eop`), its trace against the powers of the junction element
(`mtr_Eop_mul_pow`) and, at generic `q`, the power sums `tr (Q J^t) = Σ_i λ_i^t Δ_{a+b-2i}` (`mtr_Qab_mul_pow`).
If `Q M Q = Σ_t c_t Q J^t`, the remainder of the fusion identity against `M` is `Σ_t c_t` times the power sums of
the channels left out (`mtr_Qab_sub_sum_Eop`).
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- `X` maps the window `m` to the window `n` intertwining the weights: `wt_n σ X_{στ} = X_{στ} wt_m τ`. -/
def WtInt (q : kˣ) (n m : ℕ) (X : Module.End k (ModelSpace k)) : Prop :=
  ∀ τ ∈ tailZero m, ∀ σ, seqWt q n σ * X (single τ 1) σ = X (single τ 1) σ * seqWt q m τ

lemma WtInt.mul (q : kˣ) {n m p : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : WtInt q n m X)
    (hY : WtInt q m p Y) (hYw : ∀ τ ∈ tailZero p, Y (single τ 1) ∈ Win k m) : WtInt q n p (X * Y) := by
  classical
  intro τ hτ σ
  rw [Module.End.mul_apply, apply_eq_sum_winSet (hYw τ hτ), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have h1 := hX ρ (mem_winSet.mp hρ) σ
  have h2 := hY τ hτ ρ
  linear_combination (Y (single τ 1) ρ) * h1 + (X (single ρ 1) σ) * h2

lemma WtInt.of_mem (q : kˣ) {n : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) : WtInt q n n Z := by
  intro τ _ σ
  have h := congrArg (fun T : Module.End k (ModelSpace k) => T (single τ 1) σ) (mem_CSub_comm_wt q hZ)
  simp only [Module.End.mul_apply, wtOp_single, one_mul, wtOp_apply] at h
  rw [show (single τ (seqWt q n τ) : ModelSpace k) = seqWt q n τ • single τ 1 by simp, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h
  linear_combination -h

/-- The weight of a sequence with two inserted bits. -/
lemma seqWt_insertTwo (q : kˣ) {m i : ℕ} (hi : i ≤ m) (τ : ℕ → Bool) (x y : Bool) :
    seqWt q (m + 2) (insertTwo τ i x y) =
      seqWt q m τ * ((if x then -(q : k) else -((q⁻¹ : kˣ) : k)) * (if y then -(q : k) else -((q⁻¹ : kˣ) : k))) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
  unfold seqWt
  rw [show i + d + 2 = i + (2 + d) by ring, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
  have e1 : ∏ t ∈ Finset.range i, (if insertTwo τ i x y t then -(q : k) else -((q⁻¹ : kˣ) : k)) =
      ∏ t ∈ Finset.range i, (if τ t then -(q : k) else -((q⁻¹ : kˣ) : k)) :=
    Finset.prod_congr rfl fun t ht => by
      have := Finset.mem_range.mp ht; simp [insertTwo, this]
  have e2 : ∏ t ∈ Finset.range d, (if insertTwo τ i x y (i + (2 + t)) then -(q : k) else -((q⁻¹ : kˣ) : k)) =
      ∏ t ∈ Finset.range d, (if τ (i + t) then -(q : k) else -((q⁻¹ : kˣ) : k)) :=
    Finset.prod_congr rfl fun t _ => by
      simp only [insertTwo, show ¬ (i + (2 + t) < i) by omega, show i + (2 + t) ≠ i by omega,
        show i + (2 + t) ≠ i + 1 by omega, if_false, show i + (2 + t) - 2 = i + t by omega]
  have e3 : ∏ t ∈ Finset.range 2, (if insertTwo τ i x y (i + t) then -(q : k) else -((q⁻¹ : kˣ) : k)) =
      (if x then -(q : k) else -((q⁻¹ : kˣ) : k)) * (if y then -(q : k) else -((q⁻¹ : kˣ) : k)) := by
    simp [Finset.prod_range_succ, insertTwo]
  rw [e1, e3, e2]; ring

lemma WtInt.of_cupOp (q : kˣ) {m i : ℕ} (hi : i ≤ m) : WtInt q (m + 2) m (cupOp q i) := by
  classical
  intro τ _ σ
  have hw : ∀ x y : Bool, x ≠ y → seqWt q (m + 2) (insertTwo τ i x y) = seqWt q m τ := by
    intro x y hxy
    rw [seqWt_insertTwo q hi]
    have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
    cases x <;> cases y <;> simp at hxy <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      linear_combination (seqWt q m τ) * hq
  have hne : insertTwo τ i false true ≠ insertTwo τ i true false := by
    intro h; have := congrFun h i; simp [insertTwo] at this
  simp only [cupOp_single, cupBasis, one_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  by_cases h1 : insertTwo τ i false true = σ
  · subst h1; rw [if_pos rfl, if_neg (Ne.symm hne), hw false true (by decide)]; ring
  · by_cases h2 : insertTwo τ i true false = σ
    · subst h2; rw [if_neg h1, if_pos rfl, hw true false (by decide)]; ring
    · rw [if_neg h1, if_neg h2]; ring

lemma WtInt.of_nestCup (q : kˣ) {l c : ℕ} (hl : l ≤ c) : ∀ i, WtInt q (c + 2 * i) c (nestCup q l i) := by
  intro i
  induction i with
  | zero =>
    classical
    intro τ _ σ
    try simp only [Nat.mul_zero, Nat.add_zero]
    rw [show (nestCup q l 0 : Module.End k (ModelSpace k)) = 1 from rfl, Module.End.one_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  | succ i ih =>
    rw [show c + 2 * (i + 1) = (c + 2 * i) + 2 by ring]
    exact (WtInt.of_cupOp q (by omega)).mul q ih
      (fun τ hτ => nestCup_preserves q hl i _ (Finsupp.single_mem_supported k _ hτ))

open Classical in
/-- **Cyclicity of the weighted trace across windows.** -/
theorem wtr_mul_swap (q : kˣ) {n c : ℕ} {V W : Module.End k (ModelSpace k)} (hV : WtInt q n c V)
    (hVw : ∀ τ ∈ tailZero c, V (single τ 1) ∈ Win k n) (hWw : ∀ σ ∈ tailZero n, W (single σ 1) ∈ Win k c) :
    wtr q n (V * W) = wtr q c (W * V) := by
  unfold wtr
  simp only [Module.End.mul_apply]
  have e1 : ∀ σ ∈ winSet n, seqWt q n σ * V (W (single σ 1)) σ =
      ∑ τ ∈ winSet c, seqWt q c τ * (V (single τ 1) σ * W (single σ 1) τ) := by
    intro σ hσ
    rw [apply_eq_sum_winSet (hWw σ (mem_winSet.mp hσ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have := hV τ (mem_winSet.mp hτ) σ
    linear_combination (W (single σ 1) τ) * this
  have e2 : ∀ τ ∈ winSet c, seqWt q c τ * W (V (single τ 1)) τ =
      ∑ σ ∈ winSet n, seqWt q c τ * (V (single τ 1) σ * W (single σ 1) τ) := by
    intro τ hτ
    rw [apply_eq_sum_winSet (hVw τ (mem_winSet.mp hτ)), Finset.mul_sum]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_comm]

lemma wtr_smul (q : kˣ) (n : ℕ) (c : k) (Z : Module.End k (ModelSpace k)) : wtr q n (c • Z) = c * wtr q n Z := by
  unfold wtr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- **The Markov trace of a channel idempotent is the quantum dimension of the channel**: `tr E_i = Δ_{a+b-2i}`. -/
theorem mtr_Eop (q : kˣ) (hδ : loopVal q ≠ 0) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) :
    mtr q (a + b) (Eop q a b i) = chebD (loopVal q) (a + b - 2 * i) := by
  set c := a + b - 2 * i with hc
  have hκ := kapRec_ne (k := k) q i a b hia hib hq2
  have hn : a + b = c + 2 * i := by omega
  -- the windows
  have hjw : ∀ τ ∈ tailZero c, (jwAt q 0 c (single τ 1) : ModelSpace k) ∈ Win k c :=
    fun τ hτ => jwAt_preserves q (by omega) _ (Finsupp.single_mem_supported k _ hτ)
  have hNJ : ∀ τ ∈ tailZero c, (nestCup q (a - i) i * jwAt q 0 c) (single τ 1) ∈ Win k (c + 2 * i) :=
    fun τ hτ => nestCup_preserves q (by omega) i _ (hjw τ hτ)
  have hQw : ∀ v ∈ Win k (a + b), Qab q a b v ∈ Win k (a + b) := fun v hv =>
    jwAt_preserves q (s := 0) (n := a) (N := a + b) (by omega) _ (jwAt_preserves q (s := a) (n := b) le_rfl v hv)
  have hV : WtInt q (a + b) c (Vop q a b i) := by
    unfold Vop
    rw [← hc, mul_assoc]
    refine (WtInt.of_mem q (Qab_mem q a b)).mul q ?_ (fun τ hτ => by rw [hn]; exact hNJ τ hτ)
    rw [hn]
    exact (WtInt.of_nestCup q (by omega) i).mul q (WtInt.of_mem q (by simpa using jwAt_mem q 0 c)) hjw
  have hVw : ∀ τ ∈ tailZero c, Vop q a b i (single τ 1) ∈ Win k (a + b) := by
    intro τ hτ
    unfold Vop
    rw [← hc, mul_assoc, Module.End.mul_apply]
    exact hQw _ (by rw [hn]; exact hNJ τ hτ)
  have hWw : ∀ σ ∈ tailZero (a + b), Wop q a b i (single σ 1) ∈ Win k c := by
    intro σ hσ
    unfold Wop
    simp only [Module.End.mul_apply]
    refine jwAt_preserves q (by omega) _ ?_
    have := nestCap_preserves q (l := a - i) i (a + b) (by omega) _
      (hQw (single σ 1) (Finsupp.single_mem_supported k (1 : k) hσ))
    rwa [show a + b - 2 * i = c from rfl] at this
  have hE := Eop_mem (k := k) q hδ hia hib
  rw [mtr_eq_wtr q (a + b) _ hE]
  unfold Eop
  rw [wtr_smul, wtr_mul_swap q hV hVw hWw, Wop_mul_Vop_self q hia hib hd, wtr_smul, ← mul_assoc, inv_mul_cancel₀ hκ,
    one_mul, ← mtr_eq_wtr q c _ (by simpa using jwAt_mem q 0 c)]
  exact closedVal_trace_jw q (a + b + 1) (fun j hj => hd j (by omega)) c (by omega)

lemma mtr_add' (q : kˣ) (m : ℕ) (Z W : Module.End k (ModelSpace k)) : mtr q m (Z + W) = mtr q m Z + mtr q m W := by
  unfold mtr; rw [mul_add, add_mul, closedVal_add]

lemma mtr_sum' (q : kˣ) (m : ℕ) {ι : Type*} (s : Finset ι) (Z : ι → Module.End k (ModelSpace k)) :
    mtr q m (∑ i ∈ s, Z i) = ∑ i ∈ s, mtr q m (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mtr, closedVal]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mtr_add', ih]

lemma junctionOp_mem (q : kˣ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (junctionOp q a b : Module.End k (ModelSpace k)) ∈ CSub q (a + b - 1) := by
  unfold junctionOp
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Qab_mem q a b) (e_mem_tlSub (by omega))) (Qab_mem q a b)

/-- **The trace of a channel against the powers of the junction element**: `tr (E_i J^t) = λ_i^t Δ_{a+b-2i}`. -/
theorem mtr_Eop_mul_pow (q : kˣ) (hδ : loopVal q ≠ 0) {a b i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hia : i ≤ a)
    (hib : i ≤ b) (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) (t : ℕ) :
    mtr q (a + b) (Eop q a b i * junctionOp q a b ^ t) = lamRec q a b i ^ t * chebD (loopVal q) (a + b - 2 * i) := by
  have hE := Eop_mem (k := k) q hδ hia hib
  have hJ := junctionOp_mem (k := k) q ha hb
  rw [mtr_mul_comm q (by omega) hE (Subalgebra.pow_mem _ hJ t)]
  have hpow : ∀ t, junctionOp q a b ^ t * Eop q a b i = lamRec q a b i ^ t • Eop q a b i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, Jop_mul_Eop q ha hb hia hib hd, smul_smul, pow_succ', mul_comm]
  rw [hpow, mtr_smul, mtr_Eop q hδ hia hib hd hq2]

/-- **The power sums of the junction element** at generic `q`: `tr (Q J^t) = Σ_i λ_i^t Δ_{a+b-2i}`. -/
theorem mtr_Qab_mul_pow [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) (t : ℕ) :
    mtr q (a + b) (Qab q a b * junctionOp q a b ^ t) =
      ∑ i ∈ Finset.range (min a b + 1), lamRec q a b i ^ t * chebD (loopVal q) (a + b - 2 * i) := by
  rw [fusion_identity q a b hd hq2, Finset.sum_mul, mtr_sum', ← Fin.sum_univ_eq_sum_range
    (fun i => lamRec q a b i ^ t * chebD (loopVal q) (a + b - 2 * i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.2
  exact mtr_Eop_mul_pow q hδ ha hb (by omega) (by omega) hd hq2 t

/-- **The generic fusion remainder as a combination of power sums.** At generic `q`, if `Q M Q = Σ_t c_t Q J^t`, then
for any splitting of the channels into `P` and not `P`,
`tr (Q M) - Σ_{i ∈ P} tr (E_i M) = Σ_t c_t Σ_{i ∉ P} λ_i^t Δ_{a+b-2i}`. -/
theorem mtr_Qab_sub_sum_Eop [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (P : ℕ → Prop) [DecidablePred P] {M : Module.End k (ModelSpace k)} (hM : M ∈ CSub q (a + b - 1))
    (c : Fin (min a b + 1) → k)
    (hc : Qab q a b * M * Qab q a b = ∑ t, c t • (Qab q a b * junctionOp q a b ^ (t : ℕ))) :
    mtr q (a + b) (Qab q a b * M) -
        ∑ i ∈ (Finset.range (min a b + 1)).filter P, mtr q (a + b) (Eop q a b i * M) =
      ∑ t, c t * ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => ¬ P i),
        lamRec q a b i ^ (t : ℕ) * chebD (loopVal q) (a + b - 2 * i) := by
  have hn : 1 ≤ a + b := by omega
  have hQm := Qab_mem (k := k) q a b
  have hQ2 := Qab_idem (k := k) q a b fun j hj => hd j (by omega)
  have hJ := junctionOp_mem (k := k) q ha hb
  -- `tr (Q M) = tr (Q M Q)`
  have h1 : mtr q (a + b) (Qab q a b * M) = mtr q (a + b) (Qab q a b * M * Qab q a b) := by
    rw [← mtr_mul_comm q hn hQm (Subalgebra.mul_mem _ hQm hM), ← mul_assoc, hQ2]
  -- `tr (E_i M) = tr (E_i · Q M Q)`
  have h2 : ∀ i ∈ (Finset.range (min a b + 1)).filter P,
      mtr q (a + b) (Eop q a b i * M) = mtr q (a + b) (Eop q a b i * (Qab q a b * M * Qab q a b)) := by
    intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hE := Eop_mem (k := k) q hδ (a := a) (b := b) (i := i) (by omega) (by omega)
    have e : Eop q a b i * (Qab q a b * M * Qab q a b) = (Eop q a b i * M) * Qab q a b := by
      rw [← mul_assoc, ← mul_assoc, Eop_mul_Qab q a b hd]
    rw [e, ← mtr_mul_comm q hn hQm (Subalgebra.mul_mem _ hE hM), ← mul_assoc, Qab_mul_Eop q a b hd]
  have hpowQ : ∀ t : ℕ, mtr q (a + b) (Qab q a b * junctionOp q a b ^ t) =
      ∑ i ∈ Finset.range (min a b + 1), lamRec q a b i ^ t * chebD (loopVal q) (a + b - 2 * i) :=
    mtr_Qab_mul_pow q hδ ha hb hd hq2
  have hpowE : ∀ i ∈ (Finset.range (min a b + 1)).filter P, ∀ t : ℕ,
      mtr q (a + b) (Eop q a b i * (Qab q a b * junctionOp q a b ^ t)) =
        lamRec q a b i ^ t * chebD (loopVal q) (a + b - 2 * i) := by
    intro i hi t
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [← mul_assoc, Eop_mul_Qab q a b hd]
    exact mtr_Eop_mul_pow q hδ ha hb (by omega) (by omega) hd hq2 t
  rw [h1, Finset.sum_congr rfl h2, hc]
  have hA : mtr q (a + b) (∑ t, c t • (Qab q a b * junctionOp q a b ^ (t : ℕ))) =
      ∑ t, c t * ∑ i ∈ Finset.range (min a b + 1), lamRec q a b i ^ (t : ℕ) * chebD (loopVal q) (a + b - 2 * i) := by
    rw [mtr_sum']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mtr_smul, hpowQ]
  have hB : ∀ i ∈ (Finset.range (min a b + 1)).filter P,
      mtr q (a + b) (Eop q a b i * ∑ t, c t • (Qab q a b * junctionOp q a b ^ (t : ℕ))) =
        ∑ t, c t * (lamRec q a b i ^ (t : ℕ) * chebD (loopVal q) (a + b - 2 * i)) := by
    intro i hi
    rw [Finset.mul_sum, mtr_sum']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_smul_comm, mtr_smul, hpowE i hi t]
  rw [hA, Finset.sum_congr rfl hB, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_filter_add_sum_filter_not (Finset.range (min a b + 1)) P,
    add_sub_cancel_left]

end Lightlike.TemperleyLieb
