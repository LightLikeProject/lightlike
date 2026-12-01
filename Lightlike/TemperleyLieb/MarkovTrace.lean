import Lightlike.TemperleyLieb.Negligible

/-!
# The Markov trace is a weighted trace, and it is cyclic

Locality: the elements of `C n` commute with flipping and projecting the bits at the positions `≥ n + 1`
(`mem_CSub_local`). Closing one strand, `(cap_n Z cup_n)_{σσ} = -q⁻¹ Z_{σσ} - q Z_{σ'σ'}` (`ptrace_diag`), so the
Markov trace `mtr` is the weighted trace `wtr n Z = Σ_{σ in the window} seqWt(σ) Z_{σσ}`, `seqWt` = the product of `-q` per bit
`1` and `-q⁻¹` per bit `0` (`mtr_eq_wtr`). The diagonal operator of the weights commutes with the generators
(`modelE_comm_wt`: an adjacent swap of different bits keeps the weight), hence the Markov trace is cyclic on the
Temperley–Lieb algebra (`mtr_mul_comm`).
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- Flip the bit at the position `t`. -/
def flipSeq (t : ℕ) (σ : ℕ → Bool) : ℕ → Bool := Function.update σ t (!σ t)

/-- The operator flipping the bit at `t`. -/
noncomputable def flipOp (k : Type*) [Field k] (t : ℕ) : Module.End k (ModelSpace k) :=
  Finsupp.lmapDomain k k (flipSeq t)

/-- The projection onto the sequences with the bit `b` at `t`. -/
noncomputable def projOp (k : Type*) [Field k] (t : ℕ) (b : Bool) : Module.End k (ModelSpace k) :=
  Finsupp.lsum k (fun σ => LinearMap.toSpanSingleton k _ (if σ t = b then single σ 1 else 0))

@[simp] lemma flipOp_single (t : ℕ) (σ : ℕ → Bool) (c : k) : flipOp k t (single σ c) = single (flipSeq t σ) c := by
  simp [flipOp]

@[simp] lemma projOp_single (t : ℕ) (b : Bool) (σ : ℕ → Bool) (c : k) :
    projOp k t b (single σ c) = if σ t = b then single σ c else 0 := by
  unfold projOp
  split_ifs with h <;> simp [h]

lemma flipSeq_set2 {t j : ℕ} (h1 : t ≠ j) (h2 : t ≠ j + 1) (σ : ℕ → Bool) (x y : Bool) :
    flipSeq t (set2 σ j x y) = set2 (flipSeq t σ) j x y := by
  funext n
  simp only [flipSeq, set2, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; omega) | omega | (exfalso; omega)

lemma modelE_comm_flip (q : kˣ) {t j : ℕ} (h1 : t ≠ j) (h2 : t ≠ j + 1) :
    modelE q j * flipOp k t = flipOp k t * modelE q j := by
  refine model_ext fun σ => ?_
  have e0 : flipSeq t σ j = σ j := by simp [flipSeq, Function.update_apply, Ne.symm h1]
  have e1 : flipSeq t σ (j + 1) = σ (j + 1) := by simp [flipSeq, Function.update_apply, Ne.symm h2]
  simp only [Module.End.mul_apply, flipOp_single, modelE_single, one_smul]
  unfold eBasis
  rw [e0, e1]
  rcases σ j with _ | _ <;> rcases σ (j + 1) with _ | _ <;>
    simp [map_sub, map_smul, flipSeq_set2 h1 h2]

lemma modelE_comm_proj (q : kˣ) {t j : ℕ} (h1 : t ≠ j) (h2 : t ≠ j + 1) (b : Bool) :
    modelE q j * projOp k t b = projOp k t b * modelE q j := by
  refine model_ext fun σ => ?_
  have s1 : ∀ x y, set2 σ j x y t = σ t := fun x y => by
    simp [set2, Function.update_apply, h1, h2]
  simp only [Module.End.mul_apply, projOp_single, modelE_single, one_smul]
  by_cases hb : σ t = b
  · rw [if_pos hb]
    rcases h0 : σ j with _ | _ <;> rcases h1' : σ (j + 1) with _ | _ <;>
      simp [eBasis, h0, h1', map_sub, map_smul, s1, hb]
  · rw [if_neg hb, map_zero]
    rcases h0 : σ j with _ | _ <;> rcases h1' : σ (j + 1) with _ | _ <;>
      simp [eBasis, h0, h1', map_sub, map_smul, s1, hb]

/-- **Locality**: the elements of `C n` commute with flipping and projecting the bits at the positions `t ≥ n + 1`. -/
lemma mem_CSub_local (q : kˣ) {n t : ℕ} (ht : n + 1 ≤ t) {z : Module.End k (ModelSpace k)} (hz : z ∈ CSub q n) :
    z * flipOp k t = flipOp k t * z ∧ ∀ b, z * projOp k t b = projOp k t b * z := by
  have hle : CSub q n ≤ Subalgebra.centralizer k ({flipOp k t} ∪ Set.range (projOp k t)) := by
    unfold CSub tlSub
    refine Algebra.adjoin_le ?_
    rintro x ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro g (hg | ⟨b, rfl⟩)
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact (modelE_comm_flip q (by omega) (by omega)).symm
    · exact (modelE_comm_proj q (by omega) (by omega) b).symm
  have h := hle hz
  rw [Subalgebra.mem_centralizer_iff] at h
  exact ⟨(h _ (Or.inl rfl)).symm, fun b => (h _ (Or.inr ⟨b, rfl⟩)).symm⟩

lemma insertTwo_eq_set2 {n : ℕ} {σ : ℕ → Bool} (hσ : σ ∈ tailZero n) (x y : Bool) :
    insertTwo σ n x y = set2 σ n x y := by
  funext t
  simp only [insertTwo, set2, Function.update_apply]
  by_cases h1 : t < n
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : t = n
    · subst h2; simp
    · by_cases h3 : t = n + 1
      · subst h3; simp
      · rw [if_neg h2, if_neg h3, if_neg h3, if_neg h2, hσ t (by omega), hσ (t - 2) (by omega)]

/-- **The coefficient of a cap**: for `σ` in the window `n`, `(cap_n u)(σ) = -q⁻¹ u(σ[01]) + u(σ[10])`. -/
lemma capOp_apply_window (q : kˣ) {n : ℕ} {σ : ℕ → Bool} (hσ : σ ∈ tailZero n) (u : ModelSpace k) :
    capOp q n u σ = -((q⁻¹ : kˣ) : k) * u (set2 σ n false true) + u (set2 σ n true false) := by
  have key : (Finsupp.lapply σ).comp (capOp q n) =
      (-((q⁻¹ : kˣ) : k)) • Finsupp.lapply (set2 σ n false true) + Finsupp.lapply (set2 σ n true false) := by
    refine Finsupp.lhom_ext fun ρ c => ?_
    simp only [LinearMap.comp_apply, capOp_single, capBasis, Finsupp.lapply_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    have hA2 : removeTwo (set2 σ n false true) n = σ := by rw [← insertTwo_eq_set2 hσ, removeTwo_insertTwo]
    have hB2 : removeTwo (set2 σ n true false) n = σ := by rw [← insertTwo_eq_set2 hσ, removeTwo_insertTwo]
    have hAB : set2 σ n false true ≠ set2 σ n true false := by
      intro h; have := congrFun h n; simp [set2, Function.update_apply] at this
    by_cases hr : removeTwo ρ n = σ
    · have hρ : ρ = set2 σ n (ρ n) (ρ (n + 1)) := by
        rw [← insertTwo_eq_set2 hσ, ← hr, insertTwo_removeTwo]
      rw [hr, Finsupp.single_eq_same]
      rcases h0 : ρ n with _ | _ <;> rcases h1 : ρ (n + 1) with _ | _ <;> rw [h0, h1] at hρ
      · rw [Finsupp.single_eq_of_ne (by rw [hρ]; intro h; have := congrFun h (n + 1); simp [set2] at this),
          Finsupp.single_eq_of_ne (by rw [hρ]; intro h; have := congrFun h n; simp [set2] at this)]
        simp [capWeight]
      · subst hρ
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hAB.symm]
        simp [capWeight, mul_comm]
      · subst hρ
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hAB]
        simp [capWeight, set2]
      · rw [Finsupp.single_eq_of_ne (by rw [hρ]; intro h; have := congrFun h n; simp [set2] at this),
          Finsupp.single_eq_of_ne (by rw [hρ]; intro h; have := congrFun h (n + 1); simp [set2] at this)]
        simp [capWeight]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hr), Finsupp.single_eq_of_ne (fun h => hr (by rw [← h]; exact hA2)),
        Finsupp.single_eq_of_ne (fun h => hr (by rw [← h]; exact hB2))]
      simp
  have := congrArg (fun f => f u) key
  simpa using this

lemma projOp_apply (t : ℕ) (b : Bool) (w : ModelSpace k) (τ : ℕ → Bool) :
    projOp k t b w τ = if τ t = b then w τ else 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv]; split_ifs <;> simp
  | single ρ c =>
    rw [projOp_single]
    by_cases hρ : ρ t = b
    · rw [if_pos hρ]
      by_cases hτ : τ t = b
      · rw [if_pos hτ]
      · rw [if_neg hτ, Finsupp.single_eq_of_ne (by rintro rfl; exact hτ hρ)]
    · rw [if_neg hρ, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hτ : τ t = b
      · rw [if_pos hτ, Finsupp.single_eq_of_ne (by rintro rfl; exact hρ hτ)]
      · rw [if_neg hτ]

lemma flipSeq_flipSeq (t : ℕ) (σ : ℕ → Bool) : flipSeq t (flipSeq t σ) = σ := by
  funext n; simp only [flipSeq, Function.update_apply]; split_ifs with h <;> simp [h]

lemma flipOp_apply_flip (t : ℕ) (w : ModelSpace k) (σ : ℕ → Bool) : flipOp k t w (flipSeq t σ) = w σ := by
  unfold flipOp
  rw [Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective (Function.LeftInverse.injective (flipSeq_flipSeq t)) w σ

/-- **The partial trace on the diagonal**: for `Z ∈ C n` and `σ` in the window `n`, closing the strand `n` gives
`(cap_n Z cup_n)_{σσ} = -q⁻¹ Z_{σσ} - q Z_{σ'σ'}` with `σ' = σ[n := 1]`. -/
lemma ptrace_diag (q : kˣ) {n : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q n) {σ : ℕ → Bool}
    (hσ : σ ∈ tailZero n) :
    (capOp q n * Z * cupOp q n) (single σ 1) σ =
      -((q⁻¹ : kˣ) : k) * Z (single σ 1) σ - (q : k) * Z (single (Function.update σ n true) 1) (Function.update σ n true) := by
  obtain ⟨hflip, hproj⟩ := mem_CSub_local (k := k) q (t := n + 1) le_rfl hZ
  have hσn : σ n = false := hσ n le_rfl
  have hσn1 : σ (n + 1) = false := hσ (n + 1) (by omega)
  set A := set2 σ n false true with hAdef
  set B := set2 σ n true false with hBdef
  have hA : A = flipSeq (n + 1) σ := by
    funext t; simp only [hAdef, set2, flipSeq, Function.update_apply]; split_ifs <;> simp_all
  have hB : B = Function.update σ n true := by
    funext t; simp only [hBdef, set2, Function.update_apply]; split_ifs <;> simp_all
  have hcup : cupOp q n (single σ 1) = single A 1 - (q : k) • single B 1 := by
    rw [cupOp_single, one_smul, cupBasis, insertTwo_eq_set2 hσ, insertTwo_eq_set2 hσ]
  have hA1 : A (n + 1) = true := by simp [hAdef, set2]
  have hB1 : B (n + 1) = false := by simp [hBdef, set2, Function.update_apply, hσn1]
  -- the cross terms vanish by locality
  have cross1 : Z (single B 1) A = 0 := by
    have e : Z (single B 1) = projOp k (n + 1) false (Z (single B 1)) := by
      rw [← Module.End.mul_apply, ← hproj false, Module.End.mul_apply, projOp_single, if_pos hB1]
    rw [e, projOp_apply, if_neg (by rw [hA1]; decide)]
  have cross2 : Z (single A 1) B = 0 := by
    have e : Z (single A 1) = projOp k (n + 1) true (Z (single A 1)) := by
      rw [← Module.End.mul_apply, ← hproj true, Module.End.mul_apply, projOp_single, if_pos hA1]
    rw [e, projOp_apply, if_neg (by rw [hB1]; decide)]
  have diagA : Z (single A 1) A = Z (single σ 1) σ := by
    have e : single A (1 : k) = flipOp k (n + 1) (single σ 1) := by rw [flipOp_single, hA]
    rw [e, ← Module.End.mul_apply, hflip, Module.End.mul_apply, hA, flipOp_apply_flip]
  rw [Module.End.mul_apply, Module.End.mul_apply, hcup, capOp_apply_window q hσ, map_sub, map_smul]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hAdef, ← hBdef]
  rw [cross1, cross2, diagA, ← hB]
  ring

open Classical in
/-- The window sequences as a finset. -/
noncomputable def winSet (n : ℕ) : Finset (ℕ → Bool) := (tailZero_finite n).toFinset

lemma mem_winSet {n : ℕ} {σ : ℕ → Bool} : σ ∈ winSet n ↔ σ ∈ tailZero n := by simp [winSet]

/-- The weight of a sequence: `-q` for every bit `1` and `-q⁻¹` for every bit `0` below `n`. -/
noncomputable def seqWt (q : kˣ) (n : ℕ) (σ : ℕ → Bool) : k :=
  ∏ t ∈ Finset.range n, (if σ t then -(q : k) else -((q⁻¹ : kˣ) : k))

/-- **The weighted trace** on the window `n`. -/
noncomputable def wtr (q : kˣ) (n : ℕ) (Z : Module.End k (ModelSpace k)) : k :=
  ∑ σ ∈ winSet n, seqWt q n σ * Z (single σ 1) σ

lemma winSet_zero : winSet 0 = {vacSeq} := by
  ext σ
  simp only [mem_winSet, Finset.mem_singleton, tailZero, Set.mem_setOf_eq]
  constructor
  · intro h; funext j; exact h j (Nat.zero_le j)
  · rintro rfl j _; rfl

open Classical in
lemma winSet_succ (n : ℕ) :
    winSet (n + 1) = winSet n ∪ (winSet n).image (fun σ => Function.update σ n true) := by
  ext ρ
  simp only [Finset.mem_union, Finset.mem_image, mem_winSet, tailZero, Set.mem_setOf_eq]
  constructor
  · intro h
    by_cases hρ : ρ n = true
    · right
      refine ⟨Function.update ρ n false, fun j hj => ?_, ?_⟩
      · by_cases e : j = n
        · subst e; simp
        · rw [Function.update_apply, if_neg e]; exact h j (by omega)
      · funext j; by_cases e : j = n <;> simp [Function.update_apply, e, hρ]
    · left
      intro j hj
      by_cases e : j = n
      · subst e; simpa using hρ
      · exact h j (by omega)
  · rintro (h | ⟨σ, hσ, rfl⟩) j hj
    · exact h j (by omega)
    · rw [Function.update_apply, if_neg (by omega)]; exact hσ j (by omega)

open Classical in
/-- **The Markov trace is the weighted trace** on the window. -/
theorem mtr_eq_wtr (q : kˣ) : ∀ n, ∀ Z ∈ CSub q (n - 1), mtr q n Z = wtr q n Z := by
  intro n
  induction n with
  | zero =>
    intro Z _
    simp [mtr, nestCap, nestCup, closedVal, vac, wtr, winSet_zero, seqWt]
  | succ n ih =>
    intro Z hZ
    have hZ0 : Z ∈ CSub q n := by simpa using hZ
    have hZ' : Z ∈ CSub q (n + 1) := by
      unfold CSub tlSub at hZ0 ⊢
      exact Algebra.adjoin_mono (by rintro x ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩) hZ0
    have hred := cap_mul_cup_mem q hZ' n n le_rfl le_rfl
    rw [mtr_succ, ih _ (by simpa using hred), wtr, wtr, winSet_succ, Finset.sum_union, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' := mem_winSet.mp hσ
      rw [ptrace_diag q hZ0 hσ']
      have hσn : σ n = false := hσ' n le_rfl
      have w1 : seqWt q (n + 1) σ = seqWt q n σ * (-((q⁻¹ : kˣ) : k)) := by
        rw [seqWt, Finset.prod_range_succ, hσn]; rfl
      have hp : ∏ t ∈ Finset.range n, (if Function.update σ n true t then -(q : k) else -((q⁻¹ : kˣ) : k)) =
          seqWt q n σ := by
        refine Finset.prod_congr rfl fun t ht => ?_
        have htn : t ≠ n := by have := Finset.mem_range.mp ht; omega
        rw [Function.update_apply, if_neg htn]
      have w2 : seqWt q (n + 1) (Function.update σ n true) = seqWt q n σ * (-(q : k)) := by
        rw [seqWt, Finset.prod_range_succ, hp, Function.update_self]; rfl
      rw [w1, w2]
      ring
    · intro x hx y hy hxy
      have e := congrFun hxy
      funext j
      by_cases hj : j = n
      · subst hj; rw [(mem_winSet.mp hx) j le_rfl, (mem_winSet.mp hy) j le_rfl]
      · have := e j; simpa [Function.update_apply, hj] using this
    · rw [Finset.disjoint_left]
      intro ρ h1 h2
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h2
      have := (mem_winSet.mp h1) n le_rfl
      simp at this

/-- The diagonal operator of the weights. -/
noncomputable def wtOp (q : kˣ) (n : ℕ) : Module.End k (ModelSpace k) :=
  Finsupp.lsum k (fun σ => LinearMap.toSpanSingleton k _ (single σ (seqWt q n σ)))

@[simp] lemma wtOp_single (q : kˣ) (n : ℕ) (σ : ℕ → Bool) (c : k) :
    wtOp q n (single σ c) = single σ (c * seqWt q n σ) := by
  simp [wtOp, Finsupp.smul_single]

/-- Swapping two adjacent different bits keeps the weight. -/
lemma wt_swap (q : kˣ) {n j : ℕ} (hj : j + 2 ≤ n) (σ : ℕ → Bool) :
    seqWt q n (set2 σ j (σ (j + 1)) (σ j)) = seqWt q n σ := by
  have e : set2 σ j (σ (j + 1)) (σ j) = σ ∘ Equiv.swap j (j + 1) := by
    funext t
    simp only [set2, Function.update_apply, Function.comp_apply]
    by_cases h1 : t = j + 1
    · subst h1; simp
    · by_cases h2 : t = j
      · subst h2; simp
      · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [e]
  unfold seqWt
  exact Equiv.Perm.prod_comp (Equiv.swap j (j + 1)) (Finset.range n) (fun t => if σ t then -(q : k) else
    -((q⁻¹ : kˣ) : k)) (by
      intro t ht
      have : t = j ∨ t = j + 1 := by
        by_contra hc; push_neg at hc; exact ht (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
      rcases this with rfl | rfl <;> simp <;> omega)

lemma modelE_comm_wt (q : kˣ) {n j : ℕ} (hj : j + 2 ≤ n) : modelE q j * wtOp q n = wtOp q n * modelE q j := by
  refine model_ext fun σ => ?_
  simp only [Module.End.mul_apply, wtOp_single, one_mul, modelE_single]
  have hs := wt_swap q hj σ
  rcases h0 : σ j with _ | _ <;> rcases h1 : σ (j + 1) with _ | _ <;> rw [h0, h1] at hs
  · simp [eBasis, h0, h1]
  · simp only [eBasis, h0, h1]
    rw [one_smul, map_sub, map_smul, wtOp_single, wtOp_single, hs]
    simp [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_comm]
  · simp only [eBasis, h0, h1]
    rw [one_smul, map_sub, map_smul, wtOp_single, wtOp_single, hs]
    simp [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_comm]
  · simp [eBasis, h0, h1]

lemma mem_CSub_comm_wt (q : kˣ) {n : ℕ} {z : Module.End k (ModelSpace k)} (hz : z ∈ CSub q (n - 1)) :
    z * wtOp q n = wtOp q n * z := by
  have hle : CSub q (n - 1) ≤ Subalgebra.centralizer k {wtOp q n} := by
    unfold CSub tlSub
    refine Algebra.adjoin_le ?_
    rintro x ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg; subst hg
    exact (modelE_comm_wt q (by omega)).symm
  have h := hle hz
  rw [Subalgebra.mem_centralizer_iff] at h
  exact (h _ rfl).symm

lemma wtOp_apply (q : kˣ) (n : ℕ) (w : ModelSpace k) (σ : ℕ → Bool) : wtOp q n w σ = w σ * seqWt q n σ := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, add_mul]
  | single ρ c =>
    rw [wtOp_single]
    by_cases h : ρ = σ
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), zero_mul]

open Classical in
/-- Expansion of a window vector in the basis. -/
lemma apply_eq_sum_winSet {n : ℕ} {v : ModelSpace k} (hv : v ∈ Win k n) (W : Module.End k (ModelSpace k))
    (σ : ℕ → Bool) : W v σ = ∑ τ ∈ winSet n, v τ * W (single τ 1) σ := by
  have hsub : v.support ⊆ winSet n := fun τ hτ => mem_winSet.mpr (hv (Finsupp.mem_support_iff.mp hτ |> fun h => by
    simpa using hτ))
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, Finsupp.sum, Finsupp.finset_sum_apply]
  rw [Finset.sum_subset hsub (fun τ _ hτ => by rw [Finsupp.notMem_support_iff.mp hτ]; simp)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [show single τ (v τ) = v τ • single τ (1 : k) by simp, map_smul, Finsupp.smul_apply, smul_eq_mul]

open Classical in
/-- **Cyclicity of the Markov trace** on the Temperley–Lieb algebra. -/
theorem mtr_mul_comm (q : kˣ) {n : ℕ} (hn : 1 ≤ n) {X Y : Module.End k (ModelSpace k)} (hX : X ∈ CSub q (n - 1))
    (hY : Y ∈ CSub q (n - 1)) : mtr q n (X * Y) = mtr q n (Y * X) := by
  rw [mtr_eq_wtr q n _ (Subalgebra.mul_mem _ hX hY), mtr_eq_wtr q n _ (Subalgebra.mul_mem _ hY hX)]
  have hXw := mem_CSub_comm_wt q hX
  have rel : ∀ σ τ, seqWt q n σ * X (single τ 1) σ = X (single τ 1) σ * seqWt q n τ := by
    intro σ τ
    have e := congrArg (fun f => (f (single τ (1 : k))) σ) hXw
    simp only [Module.End.mul_apply, wtOp_single, one_mul, wtOp_apply] at e
    rw [show single τ (seqWt q n τ) = seqWt q n τ • single τ (1 : k) by simp, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at e
    rw [mul_comm (seqWt q n σ), ← e, mul_comm]
  have hwin : ∀ (W : Module.End k (ModelSpace k)), W ∈ CSub q (n - 1) → ∀ σ ∈ winSet n, W (single σ 1) ∈ Win k n :=
    fun W hW σ hσ => preserves_of_mem q (N := n) (m := n - 1) (by omega) hW _ (single_mem_Win (mem_winSet.mp hσ) 1)
  unfold wtr
  calc ∑ σ ∈ winSet n, seqWt q n σ * (X * Y) (single σ 1) σ
      = ∑ σ ∈ winSet n, ∑ τ ∈ winSet n, Y (single σ 1) τ * (seqWt q n σ * X (single τ 1) σ) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [Module.End.mul_apply, apply_eq_sum_winSet (hwin Y hY σ hσ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_; ring
    _ = ∑ τ ∈ winSet n, seqWt q n τ * ∑ σ ∈ winSet n, X (single τ 1) σ * Y (single σ 1) τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [rel]; ring
    _ = ∑ τ ∈ winSet n, seqWt q n τ * (Y * X) (single τ 1) τ := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [Module.End.mul_apply, apply_eq_sum_winSet (hwin X hX τ hτ)]

end Lightlike.TemperleyLieb
