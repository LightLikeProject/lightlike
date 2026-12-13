import Lightlike.Probability.PoissonProcess.Superposition

/-!
# Existence of Poisson processes with s-finite intensity

For an s-finite measure `λ = ∑ⱼ λⱼ` (`λⱼ` finite), the superposition `superN` of independent finite Poisson processes
of the pieces (`Superposition.lean`) is a Poisson process with intensity `λ`.

* The count of `B` is the countable sum `∑ⱼ Nⱼ(B)` of independent counts with laws `Po(λⱼ(B))`
  (`iIndepFun_pieceCount`, `map_pieceCount`). Its partial sums have the laws `Po(∑_{j<m} λⱼ(B))` (Mathlib
  `poissonMeasure_conv_poissonMeasure`, `map_partialCount`); if `λ(B) < ∞`, the sum has the law `Po(λ(B))`
  (`map_superN_apply`), by continuity from above of `P(N(B) ≤ x)` and continuity of `r ↦ Po(r)(T)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Nat
open Lightlike.CausalSets.PoissonProcessCounts

universe u

namespace Lightlike.Probability

/-! ### Poisson laws -/

lemma poissonMeasure_zero_eq : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.2 fun n => ?_
  rw [poissonMeasure_singleton]
  rcases n with _ | n <;> simp

/-- `r ↦ Po(r)(T)` is continuous when `T` is finite or all of `ℕ`. -/
lemma continuous_poissonMeasure_apply {T : Set ℕ} (hT : T.Finite ∨ T = univ) :
    Continuous fun r : ℝ≥0 => poissonMeasure r T := by
  rcases hT with hT | rfl
  · have e : ∀ r : ℝ≥0, poissonMeasure r T =
        ∑ n ∈ hT.toFinset, ENNReal.ofReal (Real.exp (-r) * r ^ n / n !) := fun r => by
      conv_lhs => rw [← hT.coe_toFinset]
      rw [← sum_measure_singleton]
      exact Finset.sum_congr rfl fun n _ => poissonMeasure_singleton r n
    simp_rw [e]
    exact continuous_finsetSum _ fun n _ => ENNReal.continuous_ofReal.comp (by fun_prop)
  · simp_rw [measure_univ]
    exact continuous_const

variable {α : Type*} [MeasurableSpace α] (lam : Measure α) [SFinite lam] (a₀ : α)

/-! ### The counts of the pieces -/

/-- The count in `B` of the `j`-th piece. -/
noncomputable def pieceCount (B : Set α) (j : ℕ) (ω : ℕ → ℕ × (ℕ → α)) : ℕ := ptCount B (ω j).1 (ω j).2

lemma measurable_pieceCount {B : Set α} (hB : MeasurableSet B) (j : ℕ) : Measurable (pieceCount B j) :=
  (measurable_ptCount_nat hB).comp (measurable_pi_apply j)

lemma measurable_partialCount {B : Set α} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (∑ j ∈ Finset.range m, pieceCount B j) := by
  rw [Finset.sum_fn]
  exact Finset.measurable_sum _ fun j _ => measurable_pieceCount hB j

/-- The counts of the pieces are independent. -/
lemma iIndepFun_pieceCount {B : Set α} (hB : MeasurableSet B) :
    iIndepFun (fun j => pieceCount B j) (superposition lam a₀) :=
  iIndepFun_infinitePi (P := fun j => poissonProcess (sRate lam j) (sLaw lam a₀ j))
    (X := fun _ (p : ℕ × (ℕ → α)) => ptCount B p.1 p.2) fun _ => measurable_ptCount_nat hB

/-- The count of the `j`-th piece has the law `Po(λⱼ(B))`. -/
lemma map_pieceCount {B : Set α} (hB : MeasurableSet B) (j : ℕ) :
    (superposition lam a₀).map (pieceCount B j) = poissonMeasure (sfiniteSeq lam j B).toNNReal := by
  have e : pieceCount B j = (fun p : ℕ × (ℕ → α) => ptCount B p.1 p.2) ∘ (fun ω => ω j) := rfl
  rw [e, ← Measure.map_map (measurable_ptCount_nat hB) (measurable_pi_apply j), superposition,
    Measure.infinitePi_map_eval, map_piece_ptCount lam a₀ j hB]

/-- The partial sums of the counts are Poisson: `∑_{j<m} Nⱼ(B) ∼ Po(∑_{j<m} λⱼ(B))`. -/
lemma map_partialCount {B : Set α} (hB : MeasurableSet B) (m : ℕ) :
    (superposition lam a₀).map (∑ j ∈ Finset.range m, pieceCount B j) =
      poissonMeasure (∑ j ∈ Finset.range m, (sfiniteSeq lam j B).toNNReal) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, poissonMeasure_zero_eq]
    rw [show (0 : (ℕ → ℕ × (ℕ → α)) → ℕ) = fun _ => 0 from rfl, Measure.map_const, measure_univ, one_smul]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      IndepFun.map_add_eq_map_conv_map (measurable_partialCount hB m)
        (measurable_pieceCount hB m) ((iIndepFun_pieceCount lam a₀ hB).indepFun_finsetSum_of_notMem
          (fun j => measurable_pieceCount hB j) Finset.notMem_range_self),
      ih, map_pieceCount lam a₀ hB m, poissonMeasure_conv_poissonMeasure]

/-- **The count of a set of finite intensity is Poisson**: if `λ(B) < ∞`, `N(B)` has the law `Po(λ(B))`. -/
theorem map_superN_apply {B : Set α} (hB : MeasurableSet B) (hfin : lam B < ∞) :
    (superposition lam a₀).map (fun ω => superN ω B) =
      (poissonMeasure (lam B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  set P := superposition lam a₀
  set r : ℕ → ℝ≥0 := fun j => (sfiniteSeq lam j B).toNNReal
  have hsum : lam B = ∑' j, sfiniteSeq lam j B := by
    conv_lhs => rw [← sum_sfiniteSeq lam]
    exact Measure.sum_apply _ hB
  have hr : HasSum r (lam B).toNNReal := by
    rw [hsum, ENNReal.tsum_toNNReal_eq fun j => measure_ne_top _ _]
    exact (ENNReal.summable_toNNReal_of_tsum_ne_top (hsum ▸ hfin.ne)).hasSum
  set S : ℕ → (ℕ → ℕ × (ℕ → α)) → ℕ := fun m => ∑ j ∈ Finset.range m, pieceCount B j
  have hS : ∀ m, Measurable (S m) := fun m => measurable_partialCount hB m
  have hSapp : ∀ m ω, S m ω = ∑ j ∈ Finset.range m, pieceCount B j ω := fun m ω => Finset.sum_apply _ _ _
  have hN : ∀ ω, superN ω B = ⨆ m, (S m ω : ℝ≥0∞) := fun ω => by
    rw [superN_apply _ hB, ENNReal.tsum_eq_iSup_nat]
    congr 1
    funext m
    rw [hSapp, Nat.cast_sum]
    rfl
  have hNm : Measurable fun ω => superN ω B := (Measure.measurable_coe hB).comp measurable_superN
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hNm measurableSet_Iic, Measure.map_apply measurable_from_top measurableSet_Iic]
  set T : Set ℕ := (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' Iic x
  have hset : (fun ω => superN ω B) ⁻¹' Iic x = ⋂ m, S m ⁻¹' T := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, hN, iSup_le_iff, T]
  rw [hset]
  have hanti : Antitone fun m => S m ⁻¹' T := by
    intro m m' hmm' ω hω
    simp only [mem_preimage, mem_Iic, T] at hω ⊢
    refine le_trans ?_ hω
    rw [hSapp, hSapp]
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono hmm')
  have hlim1 := tendsto_measure_iInter_atTop (μ := P) (s := fun m => S m ⁻¹' T)
    (fun m => (hS m (MeasurableSet.of_discrete)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hlaw : ∀ m, P (S m ⁻¹' T) = poissonMeasure (∑ j ∈ Finset.range m, r j) T := fun m => by
    rw [← Measure.map_apply (hS m) MeasurableSet.of_discrete]
    exact congrArg (· T) (map_partialCount lam a₀ hB m)
  have hT : T.Finite ∨ T = univ := by
    by_cases hx : x = ∞
    · right; ext n; simp [T, hx]
    · left
      refine (Set.finite_Iic ⌊x.toReal⌋₊).subset fun n hn => ?_
      simp only [mem_preimage, mem_Iic, T] at hn
      have : (n : ℝ) ≤ x.toReal := by
        have := ENNReal.toReal_mono hx hn
        simpa using this
      exact Nat.le_floor this
  have hlim2 : Tendsto (fun m => poissonMeasure (∑ j ∈ Finset.range m, r j) T) atTop
      (𝓝 (poissonMeasure (lam B).toNNReal T)) :=
    ((continuous_poissonMeasure_apply hT).tendsto _).comp hr.tendsto_sum_nat
  simp only [Function.comp_def, hlaw] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- The Poisson mass of `{0, …, n}` tends to `0` as the rate tends to infinity. -/
lemma tendsto_poissonMeasure_Iic_atTop (n : ℕ) :
    Tendsto (fun r : ℝ≥0 => poissonMeasure r (Iic n)) atTop (𝓝 0) := by
  have hset : (Iic n : Set ℕ) = ↑(Finset.range (n + 1)) := by
    ext k; simp
  have h : ∀ r : ℝ≥0, poissonMeasure r (Iic n) =
      ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-r) * r ^ k / k !) := fun r => by
    rw [hset, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun k _ => poissonMeasure_singleton r k
  simp_rw [h]
  rw [show (0 : ℝ≥0∞) = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal 0 by simp]
  refine tendsto_finsetSum _ fun k _ => ENNReal.tendsto_ofReal ?_
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).div_const
    (k ! : ℝ)
  rw [zero_div] at h1
  refine h1.congr fun r => ?_
  simp only [Function.comp_apply, id]
  ring

/-- **A set of infinite intensity has infinitely many points**: if `λ(B) = ∞`, then `N(B) = ∞` almost surely, since
the partial counts are Poisson with means tending to infinity. -/
theorem superN_eq_top_ae {B : Set α} (hB : MeasurableSet B) (hinf : lam B = ∞) :
    ∀ᵐ ω ∂(superposition lam a₀), superN ω B = ∞ := by
  set P := superposition lam a₀
  set r : ℕ → ℝ≥0 := fun j => (sfiniteSeq lam j B).toNNReal
  have hsum : lam B = ∑' j, sfiniteSeq lam j B := by
    conv_lhs => rw [← sum_sfiniteSeq lam]
    exact Measure.sum_apply _ hB
  have hcoe : ∀ j, (r j : ℝ≥0∞) = sfiniteSeq lam j B := fun j => ENNReal.coe_toNNReal (measure_ne_top _ _)
  have htend : Tendsto (fun m => ∑ j ∈ Finset.range m, r j) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ?_
    have hb : (b : ℝ≥0∞) < ⨆ m, ∑ j ∈ Finset.range m, (r j : ℝ≥0∞) := by
      rw [← ENNReal.tsum_eq_iSup_nat]
      simp_rw [hcoe, ← hsum, hinf]
      exact ENNReal.coe_lt_top
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 hb
    refine ⟨m, fun m' hm' => ?_⟩
    have h2 : (b : ℝ≥0∞) < ∑ j ∈ Finset.range m', (r j : ℝ≥0∞) :=
      hm.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono hm'))
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_lt_coe] at h2
    exact h2.le
  set S : ℕ → (ℕ → ℕ × (ℕ → α)) → ℕ := fun m => ∑ j ∈ Finset.range m, pieceCount B j
  have hS : ∀ m, Measurable (S m) := fun m => measurable_partialCount hB m
  have hSapp : ∀ m ω, S m ω = ∑ j ∈ Finset.range m, pieceCount B j ω := fun m ω => Finset.sum_apply _ _ _
  have hN : ∀ ω, superN ω B = ⨆ m, (S m ω : ℝ≥0∞) := fun ω => by
    rw [superN_apply _ hB, ENNReal.tsum_eq_iSup_nat]
    congr 1
    funext m
    rw [hSapp, Nat.cast_sum]
    rfl
  have hle : ∀ n : ℕ, P {ω | superN ω B ≤ n} = 0 := by
    intro n
    have hbound : ∀ m, P {ω | superN ω B ≤ n} ≤ poissonMeasure (∑ j ∈ Finset.range m, r j) (Iic n) := by
      intro m
      calc P {ω | superN ω B ≤ n} ≤ P (S m ⁻¹' Iic n) := measure_mono fun ω hω => by
              simp only [mem_ofPred_eq, hN, iSup_le_iff] at hω
              simp only [mem_preimage, mem_Iic]
              exact_mod_cast hω m
        _ = poissonMeasure (∑ j ∈ Finset.range m, r j) (Iic n) := by
              rw [← Measure.map_apply (hS m) MeasurableSet.of_discrete]
              exact congrArg (· (Iic n)) (map_partialCount lam a₀ hB m)
    exact le_antisymm (ge_of_tendsto' ((tendsto_poissonMeasure_Iic_atTop n).comp htend) hbound) bot_le
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hle)
  simp only [mem_ofPred_eq] at hω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω
  exact mem_iUnion.2 ⟨n, hn.le⟩

/-! ### Independence on disjoint sets -/

section Indep

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [MeasurableSpace α] in
/-- Independence pulls back along a measurable map: if the `fᵢ` are independent under `P.map g`, the `fᵢ ∘ g` are
independent under `P`. -/
lemma iIndepFun_comp_of_map {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Ω'} (hg : Measurable g) {f : ∀ i, Ω' → β i}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun f (P.map g)) : iIndepFun (fun i => f i ∘ g) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => ((hf i).comp hg).aemeasurable]
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable] at h
  rw [show (fun ω i => (f i ∘ g) ω) = (fun ω' i => f i ω') ∘ g from rfl,
    ← Measure.map_map (measurable_pi_iff.2 hf) hg, h]
  congr 1
  funext i
  rw [Measure.map_map (hf i) hg]

omit [MeasurableSpace α] in
/-- **Columns of an independent array are independent**: if the `X i j`, indexed by pairs, are independent, then
the families `(X i j)ⱼ`, indexed by `i`, are independent. (The converse of Mathlib's `iIndepFun_uncurry`.) -/
lemma iIndepFun_curry {ι κ 𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ι → κ → Ω → 𝓧} (mX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : (_ : ι) × κ) ω => X p.1 p.2 ω) P) :
    iIndepFun (fun i ω => (X i · ω)) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have hU := (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 h
  set e := MeasurableEquiv.piCurry (fun (_ : ι) (_ : κ) => 𝓧)
  have hcol : ∀ i, P.map (fun ω j => X i j ω) = Measure.infinitePi fun j => P.map (X i j) := fun i => by
    have hc : iIndepFun (fun j ω => X i j ω) P := iIndepFun.precomp (g := Sigma.mk i) sigma_mk_injective h
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 hc
  calc P.map (fun ω i j => X i j ω)
      = (P.map fun ω (p : (_ : ι) × κ) => X p.1 p.2 ω).map e := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = (Measure.infinitePi fun p : (_ : ι) × κ => P.map (X p.1 p.2)).map e := by rw [hU]
    _ = Measure.infinitePi fun i => Measure.infinitePi fun j => P.map (X i j) :=
        Measure.infinitePi_map_piCurry (X := fun (_ : ι) (_ : κ) => 𝓧) fun i j => P.map (X i j)
    _ = Measure.infinitePi fun i => P.map (fun ω j => X i j ω) := by simp_rw [hcol]

omit [MeasurableSpace α] in
/-- Constant random variables are independent. -/
lemma iIndepFun_const_fun {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ∀ i, β i) : iIndepFun (fun i (_ : Ω) => c i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s S _
  by_cases h : ∀ i ∈ s, c i ∈ S i
  · have e : ⋂ i ∈ s, (fun _ : Ω => c i) ⁻¹' S i = univ := by
      ext ω; simp only [mem_iInter, mem_preimage, mem_univ, iff_true]; exact h
    rw [e, measure_univ]
    exact (Finset.prod_eq_one fun i hi => by simp [h i hi]).symm
  · simp only [not_forall] at h
    obtain ⟨i, hi, hci⟩ := h
    have e : ⋂ i ∈ s, (fun _ : Ω => c i) ⁻¹' S i = ∅ := by
      ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i, hi, hci⟩
    rw [e, measure_empty]
    exact (Finset.prod_eq_zero hi (by simp [hci])).symm

end Indep

/-- **Independent counts on disjoint sets** for the superposition. -/
theorem iIndepFun_superN {k : ℕ} {B : Fin k → Set α} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => superN ω (B i)) (superposition lam a₀) := by
  set P := superposition lam a₀
  -- the array of piece counts: across pieces by the product, within a piece by the finite theorem
  have h1 : iIndepFun (fun (j : ℕ) ω (i : Fin k) => pieceCount (B i) j ω) P :=
    iIndepFun_infinitePi (P := fun j => poissonProcess (sRate lam j) (sLaw lam a₀ j))
      (X := fun _ (p : ℕ × (ℕ → α)) (i : Fin k) => ptCount (B i) p.1 p.2)
      fun _ => measurable_pi_iff.2 fun i => measurable_ptCount_nat (hB i)
  have h2 : ∀ j, iIndepFun (fun (i : Fin k) ω => pieceCount (B i) j ω) P := by
    intro j
    have hfin := (iIndepFun_poissonProcess_ptCount (sRate lam j) (sLaw lam a₀ j) hB hd).comp
      (fun _ x => ⌊x⌋₊) fun _ => Nat.measurable_floor
    have hmap : P.map (fun ω => ω j) = poissonProcess (sRate lam j) (sLaw lam a₀ j) :=
      Measure.infinitePi_map_eval _ j
    rw [← hmap] at hfin
    have := iIndepFun_comp_of_map P (measurable_pi_apply j)
      (fun i => (measurable_poissonProcess_ptCount (hB i)).nat_floor) hfin
    simpa [Function.comp_def, pieceCount, Nat.floor_natCast] using this
  have harr := iIndepFun_uncurry' (P := P) (X := fun (j : ℕ) (i : Fin k) ω => pieceCount (B i) j ω)
    (fun j i => measurable_pieceCount (hB i) j) h1 h2
  -- regroup by sets: the columns `(Nⱼ(Bᵢ))ⱼ` are independent
  have harr' : iIndepFun (fun (p : (_ : Fin k) × ℕ) ω => pieceCount (B p.1) p.2 ω) P :=
    harr.precomp (g := fun p : (_ : Fin k) × ℕ => (p.2, p.1)) fun p q h => by
      obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  have hcols := iIndepFun_curry P (X := fun (i : Fin k) (j : ℕ) ω => pieceCount (B i) j ω)
    (fun i j => measurable_pieceCount (hB i) j) harr'
  have hF : Measurable fun c : ℕ → ℕ => ∑' j, (c j : ℝ≥0∞) :=
    Measurable.tsum fun j => measurable_from_top.comp (measurable_pi_apply j)
  have := hcols.comp (fun _ c => ∑' j, (c j : ℝ≥0∞)) fun _ => hF
  convert this using 2 with i
  funext ω
  simp only [Function.comp_apply]
  rw [superN_apply _ (hB i)]
  rfl

/-! ### Existence -/

/-- **Existence of Poisson processes with s-finite intensity** (Last–Penrose, Theorem 3.6): for every s-finite
measure `λ` there is a Poisson process with intensity `λ` (`IsPoissonProcess`, with `N(B) = ∞` a.s. for `λ(B) = ∞`). -/
theorem exists_isPoissonProcess_of_sFinite {α : Type u} [MeasurableSpace α] (lam : Measure α) [SFinite lam] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ N : Ω → Measure α, IsPoissonProcess P N lam := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · -- the empty space: the zero measure
    refine ⟨PUnit, ⊤, Measure.dirac PUnit.unit, inferInstance, fun _ => 0,
      measurable_const, fun ω B _ => ⟨0, by simp⟩, fun B _ _ => ?_, fun k B _ _ => ?_, fun B _ hinf => ?_,
      fun _ => IsCountingSum.of_finite fun B _ => ⟨0, by simp⟩⟩
    · have hB : B = ∅ := Set.eq_empty_of_isEmpty B
      subst hB
      simp only [measure_empty, ENNReal.toNNReal_zero, poissonMeasure_zero_eq]
      rw [Measure.map_const, measure_univ, one_smul, Measure.map_dirac' measurable_from_top]
      simp
    · simpa using iIndepFun_const_fun (Measure.dirac PUnit.unit) (fun _ : Fin k => (0 : ℝ≥0∞))
    · rw [Set.eq_empty_of_isEmpty B, measure_empty] at hinf
      exact absurd hinf ENNReal.zero_ne_top
  · refine ⟨ℕ → ℕ × (ℕ → α), inferInstance, superposition lam a₀, inferInstance, superN,
      measurable_superN, fun ω B hB => superN_mem_range ω hB, fun B hB hfin => map_superN_apply lam a₀ hB hfin,
      fun k B hB hd => iIndepFun_superN lam a₀ hB hd, fun B hB hinf => superN_eq_top_ae lam a₀ hB hinf,
      isCountingSum_superN⟩

/-- **Existence of Poisson processes with σ-finite intensity** (the RN1 main theorem): for every σ-finite measure
`λ` on a measurable space there is a Poisson process with intensity `λ`. A corollary of the s-finite case. -/
theorem exists_isPoissonProcess {α : Type u} [MeasurableSpace α] (lam : Measure α) [SigmaFinite lam] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ N : Ω → Measure α, IsPoissonProcess P N lam :=
  exists_isPoissonProcess_of_sFinite lam

end Lightlike.Probability
