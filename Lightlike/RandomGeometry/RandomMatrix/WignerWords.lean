import Lightlike.RandomGeometry.RandomMatrix.WignerMoments

/-!
# Wigner's theorem by moments: the word expansion (statements)

The route of Anderson, Guionnet and Zeitouni, §2.1.3 (the proof of Lemma 2.1.6), split into
statements. A closed word of length `k` on `N` letters is a map `w : Fin k → Fin N`, read cyclically;
its edges are the unordered pairs `{w t, w (t + 1)}`.

* `ExpMomentWordExpansion`: `m_k^N = N^{-1-k/2} Σ_w E Π_t ξ(w t, w (t+1))`, with `ξ` the unscaled
  entries (`WignerEntries.entry`);
* `WordWeightVanishes`: a word with an edge used exactly once has expectation `0`;
* `WordWeightBounded`: the expectations are bounded uniformly in the word, for each `k`;
* `VertexBound`, `VertexBoundEq`: a word whose edges are all used at least twice has at most
  `k/2 + 1` letters, with equality only for tree words (`IsTreeWord`);
* `TreeWordWeight`: a tree word has expectation `1`;
* `CardTreeWords`: there are `Cat(m) · N (N − 1) ⋯ (N − m)` tree words of length `2m` (`m ≥ 1`).

Together they give `WignerMomentsConverge`; the assembly is a later piece. Proven so far: (1),
`expMomentWordExpansion`, (2), `wordWeightVanishes` (independence of the single-use entry from the
others), (3), `wordWeightBounded` (largest factor and identical distribution), and (6), `treeWordWeight`
(the product over a tree word is the product of the squares of distinct independent entries); (1) goes through `matrix_trace_pow_succ` and the integrability of word products
(`WignerEntries.integrable_word`, Hölder). Numerical check (Python, outside the repository): the
count of `CardTreeWords` for `m = 1, 2, 3` and `N ≤ 5`, and the bound and equality case of
`VertexBound` for `k ≤ 7`, by enumeration.
-/

open MeasureTheory Finset

namespace Lightlike.RandomGeometry.Wigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace WignerEntries

variable (W : WignerEntries μ)

/-- The unscaled entry `ξ(i, j)`: `Z i j` above the diagonal, `Z j i` below it, `Y i` on it. -/
def entry (i j : ℕ) (ω : Ω) : ℝ := if i < j then W.Z i j ω else if j < i then W.Z j i ω else W.Y i ω

/-- The expectation of a closed word: `E Π_t ξ(w t, w (t + 1))`, indices read cyclically. -/
noncomputable def wordWeight {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  ∫ ω, ∏ t : Fin k, W.entry (w t) (w (finRotate k t)) ω ∂μ

end WignerEntries

/-- The number of times a closed word uses the unordered edge `e`. -/
def edgeCount {k : ℕ} (w : Fin k → ℕ) (e : Sym2 ℕ) : ℕ :=
  #{t : Fin k | s(w t, w (finRotate k t)) = e}

/-- The number of distinct letters of a word. -/
def numLetters {k : ℕ} (w : Fin k → ℕ) : ℕ := #(univ.image w)

/-- A **tree word** of length `2m`: no edge is a loop, every edge it uses is used exactly twice, and it
has `m + 1` letters (so its graph is a tree with `m` edges, each walked once in each direction). -/
def IsTreeWord {m : ℕ} (w : Fin (2 * m) → ℕ) : Prop :=
  (∀ t, w t ≠ w (finRotate (2 * m) t)) ∧ (∀ e, edgeCount w e = 0 ∨ edgeCount w e = 2) ∧
    numLetters w = m + 1

/-- **The word expansion** (AGZ (2.1.10)–(2.1.11)): `m_k^N = N^{-1-k/2} Σ_w E Π_t ξ(w t, w (t+1))`,
over the closed words `w : Fin k → Fin N`, for `k ≥ 1` (at `k = 0` the trace is `N` and there is one
empty word). -/
def ExpMomentWordExpansion : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (N k : ℕ), 1 ≤ N → 1 ≤ k →
    expMoment W N k =
      (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ k * ∑ w : Fin k → Fin N, W.wordWeight (fun t => (w t : ℕ))

/-- **A word with an edge used exactly once has expectation `0`** (independence and centred
entries). -/
def WordWeightVanishes : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (k : ℕ) (w : Fin k → ℕ), (∃ e, edgeCount w e = 1) → W.wordWeight w = 0

/-- **The expectations of the words of length `k` are bounded uniformly in the word** (finite
moments and Hölder). -/
def WordWeightBounded : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (k : ℕ), ∃ C : ℝ, ∀ w : Fin k → ℕ, |W.wordWeight w| ≤ C

/-- **The vertex bound** (AGZ, the count of the graph of a word): a closed word of length `k` whose
edges are all used at least twice has at most `k/2 + 1` letters. -/
def VertexBound : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ e, edgeCount w e ≠ 1) → numLetters w ≤ k / 2 + 1

/-- **The equality case of the vertex bound**: a closed word of length `2m` (`m ≥ 1`) whose edges are
all used at least twice and which has `m + 1` letters is a tree word. -/
def VertexBoundEq : Prop :=
  ∀ (m : ℕ) (w : Fin (2 * m) → ℕ), 1 ≤ m → (∀ e, edgeCount w e ≠ 1) → numLetters w = m + 1 →
    IsTreeWord w

/-- **A tree word has expectation `1`**: each of its `m` edges is an off-diagonal entry used twice,
of variance `1`. -/
def TreeWordWeight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ)
    (m : ℕ) (w : Fin (2 * m) → ℕ), IsTreeWord w → W.wordWeight w = 1

/-- **The tree words are counted by the Catalan numbers** (AGZ Lemma 2.1.2 with the Dyck-path
bijection): for `m ≥ 1` there are `Cat(m) · N (N − 1) ⋯ (N − m)` tree words of length `2m` on `N`
letters. -/
def CardTreeWords : Prop :=
  ∀ m N : ℕ, 1 ≤ m →
    Nat.card {w : Fin (2 * m) → Fin N // IsTreeWord (fun t => (w t : ℕ))} =
      catalan m * N.descFactorial (m + 1)

/-! ## The word expansion (1) -/

/-- A power of a matrix as a sum over paths with fixed ends: `(M^(n+1)) i j` is the sum over the
interior vertices `p` of the products along `i, p 0, …, p (n-1), j`. -/
theorem matrix_pow_succ_apply {R : Type*} [CommSemiring R] {N : ℕ} (M : Matrix (Fin N) (Fin N) R) :
    ∀ (n : ℕ) (i j : Fin N), (M ^ (n + 1)) i j =
      ∑ p : Fin n → Fin N, ∏ t : Fin (n + 1),
        M ((Fin.cons i (Fin.snoc p j) : Fin (n + 2) → Fin N) t.castSucc)
          ((Fin.cons i (Fin.snoc p j) : Fin (n + 2) → Fin N) t.succ)
  | 0, i, j => by
    show (M ^ 1) i j = _
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
    rfl
  | n + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_succ_apply M n, Finset.mul_sum]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1

/-- **The trace of a power as a sum over closed words**: `tr M^(n+1) = Σ_w Π_t M (w t) (w (t + 1))`,
indices read cyclically. -/
theorem matrix_trace_pow_succ {R : Type*} [CommSemiring R] {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (n : ℕ) : (M ^ (n + 1)).trace =
      ∑ w : Fin (n + 1) → Fin N, ∏ t : Fin (n + 1), M (w t) (w (finRotate (n + 1) t)) := by
  simp only [Matrix.trace, Matrix.diag, matrix_pow_succ_apply]
  rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  · induction t using Fin.cases with
    | zero => rfl
    | succ s => simp
  · induction t using Fin.lastCases with
    | last => simp
    | cast s =>
      have hr : finRotate (n + 1) s.castSucc = s.succ := finRotate_of_lt s.isLt
      rw [hr]
      simp

namespace WignerEntries

variable (W : WignerEntries μ)

lemma memLp_of_abs_pow {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ k : ℕ, Integrable (fun ω => |f ω| ^ k) μ) (k : ℕ) (hk : k ≠ 0) : MemLp f k μ := by
  rw [← integrable_norm_rpow_iff hf (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)]
  simpa [Real.norm_eq_abs, Real.rpow_natCast] using h k

lemma entry_eq (i j : ℕ) :
    W.entry i j = if i < j then W.Z i j else if j < i then W.Z j i else W.Y i := by
  funext ω; unfold entry; split_ifs <;> rfl

lemma memLp_entry (i j k : ℕ) (hk : k ≠ 0) : MemLp (W.entry i j) k μ := by
  have hZ : MemLp (W.Z 0 1) k μ :=
    memLp_of_abs_pow ((W.identZ 0 1 Nat.zero_lt_one).aemeasurable_fst.aestronglyMeasurable)
      W.momZ k hk
  have hY : MemLp (W.Y 0) k μ :=
    memLp_of_abs_pow ((W.identY 0).aemeasurable_fst.aestronglyMeasurable) W.momY k hk
  rw [entry_eq]
  split_ifs with h1 h2
  · exact (W.identZ i j h1).memLp_iff.2 hZ
  · exact (W.identZ j i h2).memLp_iff.2 hZ
  · exact (W.identY i).memLp_iff.2 hY

/-- The product along a closed word is integrable (Hölder, all moments finite). -/
lemma integrable_word [IsProbabilityMeasure μ] {k : ℕ} (w : Fin k → ℕ) :
    Integrable (fun ω => ∏ t : Fin k, W.entry (w t) (w (finRotate k t)) ω) μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := MemLp.fun_prod (s := Finset.univ) (p := fun _ => (k : ENNReal))
      (fun t _ => W.memLp_entry (w t) (w (finRotate k t)) k hk.ne')
    have he : (∑ _t ∈ (Finset.univ : Finset (Fin k)), ((k : ENNReal))⁻¹)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k), inv_one]
    rw [he] at h
    exact memLp_one_iff_integrable.1 h

lemma wignerMatrix_eq_entry (N : ℕ) (ω : Ω) (i j : Fin N) :
    wignerMatrix W N ω i j = W.entry i j ω / √(N : ℝ) := by
  unfold wignerMatrix entry; split_ifs <;> rfl

end WignerEntries

/-- **(1) The word expansion.** -/
theorem expMomentWordExpansion : ExpMomentWordExpansion := by
  intro Ω _ μ _ W N k _ hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  unfold expMoment
  simp_rw [matrix_trace_pow_succ, W.wignerMatrix_eq_entry, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_finsetSum _ fun w _ => (W.integrable_word (fun t => (w t : ℕ))).mul_const _]
  simp_rw [integral_mul_const, WignerEntries.wordWeight]
  rw [← Finset.sum_mul]
  ring

/-! ## (2) A word with an edge used once has expectation `0` -/

/-- The index of the independent variable behind the entry `ξ(a, b)`. -/
def entryIdx (a b : ℕ) : EntryIndex :=
  if h : a < b then Sum.inl ⟨(a, b), h⟩ else if h' : b < a then Sum.inl ⟨(b, a), h'⟩ else Sum.inr a

lemma sym2_eq_of_entryIdx_eq {a b c d : ℕ} (h : entryIdx a b = entryIdx c d) : s(a, b) = s(c, d) := by
  unfold entryIdx at h
  rw [Sym2.eq_iff]
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h <;> omega

namespace WignerEntries

variable (W : WignerEntries μ)

/-- The independent variable with index `e`. -/
def entryVar (e : EntryIndex) : Ω → ℝ := Sum.elim (fun p => W.Z p.1.1 p.1.2) W.Y e

lemma entry_eq_entryVar (a b : ℕ) : W.entry a b = W.entryVar (entryIdx a b) := by
  funext ω; unfold entry entryVar entryIdx; split_ifs <;> rfl

lemma aemeasurable_entryVar (e : EntryIndex) : AEMeasurable (W.entryVar e) μ := by
  rcases e with ⟨⟨i, j⟩, h⟩ | i
  · exact (W.identZ i j h).aemeasurable_fst
  · exact (W.identY i).aemeasurable_fst

lemma integral_entryVar (e : EntryIndex) : ∫ ω, W.entryVar e ω ∂μ = 0 := by
  rcases e with ⟨⟨i, j⟩, h⟩ | i
  · exact (W.identZ i j h).integral_eq.trans W.meanZ
  · exact W.integral_Y i

end WignerEntries

/-- **(2) A word with an edge used exactly once has expectation `0`.** -/
theorem wordWeightVanishes : WordWeightVanishes := by
  intro Ω _ μ _ W k w ⟨e, he⟩
  have hc : #({t : Fin k | s(w t, w (finRotate k t)) = e} : Finset (Fin k)) = 1 := he
  obtain ⟨t0, ht0⟩ := Finset.card_eq_one.1 hc
  have huniq : ∀ t, s(w t, w (finRotate k t)) = e ↔ t = t0 := fun t => by
    have := congrArg (t ∈ ·) ht0
    simpa using this
  set idx : Fin k → EntryIndex := fun t => entryIdx (w t) (w (finRotate k t)) with hidx
  set S : Finset EntryIndex := (Finset.univ.erase t0).image idx with hS
  have hi0 : idx t0 ∉ S := by
    intro h
    obtain ⟨t, ht, hti⟩ := Finset.mem_image.1 h
    have h1 := sym2_eq_of_entryIdx_eq hti
    have h2 : s(w t0, w (finRotate k t0)) = e := (huniq t0).2 rfl
    exact (Finset.mem_erase.1 ht).1 ((huniq t).1 (h1.trans h2))
  let X : Ω → (({idx t0} : Finset EntryIndex) → ℝ) := fun ω j => W.entryVar j ω
  let Y : Ω → (S → ℝ) := fun ω j => W.entryVar j ω
  let f : (({idx t0} : Finset EntryIndex) → ℝ) → ℝ := fun v => v ⟨idx t0, Finset.mem_singleton_self _⟩
  let g : (S → ℝ) → ℝ := fun v =>
    ∏ t ∈ Finset.univ.erase t0, if h : idx t ∈ S then v ⟨idx t, h⟩ else 0
  have hprod : ∀ ω, ∏ t, W.entry (w t) (w (finRotate k t)) ω = f (X ω) * g (Y ω) := fun ω => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
    congr 1
    · simp [f, X, W.entry_eq_entryVar, idx]
    · refine Finset.prod_congr rfl fun t ht => ?_
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem idx ht))]
      simp [Y, W.entry_eq_entryVar, idx]
  have hind : ProbabilityTheory.IndepFun X Y μ :=
    W.indep.indepFun_finset₀ {idx t0} S (Finset.disjoint_singleton_left.2 hi0)
      W.aemeasurable_entryVar
  have hX : AEMeasurable X μ := AEMeasurable.of_eval fun j => W.aemeasurable_entryVar j
  have hY : AEMeasurable Y μ := AEMeasurable.of_eval fun j => W.aemeasurable_entryVar j
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g := Finset.measurable_prod _ fun t _ => by
    by_cases h : idx t ∈ S
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  unfold WignerEntries.wordWeight
  simp_rw [hprod]
  rw [hind.integral_fun_comp_mul_comp hX hY hf.aestronglyMeasurable hg.aestronglyMeasurable]
  simp [f, X, W.integral_entryVar]

/-! ## (3) A uniform bound -/

/-- `|Π_t a_t| ≤ 1 + Σ_t |a_t|^k` for `k` reals: the product is at most the largest factor to the
power `k`. -/
lemma abs_prod_le_one_add_sum_pow {k : ℕ} (a : Fin k → ℝ) :
    |∏ t, a t| ≤ 1 + ∑ t, |a t| ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ (fun t => |a t|) Finset.univ_nonempty
    have h1 : |∏ t, a t| ≤ |a s| ^ k := by
      rw [Finset.abs_prod]
      have := Finset.prod_le_prod₀ (s := Finset.univ) (fun t _ => abs_nonneg (a t))
        (fun t ht => hs t ht)
      simpa using this
    have h2 : |a s| ^ k ≤ ∑ t, |a t| ^ k :=
      Finset.single_le_sum (f := fun t => |a t| ^ k) (fun t _ => pow_nonneg (abs_nonneg _) k)
        (Finset.mem_univ s)
    linarith

namespace WignerEntries

variable (W : WignerEntries μ)

lemma identDistrib_entry (a b : ℕ) :
    ProbabilityTheory.IdentDistrib (W.entry a b) (W.Z 0 1) μ μ ∨
      ProbabilityTheory.IdentDistrib (W.entry a b) (W.Y 0) μ μ := by
  rw [entry_eq]
  split_ifs with h1 h2
  · exact Or.inl (W.identZ a b h1)
  · exact Or.inl (W.identZ b a h2)
  · exact Or.inr (W.identY a)

/-- `|ξ(a, b)|^k` is integrable, with expectation at most `E|Z₀₁|^k + E|Y₀|^k`. -/
lemma integrable_abs_entry_pow (a b k : ℕ) :
    MeasureTheory.Integrable (fun ω => |W.entry a b ω| ^ k) μ ∧
      ∫ ω, |W.entry a b ω| ^ k ∂μ ≤
        (∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ := by
  have hm : Measurable fun x : ℝ => |x| ^ k := (continuous_abs.pow k).measurable
  have hZ0 : 0 ≤ ∫ ω, |W.Z 0 1 ω| ^ k ∂μ :=
    integral_nonneg fun ω => pow_nonneg (abs_nonneg _) k
  have hY0 : 0 ≤ ∫ ω, |W.Y 0 ω| ^ k ∂μ :=
    integral_nonneg fun ω => pow_nonneg (abs_nonneg _) k
  rcases W.identDistrib_entry a b with h | h
  · have h' := h.comp hm
    exact ⟨h'.symm.integrable_snd (W.momZ k), by
      rw [show (fun ω => |W.entry a b ω| ^ k) = (fun x : ℝ => |x| ^ k) ∘ W.entry a b from rfl,
        h'.integral_eq]
      simp only [Function.comp_def]; linarith⟩
  · have h' := h.comp hm
    exact ⟨h'.symm.integrable_snd (W.momY k), by
      rw [show (fun ω => |W.entry a b ω| ^ k) = (fun x : ℝ => |x| ^ k) ∘ W.entry a b from rfl,
        h'.integral_eq]
      simp only [Function.comp_def]; linarith⟩

end WignerEntries

/-- **(3) The expectations of the words of length `k` are bounded uniformly in the word**, by
`1 + k (E|Z₀₁|^k + E|Y₀|^k)`. -/
theorem wordWeightBounded : WordWeightBounded := by
  intro Ω _ μ _ W k
  refine ⟨1 + k * ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ), fun w => ?_⟩
  have hint : ∀ t : Fin k,
      Integrable (fun ω => |W.entry (w t) (w (finRotate k t)) ω| ^ k) μ :=
    fun t => (W.integrable_abs_entry_pow _ _ k).1
  unfold WignerEntries.wordWeight
  calc |∫ ω, ∏ t, W.entry (w t) (w (finRotate k t)) ω ∂μ|
      ≤ ∫ ω, |∏ t, W.entry (w t) (w (finRotate k t)) ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (1 + ∑ t, |W.entry (w t) (w (finRotate k t)) ω| ^ k) ∂μ :=
        integral_mono (W.integrable_word w).abs ((integrable_const 1).add
          (integrable_finsetSum _ fun t _ => hint t)) fun ω => abs_prod_le_one_add_sum_pow _
    _ = 1 + ∑ t, ∫ ω, |W.entry (w t) (w (finRotate k t)) ω| ^ k ∂μ := by
        rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun t _ => hint t),
          integral_finsetSum _ fun t _ => hint t]
        simp
    _ ≤ 1 + ∑ _t : Fin k, ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ) := by
        gcongr with t
        exact (W.integrable_abs_entry_pow _ _ k).2
    _ = 1 + k * ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ) := by simp; ring

/-! ## (6) A tree word has expectation `1` -/

lemma entryIdx_comm (a b : ℕ) : entryIdx a b = entryIdx b a := by
  unfold entryIdx
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma entryIdx_of_sym2_eq {a b c d : ℕ} (h : s(a, b) = s(c, d)) : entryIdx a b = entryIdx c d := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact entryIdx_comm _ _

lemma entryIdx_of_ne {a b : ℕ} (h : a ≠ b) : ∃ p, entryIdx a b = Sum.inl p := by
  unfold entryIdx
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · omega

/-- **(6) A tree word has expectation `1`.** -/
theorem treeWordWeight : TreeWordWeight := by
  rintro Ω _ μ _ W m w ⟨hloop, hcount, -⟩
  set idx : Fin (2 * m) → EntryIndex := fun t => entryIdx (w t) (w (finRotate (2 * m) t))
    with hidx
  set J : Finset EntryIndex := Finset.univ.image idx with hJ
  have hfib : ∀ j ∈ J, (Finset.univ.filter fun t => idx t = j).card = 2 := by
    intro j hj
    obtain ⟨t1, -, rfl⟩ := Finset.mem_image.1 hj
    have he : (Finset.univ.filter fun t => idx t = idx t1) =
        Finset.univ.filter fun t =>
          s(w t, w (finRotate (2 * m) t)) = s(w t1, w (finRotate (2 * m) t1)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨sym2_eq_of_entryIdx_eq, entryIdx_of_sym2_eq⟩
    rw [he]
    have hc := hcount s(w t1, w (finRotate (2 * m) t1))
    unfold edgeCount at hc
    rcases hc with h0 | h2
    · exfalso
      have h0' := Finset.card_eq_zero.1 h0
      have : t1 ∈ (Finset.univ.filter fun t =>
          s(w t, w (finRotate (2 * m) t)) = s(w t1, w (finRotate (2 * m) t1))) := by simp
      rw [h0'] at this
      exact Finset.notMem_empty _ this
    · exact h2
  have hinl : ∀ j ∈ J, ∃ p, j = Sum.inl p := by
    intro j hj
    obtain ⟨t1, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨p, hp⟩ := entryIdx_of_ne (hloop t1)
    exact ⟨p, hp⟩
  have hprod : ∀ ω, ∏ t, W.entry (w t) (w (finRotate (2 * m) t)) ω =
      ∏ j ∈ J, W.entryVar j ω ^ 2 := fun ω => by
    simp_rw [W.entry_eq_entryVar]
    refine (Finset.prod_comp (s := Finset.univ) (fun j => W.entryVar j ω) idx).trans ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hfib j hj]
  unfold WignerEntries.wordWeight
  simp_rw [hprod, ← Finset.prod_coe_sort J]
  have hind : ProbabilityTheory.iIndepFun (fun j : J => W.entryVar (j : EntryIndex)) μ :=
    W.indep.precomp Subtype.val_injective
  rw [hind.integral_fun_prod_comp (f := fun _ x => x ^ 2) (fun j => W.aemeasurable_entryVar _)
    (fun _ => (continuous_pow 2).aestronglyMeasurable)]
  refine Finset.prod_eq_one fun j _ => ?_
  obtain ⟨⟨⟨a, b⟩, hab⟩, hp⟩ := hinl j j.2
  rw [hp]
  exact W.integral_Z_sq hab

end Lightlike.RandomGeometry.Wigner
