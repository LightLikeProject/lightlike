import Lightlike.HarmonicAnalysis.PeterWeylReal

/-!
# Check: no matrix coefficient of the real line is square-integrable

`PeterWeylReal` shows that no whole row `j ↦ ρ(x)_{ij}` of a finite-dimensional unitary matrix representation
of the additive group `ℝ` is square-integrable (`real_not_forall_memLp_two`), nor are the characters
`x ↦ e^{itx}` (`real_character_not_memLp_two`). This file shows the stronger statement that no single nonzero
coefficient `x ↦ ρ(x)_{ij}` is in `L²(ℝ)`:

* `real_matrixCoeff_not_memLp_two`: for every unitary matrix representation `ρ` of `ℝ` and all `i`, `j` with
  `ρ(x)_{ij} ≠ 0` for some `x`, the function `x ↦ ρ(x)_{ij}` is not in `L²(ℝ)`;
* `real_unitaryChar_not_memLp_two`: a unitary character `x ↦ χ(x)` of `ℝ` is not in `L²(ℝ)`.

The proof is elementary. Write `v(x)_k = ρ(x)_{kj}` for the `j`-th column. For a unitary `ρ` one has
`∑_k |v(x)_k − v(y)_k|² = 2 − 2 Re ρ(y − x)_{jj}`, and for every `x` (Cauchy–Schwarz with the unit row `i`
of `ρ(x)`)
`|ρ(x + p)_{ij} − ρ(x)_{ij}|² ≤ ∑_k |ρ(p)_{kj} − δ_{kj}|² = 2 − 2 Re ρ(p)_{jj}`.
The sequence `n ↦ v(n)` lies in a compact ball, so it has a Cauchy subsequence;
hence `Re ρ(p)_{jj}` is arbitrarily close to `1` for infinitely many integers `p`. A coefficient of
modulus at least `c` somewhere is then of modulus at least `c/4` on infinitely many pairwise disjoint
translates of a fixed interval, so `∫ |ρ_{ij}|² = ∞`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer (1985), Chapter III.
-/

open MeasureTheory Matrix

namespace Lightlike.HarmonicAnalysis

noncomputable section

namespace UnitaryMatrixRep

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The adjoint of a unitary matrix `ρ(g)` is `ρ(g⁻¹)`. -/
lemma conjTranspose_mat (ρ : UnitaryMatrixRep G ι) (g : G) : (ρ.mat g)ᴴ = ρ.mat g⁻¹ := by
  calc (ρ.mat g)ᴴ = (ρ.mat g)ᴴ * ρ.mat (g * g⁻¹) := by
        rw [mul_inv_cancel, mat_one, Matrix.mul_one]
    _ = ρ.mat g⁻¹ := by
        rw [mat_mul, ← Matrix.mul_assoc, star_mat_mul_mat, Matrix.one_mul]

/-- The inner product of two columns `j` of `ρ(a)` and `ρ(b)` is the entry `(j, j)` of `ρ(a⁻¹ b)`. -/
lemma sum_conj_mul_column (ρ : UnitaryMatrixRep G ι) (a b : G) (j : ι) :
    ∑ k, starRingEnd ℂ (ρ.mat a k j) * ρ.mat b k j = ρ.mat (a⁻¹ * b) j j := by
  rw [mat_mul, ← conjTranspose_mat, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply]
  rfl

/-- The columns of a unitary matrix have norm one. -/
lemma sum_norm_sq_column (ρ : UnitaryMatrixRep G ι) (g : G) (j : ι) :
    ∑ k, ‖ρ.mat g k j‖ ^ 2 = 1 := by
  have h := sum_conj_mul_column ρ g g j
  rw [inv_mul_cancel, mat_one, Matrix.one_apply_eq] at h
  have h2 : ((∑ k, ‖ρ.mat g k j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.conj_mul']
  exact_mod_cast h2

/-- Every entry of a unitary matrix has norm at most one. -/
lemma norm_mat_le_one (ρ : UnitaryMatrixRep G ι) (g : G) (k j : ι) : ‖ρ.mat g k j‖ ≤ 1 := by
  have h1 : ‖ρ.mat g k j‖ ^ 2 ≤ ∑ k', ‖ρ.mat g k' j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' => ‖ρ.mat g k' j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [sum_norm_sq_column] at h1
  nlinarith [norm_nonneg (ρ.mat g k j)]

/-- The squared distance of two columns of a unitary representation: for the `j`-th columns of `ρ(a)` and
`ρ(b)`, `∑_k |ρ(a)_{kj} − ρ(b)_{kj}|² = 2 − 2 Re ρ(a⁻¹ b)_{jj}`. -/
lemma sum_norm_sq_column_sub (ρ : UnitaryMatrixRep G ι) (a b : G) (j : ι) :
    ∑ k, ‖ρ.mat a k j - ρ.mat b k j‖ ^ 2 = 2 - 2 * (ρ.mat (a⁻¹ * b) j j).re := by
  have h1 : ∀ k, ‖ρ.mat a k j - ρ.mat b k j‖ ^ 2 =
      ‖ρ.mat a k j‖ ^ 2 - 2 * (starRingEnd ℂ (ρ.mat a k j) * ρ.mat b k j).re + ‖ρ.mat b k j‖ ^ 2 := by
    intro k
    rw [norm_sub_sq_real, Complex.inner]
    rw [mul_comm (ρ.mat b k j)]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_norm_sq_column, sum_norm_sq_column, ← Complex.re_sum,
    sum_conj_mul_column]
  ring

/-- Cauchy–Schwarz estimate: translating by `h` changes the `(i, j)` entry by at most the distance of the
`j`-th columns of `ρ(h)` and `ρ(1)`, `|ρ(gh)_{ij} − ρ(g)_{ij}|² ≤ 2 − 2 Re ρ(h)_{jj}`. -/
lemma norm_sq_mat_mul_sub_le (ρ : UnitaryMatrixRep G ι) (g h : G) (i j : ι) :
    ‖ρ.mat (g * h) i j - ρ.mat g i j‖ ^ 2 ≤ 2 - 2 * (ρ.mat h j j).re := by
  have e : ρ.mat (g * h) i j - ρ.mat g i j =
      ∑ k, ρ.mat g i k * (ρ.mat h k j - ρ.mat 1 k j) := by
    have e1 : ρ.mat (g * h) i j = ∑ k, ρ.mat g i k * ρ.mat h k j := by
      rw [mat_mul, Matrix.mul_apply]
    have e2 : ρ.mat g i j = ∑ k, ρ.mat g i k * ρ.mat 1 k j := by
      rw [← Matrix.mul_apply, ← mat_mul, mul_one]
    rw [e1]
    conv_lhs => rw [e2]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcs : (∑ k, ‖ρ.mat g i k‖ * ‖ρ.mat h k j - ρ.mat 1 k j‖) ^ 2 ≤
      (∑ k, ‖ρ.mat g i k‖ ^ 2) * ∑ k, ‖ρ.mat h k j - ρ.mat 1 k j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [sum_norm_sq_row] at hcs
  have hb : ∑ k, ‖ρ.mat h k j - ρ.mat 1 k j‖ ^ 2 = 2 - 2 * (ρ.mat h j j).re := by
    have := sum_norm_sq_column_sub ρ 1 h j
    rw [inv_one, one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
  rw [hb, one_mul] at hcs
  have hn : ‖ρ.mat (g * h) i j - ρ.mat g i j‖ ≤
      ∑ k, ‖ρ.mat g i k‖ * ‖ρ.mat h k j - ρ.mat 1 k j‖ := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => norm_mul _ _
  calc ‖ρ.mat (g * h) i j - ρ.mat g i j‖ ^ 2
      ≤ (∑ k, ‖ρ.mat g i k‖ * ‖ρ.mat h k j - ρ.mat 1 k j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 - 2 * (ρ.mat h j j).re := hcs

/-- **Recurrence.** For every `g` and `ε > 0`, the set of exponents `n` with `2 − 2 Re ρ(gⁿ)_{jj} < ε` is
infinite: the columns `j` of `ρ(gⁿ)` lie in a compact ball, so a subsequence is Cauchy, and
`∑_k |ρ(g^a)_{kj} − ρ(g^b)_{kj}|² = 2 − 2 Re ρ(g^{b − a})_{jj}`. -/
lemma infinite_pow_near_one (ρ : UnitaryMatrixRep G ι) (g : G) (j : ι) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | 2 - 2 * (ρ.mat (g ^ n) j j).re < ε}.Infinite := by
  set v : ℕ → (ι → ℂ) := fun n k => ρ.mat (g ^ n) k j with hv
  have hb : ∀ n, v n ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun k => norm_mat_le_one ρ _ k j
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
  set ε' : ℝ := Real.sqrt (ε / (Fintype.card ι + 1)) with hε'def
  have hε' : 0 < ε' := Real.sqrt_pos.2 (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε' hε'
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  set n : ℕ := max N0 (m + φ N0 + 1) with hn
  have hnN0 : N0 ≤ n := le_max_left _ _
  have hnm : m + φ N0 + 1 ≤ n := le_max_right _ _
  have hle : φ N0 ≤ φ n := hφ.monotone hnN0
  have hge : n ≤ φ n := hφ.id_le n
  refine ⟨φ n - φ N0, ?_, by omega⟩
  have hpow : g ^ φ n = g ^ φ N0 * g ^ (φ n - φ N0) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hq : (g ^ φ N0)⁻¹ * g ^ φ n = g ^ (φ n - φ N0) := by
    rw [hpow, inv_mul_cancel_left]
  have hsum := sum_norm_sq_column_sub ρ (g ^ φ N0) (g ^ φ n) j
  rw [hq] at hsum
  have hd : dist ((v ∘ φ) n) ((v ∘ φ) N0) < ε' := hN0 n hnN0
  rw [dist_pi_lt_iff hε'] at hd
  have hk : ∀ k, ‖ρ.mat (g ^ φ N0) k j - ρ.mat (g ^ φ n) k j‖ ^ 2 ≤ ε' ^ 2 := by
    intro k
    have h1 := hd k
    rw [Complex.dist_eq] at h1
    have h2 : ‖ρ.mat (g ^ φ N0) k j - ρ.mat (g ^ φ n) k j‖ < ε' := by
      rw [norm_sub_rev]
      exact h1
    exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2
  have hcard : ∑ k, ‖ρ.mat (g ^ φ N0) k j - ρ.mat (g ^ φ n) k j‖ ^ 2 ≤ Fintype.card ι * ε' ^ 2 := by
    calc _ ≤ ∑ _k : ι, ε' ^ 2 := Finset.sum_le_sum fun k _ => hk k
      _ = Fintype.card ι * ε' ^ 2 := by simp
  have hε2 : ε' ^ 2 = ε / (Fintype.card ι + 1) := Real.sq_sqrt (by positivity)
  rw [hsum, hε2] at hcard
  have hpos : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hlt : (Fintype.card ι : ℝ) * (ε / (Fintype.card ι + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    nlinarith
  show 2 - 2 * (ρ.mat (g ^ (φ n - φ N0)) j j).re < ε
  linarith

end UnitaryMatrixRep

/-- The power `(ofAdd 1)^p` of `1 ∈ ℝ` in the multiplicative group is `ofAdd p`. -/
lemma ofAdd_one_pow_nat (p : ℕ) :
    (Multiplicative.ofAdd (1 : ℝ)) ^ p = Multiplicative.ofAdd (p : ℝ) := by
  rw [← ofAdd_nsmul]
  simp

/-- For a unitary representation of `ℝ`, the integer translates `p` with `2 − 2 Re ρ(p)_{jj} < ε` are
infinitely many. -/
lemma real_infinite_nat_near_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : UnitaryMatrixRep (Multiplicative ℝ) ι) (j : ι) {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ | 2 - 2 * (ρ.mat (Multiplicative.ofAdd (p : ℝ)) j j).re < ε}.Infinite := by
  have h := ρ.infinite_pow_near_one (Multiplicative.ofAdd (1 : ℝ)) j hε
  simpa only [ofAdd_one_pow_nat] using h

/-- Translating a matrix coefficient of `ℝ` by `p` changes it by at most `√(2 − 2 Re ρ(p)_{jj})`,
uniformly in the point. -/
lemma real_norm_sq_coeff_translate_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : UnitaryMatrixRep (Multiplicative ℝ) ι) (i j : ι) (x p : ℝ) :
    ‖ρ.mat (Multiplicative.ofAdd (x + p)) i j - ρ.mat (Multiplicative.ofAdd x) i j‖ ^ 2 ≤
      2 - 2 * (ρ.mat (Multiplicative.ofAdd p) j j).re := by
  have := ρ.norm_sq_mat_mul_sub_le (Multiplicative.ofAdd x) (Multiplicative.ofAdd p) i j
  rwa [← ofAdd_add] at this


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Check: `ℝ` has no square-integrable matrix coefficient.** If a coefficient `x ↦ ρ(x)_{ij}` of a
finite-dimensional unitary matrix representation of `ℝ` is not identically zero, it is not in `L²(ℝ)`. -/
theorem real_matrixCoeff_not_memLp_two (ρ : UnitaryMatrixRep (Multiplicative ℝ) ι) (i j : ι)
    (h : ∃ x : ℝ, ρ.mat (Multiplicative.ofAdd x) i j ≠ 0) :
    ¬ MemLp (fun x : ℝ => ρ.mat (Multiplicative.ofAdd x) i j) 2 (volume : Measure ℝ) := by
  intro hL
  obtain ⟨x₀, hx₀⟩ := h
  set f : ℝ → ℂ := fun x => ρ.mat (Multiplicative.ofAdd x) i j with hf
  have hcont : Continuous f := (ρ.continuous_mat_apply i j).comp continuous_ofAdd
  have hc : 0 < ‖f x₀‖ := norm_pos_iff.2 hx₀
  set c : ℝ := ‖f x₀‖ with hcdef
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (c / 2) (by positivity)
  set δ : ℝ := min δ₀ (1 / 2) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ one_half_pos
  have hδle : 2 * δ ≤ 1 := by
    have := min_le_right δ₀ (1 / 2)
    linarith
  -- a lower bound on a small interval around `x₀`
  have hlow : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), c / 2 ≤ ‖f x‖ := by
    intro x hx
    have hd : dist x x₀ < δ₀ := by
      have := min_le_left δ₀ (1 / 2)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h2 := hδ hd
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (f x₀) (f x)
    rw [norm_sub_rev] at h3
    linarith
  -- recurrence
  have hε : 0 < (c / 4) ^ 2 := by positivity
  have hinf := real_infinite_nat_near_one ρ j hε
  -- on the translate `I + p`, `p` recurrent, the coefficient has norm at least `c / 4`
  have hbig : ∀ p ∈ {p : ℕ | 2 - 2 * (ρ.mat (Multiplicative.ofAdd (p : ℝ)) j j).re < (c / 4) ^ 2},
      ∀ y ∈ Set.Ioo (x₀ - δ + p) (x₀ + δ + p), (c / 4) ^ 2 ≤ ‖f y‖ ^ 2 := by
    intro p hp y hy
    have hx : y - p ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := real_norm_sq_coeff_translate_le ρ i j (y - p) p
    rw [sub_add_cancel] at h1
    have h2 : ‖f y - f (y - p)‖ ^ 2 < (c / 4) ^ 2 := lt_of_le_of_lt h1 hp
    have h3 : ‖f y - f (y - p)‖ < c / 4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    have h4 := hlow _ hx
    have h5 := norm_sub_norm_le (f (y - p)) (f y)
    rw [norm_sub_rev] at h5
    have h6 : c / 4 ≤ ‖f y‖ := by linarith
    exact pow_le_pow_left₀ (by positivity) h6 2
  -- the integral of `|f|²` over `ℝ` dominates `N` times a positive constant, for every `N`
  have hint : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume := by
    have h2 : MemLp f ((2 : ℕ) : ENNReal) volume := by simpa using hL
    exact h2.integrable_norm_pow (by norm_num)
  have hkey : ∀ N : ℕ, (N : ℝ) * ((c / 4) ^ 2 * (2 * δ)) ≤ ∫ x, ‖f x‖ ^ 2 := by
    intro N
    obtain ⟨T, hT, hTcard⟩ := hinf.exists_subset_card_eq N
    set S : ℕ → Set ℝ := fun p => Set.Ioo (x₀ - δ + p) (x₀ + δ + p) with hS
    have hmeas : ∀ p ∈ T, MeasurableSet (S p) := fun p _ => measurableSet_Ioo
    have hdisj : Set.Pairwise (↑T : Set ℕ) (Function.onFun Disjoint S) := by
      intro p _ q _ hpq
      rw [Function.onFun, Set.disjoint_left]
      intro y hyp hyq
      rcases lt_or_gt_of_ne hpq with hlt | hlt
      · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hlt
        linarith [hyp.2, hyq.1]
      · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
        linarith [hyp.1, hyq.2]
    have hI : ∀ p ∈ T, IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) (S p) volume :=
      fun p _ => hint.integrableOn
    have hbound : ∀ p ∈ T, (c / 4) ^ 2 * (2 * δ) ≤ ∫ x in S p, ‖f x‖ ^ 2 := by
      intro p hpT
      have := setIntegral_ge_of_const_le_real (μ := volume) (hmeas p hpT)
        (by rw [hS]; simp : volume (S p) ≠ ⊤) (fun y hy => hbig p (hT hpT) y hy) (hI p hpT)
      have hvol : volume.real (S p) = 2 * δ := by
        rw [hS]
        simp only [Measure.real, Real.volume_Ioo]
        rw [ENNReal.toReal_ofReal (by linarith)]
        ring
      rwa [hvol] at this
    calc (N : ℝ) * ((c / 4) ^ 2 * (2 * δ)) = ∑ _p ∈ T, (c / 4) ^ 2 * (2 * δ) := by
          rw [Finset.sum_const, hTcard, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, ∫ x in S p, ‖f x‖ ^ 2 := Finset.sum_le_sum hbound
      _ = ∫ x in ⋃ p ∈ T, S p, ‖f x‖ ^ 2 := (integral_biUnion_finset T hmeas hdisj hI).symm
      _ ≤ ∫ x, ‖f x‖ ^ 2 := setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, ‖f x‖ ^ 2) / ((c / 4) ^ 2 * (2 * δ)))
  have hpos : 0 < (c / 4) ^ 2 * (2 * δ) := by positivity
  have := hkey N
  rw [div_lt_iff₀ hpos] at hN
  linarith

/-- **Check: a unitary character of `ℝ` is not square-integrable.** For every continuous homomorphism
`χ : ℝ → U(1)`, the function `x ↦ χ(x)` is not in `L²(ℝ)`; it has constant modulus one. -/
theorem real_unitaryChar_not_memLp_two (χ : Multiplicative ℝ →* Circle) (hχ : Continuous χ) :
    ¬ MemLp (fun x : ℝ => ((χ (Multiplicative.ofAdd x) : Circle) : ℂ)) 2 (volume : Measure ℝ) := by
  refine real_matrixCoeff_not_memLp_two (UnitaryMatrixRep.ofCircleHom χ hχ) () () ⟨0, ?_⟩
  simp [UnitaryMatrixRep.ofCircleHom_mat]

end

end Lightlike.HarmonicAnalysis
