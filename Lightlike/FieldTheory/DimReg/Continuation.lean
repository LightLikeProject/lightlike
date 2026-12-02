import Lightlike.FieldTheory.DimReg.OneLoop

/-!
# The master formula continued to complex dimension

The right side of the master integral, as a function of the dimension, is
`F(D) = π^{D/2} Γ(ν - D/2)/Γ(ν) · a^{D/2 - ν}`, `D ∈ ℂ`, `a = M - |q|² > 0` (`dimRegMaster`). It is meromorphic on `ℂ`
(`meromorphic_dimRegMaster`), equal to the integral at the integer dimensions `0 < d < 2ν`
(`integral_oneLoop_eq_dimRegMaster`), with a simple pole, of order `-1`, at every `D = 2ν + 2j`, `j ∈ ℕ`
(`meromorphicOrderAt_dimRegMaster`), and analytic at every other point (`analyticAt_dimRegMaster`): its poles are
exactly the points `2ν + 2j`, all simple. At a pole the analytic part
`-2 π^{D/2} a^{D/2-ν}/Γ(ν) · Γ(ν - D/2 + j + 1)/∏_{i<j}(ν - D/2 + i)` is nonzero; it comes from
`Γ(s + n + 1) = Γ(s) s (s + 1) ⋯ (s + n)` (`Gamma_add_succ_eq_mul_prod`).

This is dimensional regularisation in the form of Weinzierl, arXiv:hep-ph/0604068, §2.4.5: the result in integer
dimension continued through the Gamma function, not an axiomatic `D`-dimensional integral; the comparison with the
cited section is pending.
-/

open Real MeasureTheory Set

namespace Lightlike.FieldTheory.DimReg

/-- **The master formula as a function of the dimension** `D ∈ ℂ`:
`F(D) = π^{D/2} Γ(ν - D/2)/Γ(ν) · a^{D/2 - ν}` (complex powers of the positive reals `π`, `a`). -/
noncomputable def dimRegMaster (ν a : ℝ) (D : ℂ) : ℂ :=
  (π : ℂ) ^ (D / 2) * Complex.Gamma (ν - D / 2) / Complex.Gamma ν * (a : ℂ) ^ (D / 2 - ν)

/-- The entire prefactor `π^{D/2} a^{D/2 - ν}/Γ(ν)` of the master formula. -/
noncomputable def dimRegPref (ν a : ℝ) (D : ℂ) : ℂ :=
  (π : ℂ) ^ (D / 2) * (a : ℂ) ^ (D / 2 - ν) / Complex.Gamma ν

variable {ν a : ℝ}

lemma dimRegMaster_eq (D : ℂ) : dimRegMaster ν a D = dimRegPref ν a D * Complex.Gamma (ν - D / 2) := by
  unfold dimRegMaster dimRegPref; ring

lemma differentiable_dimRegPref (ha : 0 < a) : Differentiable ℂ (dimRegPref ν a) := by
  intro D
  unfold dimRegPref
  refine DifferentiableAt.div_const (DifferentiableAt.mul ?_ ?_) _
  · exact (differentiableAt_id.div_const _).const_cpow (Or.inl (by exact_mod_cast pi_pos.ne'))
  · exact ((differentiableAt_id.div_const _).sub_const _).const_cpow (Or.inl (by exact_mod_cast ha.ne'))

lemma dimRegPref_ne_zero (hν : 0 < ν) (ha : 0 < a) (D : ℂ) : dimRegPref ν a D ≠ 0 := by
  unfold dimRegPref
  refine div_ne_zero (mul_ne_zero ?_ ?_) (Complex.Gamma_ne_zero_of_re_pos (by simpa using hν))
  · rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => pi_pos.ne' (by exact_mod_cast h.1)
  · rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => ha.ne' (by exact_mod_cast h.1)

lemma meromorphicAt_Gamma_affine (D : ℂ) : MeromorphicAt (fun D : ℂ => Complex.Gamma (ν - D / 2)) D :=
  (Meromorphic.Gamma _).comp_analyticAt (g := fun D : ℂ => (ν : ℂ) - D / 2) (by fun_prop)

/-- **The master formula is meromorphic in the dimension** (m2, i). -/
theorem meromorphic_dimRegMaster (ha : 0 < a) : Meromorphic (dimRegMaster ν a) := fun D => by
  rw [show dimRegMaster ν a = fun D => dimRegPref ν a D * Complex.Gamma (ν - D / 2) from
    funext dimRegMaster_eq]
  exact ((differentiable_dimRegPref ha).analyticAt D).meromorphicAt.mul (meromorphicAt_Gamma_affine D)

/-- At the integer dimensions of the master integral the continuation is its value (m2, ii). -/
theorem dimRegMaster_natCast (ha : 0 < a) (d : ℕ) :
    dimRegMaster ν a d = ((π ^ ((d : ℝ) / 2) * Gamma (ν - d / 2) / Gamma ν * a ^ ((d : ℝ) / 2 - ν) : ℝ) : ℂ) := by
  unfold dimRegMaster
  have h1 : (π : ℂ) ^ ((d : ℂ) / 2) = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow pi_pos.le]; push_cast; rfl
  have h2 : (a : ℂ) ^ ((d : ℂ) / 2 - ν) = ((a ^ ((d : ℝ) / 2 - ν) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ha.le]; push_cast; rfl
  have h3 : Complex.Gamma ((ν : ℂ) - (d : ℂ) / 2) = ((Gamma (ν - d / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2, h3, Complex.Gamma_ofReal]
  push_cast; ring

/-- **The master integral equals the continuation at its integer dimensions**: for `0 < d < 2ν` and `M > |q|²`,
`∫ dᵈk (k² + 2k·q + M)^{-ν} = F(d)` with `a = M - |q|²`. -/
theorem integral_oneLoop_eq_dimRegMaster {d : ℕ} {M : ℝ} (hd0 : 0 < d) (hd : (d : ℝ) < 2 * ν)
    (q : EuclideanSpace ℝ (Fin d)) (hM : ‖q‖ ^ 2 < M) :
    ((∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2 + 2 * inner ℝ k q + M) ^ (-ν) : ℝ) : ℂ) =
      dimRegMaster ν (M - ‖q‖ ^ 2) d := by
  rw [(integral_oneLoop hd0 hd q hM).2, dimRegMaster_natCast (by linarith)]

/-- `Γ(s + n + 1) = Γ(s) · s (s + 1) ⋯ (s + n)` away from the poles. -/
lemma Gamma_add_succ_eq_mul_prod (s : ℂ) (n : ℕ) (hs : ∀ i ≤ n, s + i ≠ 0) :
    Complex.Gamma (s + (n + 1)) = Complex.Gamma s * ∏ i ∈ Finset.range (n + 1), (s + i) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.prod_singleton, add_zero]
    rw [Complex.Gamma_add_one s (by simpa using hs 0 le_rfl)]; ring
  | succ n ih =>
    have h1 := ih (fun i hi => hs i (by omega))
    have h2 : s + ((n : ℂ) + 1) ≠ 0 := by have := hs (n + 1) le_rfl; push_cast at this; exact this
    rw [Finset.prod_range_succ, ← mul_assoc, ← h1,
      show s + (((n + 1 : ℕ) : ℂ) + 1) = (s + ((n : ℂ) + 1)) + 1 by push_cast; ring, Complex.Gamma_add_one _ h2]
    push_cast; ring

/-- **The poles at `D = 2ν + 2j` are simple** (m2, iii): the order of the master formula there is `-1`, with the
nonvanishing analytic part `-2 · π^{D/2} a^{D/2-ν}/Γ(ν) · Γ(ν - D/2 + j + 1)/∏_{i<j}(ν - D/2 + i)`. -/
theorem meromorphicOrderAt_dimRegMaster (hν : 0 < ν) (ha : 0 < a) (j : ℕ) :
    meromorphicOrderAt (dimRegMaster ν a) (2 * ν + 2 * j) = -1 := by
  set D₀ : ℂ := 2 * ν + 2 * j
  show meromorphicOrderAt (dimRegMaster ν a) D₀ = ((-1 : ℤ) : WithTop ℤ)
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_dimRegMaster ha D₀)]
  set g : ℂ → ℂ := fun D => -2 * dimRegPref ν a D * Complex.Gamma (ν - D / 2 + (j + 1)) /
    ∏ i ∈ Finset.range j, ((ν : ℂ) - D / 2 + i)
  have hval : (ν : ℂ) - D₀ / 2 + (j + 1) = 1 := by simp only [D₀]; ring
  have hprod : ∏ i ∈ Finset.range j, ((ν : ℂ) - D₀ / 2 + i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [D₀]
    rw [show (ν : ℂ) - (2 * ν + 2 * j) / 2 + i = ((i : ℤ) - j : ℤ) by push_cast; ring]
    exact_mod_cast (show (i : ℤ) - j ≠ 0 by omega)
  have hGa : AnalyticAt ℂ (fun D : ℂ => Complex.Gamma (ν - D / 2 + (j + 1))) D₀ := by
    refine MeromorphicAt.analyticAt ((Meromorphic.Gamma _).comp_analyticAt
      (g := fun D : ℂ => (ν : ℂ) - D / 2 + (j + 1)) (by fun_prop)) ?_
    refine ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)
    simp only [hval]
    exact (Complex.differentiableAt_Gamma 1 fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  refine ⟨g, ?_, ?_, ?_⟩
  · exact ((analyticAt_const.mul ((differentiable_dimRegPref ha).analyticAt D₀)).mul hGa).div
      (Finset.analyticAt_fun_prod _ fun i _ => by fun_prop) hprod
  · simp only [g, hval, Complex.Gamma_one, mul_one]
    exact div_ne_zero (mul_ne_zero (by norm_num) (dimRegPref_ne_zero hν ha D₀)) hprod
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds D₀ one_pos] with D hD hne
    rw [Metric.mem_ball, dist_eq_norm] at hD
    have hne' : D - D₀ ≠ 0 := sub_ne_zero.mpr hne
    set s : ℂ := ν - D / 2
    have hsj : s + j = -(D - D₀) / 2 := by simp only [s, D₀]; ring
    have hs : ∀ i ≤ j, s + i ≠ 0 := by
      intro i hi h
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hne' (by linear_combination 2 * hsj - 2 * h)
      · obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (i : ℤ) - j := ⟨_, rfl⟩
        have e : D - D₀ = 2 * (z : ℂ) := by rw [hz]; push_cast; linear_combination 2 * hsj - 2 * h
        have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (z := z) (by omega)
        rw [e, norm_mul, Complex.norm_intCast, Complex.norm_two] at hD
        linarith
    have hP : ∏ i ∈ Finset.range j, (s + i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hs i (Finset.mem_range.mp hi).le
    simp only [g, dimRegMaster_eq]
    rw [show (ν : ℂ) - D / 2 + (j + 1) = s + (j + 1) from rfl, Gamma_add_succ_eq_mul_prod s j hs,
      Finset.prod_range_succ, zpow_neg_one, smul_eq_mul, hsj]
    simp only [s] at hP ⊢
    generalize ∏ x ∈ Finset.range j, ((ν : ℂ) - D / 2 + x) = P at hP ⊢
    field_simp

/-- **There are no other poles** (m2, iv): away from `D = 2ν + 2j` the master formula is analytic. -/
theorem analyticAt_dimRegMaster (ha : 0 < a) {D : ℂ} (hD : ∀ j : ℕ, D ≠ 2 * ν + 2 * j) :
    AnalyticAt ℂ (dimRegMaster ν a) D := by
  refine (meromorphic_dimRegMaster ha D).analyticAt ?_
  rw [show dimRegMaster ν a = fun D => dimRegPref ν a D * Complex.Gamma (ν - D / 2) from
    funext dimRegMaster_eq]
  refine ((differentiable_dimRegPref ha) D).continuousAt.mul ?_
  refine ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)
  refine (Complex.differentiableAt_Gamma _ fun m h => hD m ?_).continuousAt
  linear_combination (-2 : ℂ) * h

end Lightlike.FieldTheory.DimReg
