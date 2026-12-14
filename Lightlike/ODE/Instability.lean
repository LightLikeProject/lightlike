import Lightlike.ODE.Linearization

/-!
# Linearized instability

For `ẋ = f(x)` with `f : ℝⁿ → ℝⁿ` of class C¹ and `f x₀ = 0`, if some eigenvalue of `Df(x₀)` has positive real part,
then `x₀` is not Lyapunov stable (`not_isLyapunovStable_of_re_pos`; Berglund, *Geometrical Theory of Dynamical
Systems*, arXiv:math/0111177, Corollary 2.2.11). Nothing is assumed about the other eigenvalues: they may have real
part zero (imaginary eigenvalues) or positive real part; `x₀` need not be hyperbolic.

The proof is a cone argument on the time-`T` map. Over `ℂ`, the generalized eigenspaces of `B = Df(x₀)` split
`ℂⁿ = E₊ ⊕ E₋` at a gap `σ₋ < σ₊` of the real parts (`exists_spectral_split`): `σ₊ = max Re μ > 0` and `σ₋` is the
largest real part below it, floored at `0` (`exists_spectral_gap`; `E₋ = 0` when every eigenvalue has real part `σ₊`).
With `a = σ₋ + (σ₊ − σ₋)/3 < b = σ₊ − (σ₊ − σ₋)/3`, `e^{tB}` grows at least like `e^{b t}` on `E₊` and at most like
`e^{a t}` on `E₋`. The constants are chosen in this order: `a < b`, then the projection constant `C`, then the
window `T` with `e^{bT}/C ≥ 3 + 2 C e^{aT}`, then `ε` with `2 (1 + C) ε Φ ≤ 1` (`Φ` the factor of the comparison with
the linear flow, `norm_sub_exp_le`), then the radius `ρ` where `f` is its linear part up to `ε ‖x − x₀‖`, and `r`
with `r e^{(‖D‖+1)T} = ρ/2`. While the orbit stays within `r`, the cone `‖(1 − P₊) Y‖ ≤ ‖P₊ Y‖` is kept by the
time-`T` map and `‖P₊ Y‖` at least doubles (`cone_step`), which a Lyapunov-stable equilibrium does not allow for a
starting point in `E₊` (`exists_real_seed`).
-/

open Set Filter Topology Metric Module
open scoped Nat

namespace Lightlike.ODE

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
/-- A map commuting with `B` commutes with the projections onto the generalized eigenspaces of `B`. -/
lemma proj_apply_comm {ι : Type} [Fintype ι] {B : F →L[ℂ] F} {μ : ι → ℂ} {P : ι → F →L[ℂ] F}
    (hsum : ∀ y, y = ∑ i, P i y)
    (hker : ∀ i y, ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) (P i y) = 0)
    (hself : ∀ i x, ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 → P i x = x)
    (hzero : ∀ i j x, j ≠ i → ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 → P j x = 0)
    {N : F →L[ℂ] F} (hN : Commute N B) (i : ι) (y : F) : P i (N y) = N (P i y) := by
  have hk : ∀ j z, ((B - μ j • (1 : F →L[ℂ] F)) ^ finrank ℂ F) z = 0 →
      ((B - μ j • (1 : F →L[ℂ] F)) ^ finrank ℂ F) (N z) = 0 := by
    intro j z hz
    have hc : Commute N ((B - μ j • (1 : F →L[ℂ] F)) ^ finrank ℂ F) :=
      (hN.sub_right ((Commute.one_right N).smul_right (μ j))).pow_right _
    show (((B - μ j • (1 : F →L[ℂ] F)) ^ finrank ℂ F) * N) z = 0
    rw [← hc.eq]
    show N (((B - μ j • (1 : F →L[ℂ] F)) ^ finrank ℂ F) z) = 0
    rw [hz, map_zero]
  conv_lhs => rw [hsum y]
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · exact hself i _ (hk i _ (hker i y))
  · intro j _ hji
    exact hzero j i _ (Ne.symm hji) (hk j _ (hker j y))
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The exponential on a generalized eigenspace, uniformly.** If `Re μ < β`, there is `C` with
`‖e^{tB} x‖ ≤ C e^{β t} ‖x‖` for all `t ≥ 0` and all `x` with `(B − μ)^d x = 0`, `d = dim F`. -/
lemma exists_norm_exp_smul_apply_le (B : F →L[ℂ] F) (μ : ℂ) {β : ℝ} (hβ : μ.re < β) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, ((B - μ • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 →
      ‖NormedSpace.exp (t • B) x‖ ≤ C * Real.exp (β * t) * ‖x‖ := by
  set N := B - μ • (1 : F →L[ℂ] F)
  set ε := β - μ.re
  have hε : 0 < ε := sub_pos.2 hβ
  set C₀ := ∑ j ∈ Finset.range (finrank ℂ F), (‖N‖ / ε) ^ j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => pow_nonneg (div_nonneg (norm_nonneg _) hε.le) _
  refine ⟨C₀, hC₀, fun t ht x hx => ?_⟩
  refine (norm_exp_smul_apply_le_of_mem B μ hx t).trans ?_
  rw [abs_of_nonneg ht]
  have hpoly : ∑ j ∈ Finset.range (finrank ℂ F), (t * ‖N‖) ^ j / j ! ≤ C₀ * Real.exp (ε * t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => pow_div_factorial_le_exp ht (norm_nonneg _) hε j
  have hexp : Real.exp (t * μ.re) * Real.exp (ε * t) = Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; simp only [ε]; ring
  calc Real.exp (t * μ.re) * (∑ j ∈ Finset.range (finrank ℂ F), (t * ‖N‖) ^ j / j !) * ‖x‖
      ≤ Real.exp (t * μ.re) * (C₀ * Real.exp (ε * t)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le) (norm_nonneg _)
    _ = C₀ * Real.exp (β * t) * ‖x‖ := by rw [← hexp]; ring

/-- **Spectral split at a gap.** Let every eigenvalue of `B` have real part `≤ σ₋` or `≥ σ₊`, and `σ₋ < a`,
`b < σ₊`. Then there are a projection `P` (onto the sum `E₊` of the generalized eigenspaces with real part `≥ σ₊`)
and `C > 0` such that `‖P y‖ ≤ C ‖y‖`, `P` commutes with `e^{tB}`, `‖e^{tB} (y − P y)‖ ≤ C e^{a t} ‖y‖` and
`‖P y‖ ≤ C e^{−b t} ‖e^{tB} P y‖` for `t ≥ 0`, and `P w = w` for an eigenvector `w` of an eigenvalue with real part
`≥ σ₊`. If no eigenvalue has real part `≤ σ₋`, then `P = 1` and the bound on `y − P y` is that of `0`. -/
theorem exists_spectral_split (B : F →L[ℂ] F) {σm σp a b : ℝ} (ha : σm < a) (hb : b < σp)
    (hgap : ∀ ν, Module.End.HasEigenvalue (B : F →ₗ[ℂ] F) ν → ν.re ≤ σm ∨ σp ≤ ν.re) :
    ∃ (P : F →L[ℂ] F) (C : ℝ), 0 < C ∧ (∀ y, ‖P y‖ ≤ C * ‖y‖) ∧
      (∀ (t : ℝ) (y : F), P (NormedSpace.exp (t • B) y) = NormedSpace.exp (t • B) (P y)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ y, ‖NormedSpace.exp (t • B) (y - P y)‖ ≤ C * Real.exp (a * t) * ‖y‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ y, ‖P y‖ ≤ C * Real.exp (-b * t) * ‖NormedSpace.exp (t • B) (P y)‖) ∧
      (∀ (ν : ℂ) (w : F), σp ≤ ν.re → B w = ν • w → P w = w) := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _ : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ (F →L[ℂ] F)
  obtain ⟨ι, _, μ, P, K, hev, hsum, hker, hP, hall, hself, hzero⟩ := exists_genEigen_decomposition B
  set top : Finset ι := Finset.univ.filter fun i => σp ≤ (μ i).re
  set rest : Finset ι := Finset.univ.filter fun i => ¬ σp ≤ (μ i).re
  set Pp : F →L[ℂ] F := ∑ i ∈ top, P i
  have hPp : ∀ y, Pp y = ∑ i ∈ top, P i y := fun y => ContinuousLinearMap.sum_apply _ _ _
  have hsplit : ∀ y, ∑ i ∈ top, P i y + ∑ i ∈ rest, P i y = ∑ i, P i y := fun y =>
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hrest : ∀ y, y - Pp y = ∑ i ∈ rest, P i y := fun y => by
    rw [hPp, sub_eq_iff_eq_add', hsplit]; exact hsum y
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hP' : ∀ i y, ‖P i y‖ ≤ K' * ‖y‖ := fun i y =>
    (hP i y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- the projections commute with the exponentials and with each other
  have hcomm : ∀ t : ℝ, Commute (NormedSpace.exp (t • B)) B := fun t =>
    ((Commute.refl B).smul_left t).exp_left
  have hPexp : ∀ (t : ℝ) i y, P i (NormedSpace.exp (t • B) y) = NormedSpace.exp (t • B) (P i y) :=
    fun t i y => proj_apply_comm hsum hker hself hzero (hcomm t) i y
  have hPP : ∀ i j y, P i (P j y) = if i = j then P j y else 0 := by
    intro i j y
    split_ifs with h
    · subst h; exact hself i _ (hker i y)
    · exact hzero j i _ h (hker j y)
  have hPpPp : ∀ y, Pp (Pp y) = Pp y := by
    intro y
    calc Pp (Pp y) = ∑ i ∈ top, P i (∑ j ∈ top, P j y) := by rw [hPp, hPp]
      _ = ∑ i ∈ top, P i y := Finset.sum_congr rfl fun i hi => by
          rw [map_sum, Finset.sum_eq_single_of_mem i hi]
          · simp [hPP]
          · intro j _ hji; simp [hPP, Ne.symm hji]
      _ = Pp y := (hPp y).symm
  have hPpexp : ∀ (t : ℝ) y, Pp (NormedSpace.exp (t • B) y) = NormedSpace.exp (t • B) (Pp y) := by
    intro t y
    rw [hPp, hPp, map_sum]
    exact Finset.sum_congr rfl fun i _ => hPexp t i y
  -- the constants of the generalized eigenspaces
  have hup : ∀ i, ∃ C, 0 ≤ C ∧ ((μ i).re < a → ∀ t : ℝ, 0 ≤ t → ∀ x,
      ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 →
        ‖NormedSpace.exp (t • B) x‖ ≤ C * Real.exp (a * t) * ‖x‖) := by
    intro i
    by_cases h : (μ i).re < a
    · obtain ⟨C, hC, hbd⟩ := exists_norm_exp_smul_apply_le B (μ i) h
      exact ⟨C, hC, fun _ => hbd⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Cu hCu0 hCu using hup
  have hlo : ∀ i, ∃ C, 0 ≤ C ∧ (b < (μ i).re → ∀ t : ℝ, 0 ≤ t → ∀ x,
      ((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x = 0 →
        ‖NormedSpace.exp (t • (-B)) x‖ ≤ C * Real.exp (-b * t) * ‖x‖) := by
    intro i
    by_cases h : b < (μ i).re
    · obtain ⟨C, hC, hbd⟩ := exists_norm_exp_smul_apply_le (-B) (-μ i) (β := -b) (by rw [Complex.neg_re]; linarith)
      refine ⟨C, hC, fun _ t ht x hx => hbd t ht x ?_⟩
      -- the kernel of `(−B + μ)^d` is that of `(B − μ)^d`
      have e : -B - (-μ i) • (1 : F →L[ℂ] F) = -(B - μ i • (1 : F →L[ℂ] F)) := by rw [neg_smul]; abel
      rw [e, neg_pow]
      show ((-1) ^ finrank ℂ F : F →L[ℂ] F) (((B - μ i • (1 : F →L[ℂ] F)) ^ finrank ℂ F) x) = 0
      rw [hx, map_zero]
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Cl hCl0 hCl using hlo
  set S := (Fintype.card ι : ℝ) + ∑ i, Cu i + ∑ i, Cl i + 1
  have hSu : ∑ i, Cu i ≤ S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCl0 i
    simp only [S]; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hSl : ∑ i, Cl i ≤ S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCu0 i
    simp only [S]; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hSc : (Fintype.card ι : ℝ) ≤ S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCu0 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCl0 i
    simp only [S]; linarith
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hSc
  have hSpos : 0 < S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCu0 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hCl0 i
    simp only [S]; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  refine ⟨Pp, S * (K' + 1), mul_pos hSpos (by linarith), fun y => ?_, hPpexp, fun t ht y => ?_, fun t ht y => ?_,
    fun ν w hν hw => ?_⟩
  · -- `‖P y‖ ≤ C ‖y‖`
    calc ‖Pp y‖ = ‖∑ i ∈ top, P i y‖ := by rw [hPp]
      _ ≤ ∑ i ∈ top, ‖P i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ top, K' * ‖y‖ := Finset.sum_le_sum fun i _ => hP' i y
      _ = top.card * (K' * ‖y‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * ((K' + 1) * ‖y‖) := by
          refine mul_le_mul ((Nat.cast_le.2 (Finset.card_le_univ top)).trans hSc) ?_ (by positivity) hS0
          nlinarith [norm_nonneg y]
      _ = S * (K' + 1) * ‖y‖ := by ring
  · -- the bound on `E₋`
    have hre_a : ∀ i ∈ rest, (μ i).re < a := fun i hi => by
      have h1 : ¬ σp ≤ (μ i).re := (Finset.mem_filter.1 hi).2
      rcases hgap _ (hev i) with h | h
      · linarith
      · exact absurd h h1
    calc ‖NormedSpace.exp (t • B) (y - Pp y)‖ = ‖∑ i ∈ rest, NormedSpace.exp (t • B) (P i y)‖ := by
          rw [hrest, map_sum]
      _ ≤ ∑ i ∈ rest, ‖NormedSpace.exp (t • B) (P i y)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ rest, Cu i * Real.exp (a * t) * (K' * ‖y‖) := Finset.sum_le_sum fun i hi =>
          (hCu i (hre_a i hi) t ht _ (hker i y)).trans
            (mul_le_mul_of_nonneg_left (hP' i y) (mul_nonneg (hCu0 i) (Real.exp_pos _).le))
      _ ≤ ∑ i, Cu i * Real.exp (a * t) * (K' * ‖y‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
            have := hCu0 i; positivity
      _ = (∑ i, Cu i) * (K' * Real.exp (a * t) * ‖y‖) := by rw [Finset.sum_mul]; congr 1; ext i; ring
      _ ≤ S * ((K' + 1) * Real.exp (a * t) * ‖y‖) := by
          refine mul_le_mul hSu ?_ (by positivity) hS0
          have := Real.exp_pos (a * t)
          nlinarith [norm_nonneg y, mul_nonneg this.le (norm_nonneg y)]
      _ = S * (K' + 1) * Real.exp (a * t) * ‖y‖ := by ring
  · -- the bound on `E₊`, through `e^{−tB}`
    set w := NormedSpace.exp (t • B) (Pp y)
    have hw : Pp w = w := by rw [hPpexp, hPpPp]
    have hc : Commute (t • (-B)) (t • B) := (((Commute.refl B).neg_left).smul_left t).smul_right t
    have hinv : NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B) = 1 := by
      rw [← NormedSpace.exp_add_of_commute hc, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
    have hz : Pp y = NormedSpace.exp (t • (-B)) w := by
      calc Pp y = (1 : F →L[ℂ] F) (Pp y) := rfl
        _ = (NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B)) (Pp y) := by rw [hinv]
        _ = NormedSpace.exp (t • (-B)) w := rfl
    have hre_b : ∀ i ∈ top, b < (μ i).re := fun i hi => by
      have := (Finset.mem_filter.1 hi).2; linarith
    calc ‖Pp y‖ = ‖∑ i ∈ top, NormedSpace.exp (t • (-B)) (P i w)‖ := by
          rw [hz]
          conv_lhs => rw [← hw, hPp w, map_sum]
      _ ≤ ∑ i ∈ top, ‖NormedSpace.exp (t • (-B)) (P i w)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ top, Cl i * Real.exp (-b * t) * (K' * ‖w‖) := Finset.sum_le_sum fun i hi =>
          (hCl i (hre_b i hi) t ht _ (hker i w)).trans
            (mul_le_mul_of_nonneg_left (hP' i w) (mul_nonneg (hCl0 i) (Real.exp_pos _).le))
      _ ≤ ∑ i, Cl i * Real.exp (-b * t) * (K' * ‖w‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
            have := hCl0 i; positivity
      _ = (∑ i, Cl i) * (K' * Real.exp (-b * t) * ‖w‖) := by rw [Finset.sum_mul]; congr 1; ext i; ring
      _ ≤ S * ((K' + 1) * Real.exp (-b * t) * ‖w‖) := by
          refine mul_le_mul hSl ?_ (by positivity) hS0
          have := Real.exp_pos (-b * t)
          nlinarith [norm_nonneg w, mul_nonneg this.le (norm_nonneg w)]
      _ = S * (K' + 1) * Real.exp (-b * t) * ‖w‖ := by ring
  · -- eigenvectors of the top eigenvalues lie in `E₊`
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    have hν' : Module.End.HasEigenvalue (B : F →ₗ[ℂ] F) ν :=
      Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 hw, hw0⟩)
    obtain ⟨i₀, hi₀⟩ := hall ν hν'
    have hk : ((B - μ i₀ • (1 : F →L[ℂ] F)) ^ finrank ℂ F) w = 0 := by
      have : Nontrivial F := ⟨⟨w, 0, hw0⟩⟩
      obtain ⟨k, hk⟩ : ∃ k, finrank ℂ F = k + 1 :=
        ⟨finrank ℂ F - 1, by have := Module.finrank_pos (R := ℂ) (M := F); omega⟩
      rw [hk, pow_succ]
      show ((B - μ i₀ • (1 : F →L[ℂ] F)) ^ k) ((B - μ i₀ • (1 : F →L[ℂ] F)) w) = 0
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hi₀, hw,
        sub_self, map_zero]
    have hi₀top : i₀ ∈ top := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi₀]; exact hν⟩
    rw [hPp, Finset.sum_eq_single_of_mem i₀ hi₀top fun j _ hj => hzero i₀ j w hj hk]
    exact hself i₀ w hk

omit [FiniteDimensional ℂ F] in
/-- **One step of the cone argument.** Let `L` commute with the projection `P`, expand `P`-components by at least
`G` and shrink the others to at most `Cu ‖y‖`, with `3 + 2 Cu ≤ G`, and let `(1 + C) η ≤ 1`. If `Y` is in the cone
`‖Y − P Y‖ ≤ ‖P Y‖` and `‖E‖ ≤ η ‖P Y‖`, then `L Y + E` is in the cone and `‖P (L Y + E)‖ ≥ 2 ‖P Y‖`. -/
lemma cone_step {P L : F →L[ℂ] F} {C Cu G η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hCu : 0 ≤ Cu)
    (hcomm : ∀ y, P (L y) = L (P y)) (hPbd : ∀ y, ‖P y‖ ≤ C * ‖y‖) (hup : ∀ y, ‖L (y - P y)‖ ≤ Cu * ‖y‖)
    (hlo : ∀ y, G * ‖P y‖ ≤ ‖L (P y)‖) (hG : 3 + 2 * Cu ≤ G) (hηC : (1 + C) * η ≤ 1) {Y E : F}
    (hcone : ‖Y - P Y‖ ≤ ‖P Y‖) (hE : ‖E‖ ≤ η * ‖P Y‖) :
    2 * ‖P Y‖ ≤ ‖P (L Y + E)‖ ∧ ‖(L Y + E) - P (L Y + E)‖ ≤ ‖P (L Y + E)‖ := by
  set u := ‖P Y‖
  have hu : 0 ≤ u := norm_nonneg _
  have hY : ‖Y‖ ≤ 2 * u := by
    calc ‖Y‖ = ‖P Y + (Y - P Y)‖ := by rw [add_sub_cancel]
      _ ≤ u + ‖Y - P Y‖ := norm_add_le _ _
      _ ≤ 2 * u := by linarith
  have h1 : P (L Y + E) = L (P Y) + P E := by rw [map_add, hcomm]
  have h2 : (L Y + E) - P (L Y + E) = L (Y - P Y) + (E - P E) := by rw [h1, map_sub]; abel
  have hPE : ‖P E‖ ≤ C * (η * u) := (hPbd E).trans (mul_le_mul_of_nonneg_left hE hC)
  have hCη : C * η ≤ 1 := by nlinarith
  have hlow : G * u - C * (η * u) ≤ ‖P (L Y + E)‖ := by
    rw [h1]
    have := norm_sub_norm_le (L (P Y)) (-P E)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith [hlo Y]
  have hhigh : ‖L (Y - P Y) + (E - P E)‖ ≤ Cu * (2 * u) + (η * u + C * (η * u)) :=
    (norm_add_le _ _).trans (add_le_add ((hup Y).trans (mul_le_mul_of_nonneg_left hY hCu))
      ((norm_sub_le _ _).trans (add_le_add hE hPE)))
  have hGu : (3 + 2 * Cu) * u ≤ G * u := mul_le_mul_of_nonneg_right hG hu
  have hηu : (1 + C) * η * u ≤ u := by nlinarith
  have hCηu : C * η * u ≤ u := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [h2]
  nlinarith

end Complex

section Real

variable {n : ℕ}

lemma coe_matCLMℂ (A : Matrix (Fin n) (Fin n) ℝ) :
    (matCLMℂ A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = Matrix.toLin' (A.map (algebraMap ℝ ℂ)) := rfl

/-- **The spectral gap.** If some complex eigenvalue of `A` has positive real part, let `σ₊ > 0` be the largest real
part and `σ₋ ≥ 0` the largest real part below `σ₊`, or `0` if there is none. Then `σ₋ < σ₊`, `σ₊` is the real part
of an eigenvalue, and every eigenvalue has real part `≤ σ₋` or `≥ σ₊`. -/
lemma exists_spectral_gap (A : Matrix (Fin n) (Fin n) ℝ) (hre : ∃ μ, IsComplexEigenvalue A μ ∧ 0 < μ.re) :
    ∃ σm σp : ℝ, ∃ μ₁ : ℂ, 0 ≤ σm ∧ σm < σp ∧ IsComplexEigenvalue A μ₁ ∧ μ₁.re = σp ∧
      ∀ ν, IsComplexEigenvalue A ν → ν.re ≤ σm ∨ σp ≤ ν.re := by
  classical
  obtain ⟨μ₀, hμ₀, hμ₀re⟩ := hre
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ ν, ν ∈ S ↔ IsComplexEigenvalue A ν :=
    ⟨(Module.End.finite_hasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ)))).toFinset, fun ν => by
      simp [IsComplexEigenvalue]⟩
  have hne : (S.image Complex.re).Nonempty := ⟨_, Finset.mem_image_of_mem _ ((hS μ₀).2 hμ₀)⟩
  obtain ⟨σp, hσp⟩ : ∃ σp, σp = (S.image Complex.re).max' hne := ⟨_, rfl⟩
  have hle : ∀ ν, IsComplexEigenvalue A ν → ν.re ≤ σp := fun ν hν => by
    rw [hσp]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ ((hS ν).2 hν))
  obtain ⟨μ₁, hμ₁S, hμ₁⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  have hσp0 : 0 < σp := hμ₀re.trans_le (hle μ₀ hμ₀)
  have hμ₁' : μ₁.re = σp := by rw [hμ₁, hσp]
  set T' := (S.filter fun ν => ν.re < σp).image Complex.re
  have hmem : ∀ ν, IsComplexEigenvalue A ν → ν.re < σp → ν.re ∈ T' := fun ν hν h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(hS ν).2 hν, h⟩)
  by_cases hT : T'.Nonempty
  · refine ⟨max 0 (T'.max' hT), σp, μ₁, le_max_left _ _, max_lt hσp0 ?_, (hS μ₁).1 hμ₁S, hμ₁',
      fun ν hν => ?_⟩
    · obtain ⟨ν, hν, hνe⟩ := Finset.mem_image.1 (T'.max'_mem hT)
      rw [← hνe]; exact (Finset.mem_filter.1 hν).2
    · by_cases h : ν.re < σp
      · exact Or.inl (le_max_of_le_right (T'.le_max' _ (hmem ν hν h)))
      · exact Or.inr (not_lt.1 h)
  · refine ⟨0, σp, μ₁, le_rfl, hσp0, (hS μ₁).1 hμ₁S, hμ₁', fun ν hν => Or.inr ?_⟩
    by_contra h
    exact hT ⟨_, hmem ν hν (not_le.1 h)⟩

/-- **A real starting point in `E₊`.** If `P` fixes every eigenvector of `ν` and of `ν̄` (the eigenvalues of a real
matrix come in conjugate pairs), then `P` fixes the real or the imaginary part of an eigenvector of `ν`, a nonzero
real vector. -/
lemma exists_real_seed (A : Matrix (Fin n) (Fin n) ℝ) {ν : ℂ} (hν : IsComplexEigenvalue A ν)
    (P : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (hP : ∀ w, matCLMℂ A w = ν • w → P w = w)
    (hP' : ∀ w, matCLMℂ A w = (starRingEnd ℂ ν) • w → P w = w) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ P (ofRealCLM v) = ofRealCLM v := by
  obtain ⟨w, hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hν
  have hAw : matCLMℂ A w = ν • w := hw.apply_eq_smul
  have hw0 : w ≠ 0 := hw.2
  set wb : Fin n → ℂ := fun i => starRingEnd ℂ (w i)
  have hAwb : matCLMℂ A wb = (starRingEnd ℂ ν) • wb := by
    ext i
    have := congrArg (starRingEnd ℂ) (congrFun hAw i)
    simpa [matCLMℂ, Matrix.mulVec, dotProduct, wb, map_sum] using this
  have key : ∀ c₁ c₂ : ℂ, P (c₁ • w + c₂ • wb) = c₁ • w + c₂ • wb := fun c₁ c₂ => by
    rw [map_add, map_smul, map_smul, hP w hAw, hP' wb hAwb]
  by_cases hre : (fun i => (w i).re) = 0
  · refine ⟨fun i => (w i).im, fun h => hw0 ?_, ?_⟩
    · funext i
      have h1 := congrFun hre i
      have h2 := congrFun h i
      simp only [Pi.zero_apply] at h1 h2
      exact Complex.ext h1 h2
    · have e : ofRealCLM (fun i => (w i).im) = (1 / (2 * Complex.I)) • w + (-(1 / (2 * Complex.I))) • wb := by
        ext i
        simp only [ofRealCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wb]
        rw [Complex.im_eq_sub_conj]; ring
      rw [e, key]
  · refine ⟨fun i => (w i).re, hre, ?_⟩
    have e : ofRealCLM (fun i => (w i).re) = (1 / 2 : ℂ) • w + (1 / 2 : ℂ) • wb := by
      ext i
      simp only [ofRealCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wb]
      rw [Complex.re_eq_add_conj]; ring
    rw [e, key]

/-- **Linearized instability (Berglund, Corollary 2.2.11).** For `f : ℝⁿ → ℝⁿ` of class C¹ with `f x₀ = 0`, if some
complex eigenvalue of `Df(x₀)` has positive real part, then `x₀` is not Lyapunov stable. Nothing is assumed about the
other eigenvalues (some may be imaginary). The constants of the proof are chosen in the order `a < b` (around the
spectral gap), the projection constant `C`, the window `T` with `e^{bT}/C ≥ 3 + 2 C e^{aT}`, then `ε` with
`2 (1 + C) ε Φ ≤ 1`, `Φ = e^{(‖D‖+1)T} T e^{‖D‖T}`, then the radius `ρ` of the remainder bound and `r = ρ / (2 e^{(‖D‖+1)T})`,
so that the remainder of `norm_sub_exp_le` fits inside the gap of the cone. -/
theorem not_isLyapunovStable_of_re_pos {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ} (hf : ContDiff ℝ 1 f)
    (h0 : f x₀ = 0)
    (hre : ∃ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ f x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) μ ∧
      0 < μ.re) :
    ¬ IsLyapunovStable f x₀ := by
  intro hst
  set D := fderiv ℝ f x₀
  set A := LinearMap.toMatrix' (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hDA : matCLM A = D := matCLM_toMatrix' D
  -- the spectral gap and the split
  obtain ⟨σm, σp, μ₁, hσm, hσmp, hμ₁, hμ₁re, hgap⟩ := exists_spectral_gap A hre
  set a := σm + (σp - σm) / 3
  set b := σp - (σp - σm) / 3
  have ha : σm < a := by simp only [a]; linarith
  have hb : b < σp := by simp only [b]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have ha0 : 0 < a := by simp only [a]; linarith
  obtain ⟨Pp, C, hC, hPbd, hPexp, hup, hlo, heig⟩ := exists_spectral_split (matCLMℂ A) ha hb
    (fun ν hν => hgap ν (by rwa [coe_matCLMℂ] at hν))
  obtain ⟨v, hv0, hPv⟩ := exists_real_seed A hμ₁ Pp (fun w hw => heig μ₁ w hμ₁re.ge hw)
    (fun w hw => heig _ w (by rw [Complex.conj_re, hμ₁re]) hw)
  -- the window `T`
  set T := max 1 (Real.log (3 * C + 2 * C ^ 2) / (b - a))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT : 0 < T := by linarith
  have hGb : 3 + 2 * (C * Real.exp (a * T)) ≤ Real.exp (b * T) / C := by
    rw [le_div_iff₀ hC]
    have h1 : 1 ≤ Real.exp (a * T) := Real.one_le_exp (by positivity)
    have h2 : 3 * C + 2 * C ^ 2 ≤ Real.exp ((b - a) * T) := by
      have hpos : 0 < 3 * C + 2 * C ^ 2 := by positivity
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 ?_
      have := le_max_right 1 (Real.log (3 * C + 2 * C ^ 2) / (b - a))
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    have h3 : Real.exp (b * T) = Real.exp ((b - a) * T) * Real.exp (a * T) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (a * T)).le
    nlinarith
  -- the remainder
  set K₁ := ‖D‖ + 1
  set Φ := Real.exp (K₁ * T) * T * Real.exp (‖D‖ * T)
  have hΦ : 0 < Φ := by positivity
  set ε := min 1 (1 / (2 * Φ * (1 + C)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεΦ : (1 + C) * (2 * ε * Φ) ≤ 1 := by
    have := min_le_right 1 (1 / (2 * Φ * (1 + C)))
    have h1C : 0 < 1 + C := by linarith
    calc (1 + C) * (2 * ε * Φ) ≤ (1 + C) * (2 * (1 / (2 * Φ * (1 + C))) * Φ) := by gcongr
      _ = 1 := by field_simp
  obtain ⟨ρ, hρ, hr⟩ := exists_remainder_le (hf.differentiable one_ne_zero x₀) h0 hε
  set eK := Real.exp (K₁ * T)
  have heK : 0 < eK := Real.exp_pos _
  set r := ρ / (2 * eK)
  have hr0 : 0 < r := by positivity
  have hreK : r * eK < ρ := by
    have : r * eK = ρ / 2 := by simp only [r]; field_simp
    linarith
  have hrρ : r < ρ := lt_of_le_of_lt (le_mul_of_one_le_right hr0.le (Real.one_le_exp (by positivity))) hreK
  -- Lyapunov stability with `r / 2`, and a starting point `x₀ + s v` in `E₊`
  obtain ⟨δ, hδ, hstab⟩ := hst (r / 2) (by positivity)
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set m := min δ (r / 2)
  have hm : 0 < m := lt_min hδ (by positivity)
  set s := m / (2 * ‖v‖)
  have hs : 0 < s := by positivity
  have hsv : s * ‖v‖ < m := by
    have : s * ‖v‖ = m / 2 := by simp only [s]; field_simp
    linarith
  set y₀ := x₀ + s • v
  have hy₀ : dist y₀ x₀ = s * ‖v‖ := by
    rw [dist_eq_norm, show y₀ - x₀ = s • v by simp [y₀], norm_smul, Real.norm_of_nonneg hs.le]
  -- a global solution of a cut-off field; it stays within `r` and solves `ẋ = f(x)`
  obtain ⟨g, Kg, Lg, hK, hL, hgf⟩ := PlanarDynamics.exists_cutoff hf (‖x₀‖ + ρ)
  obtain ⟨η, hη0, hηg⟩ := PlanarDynamics.exists_global_solution hK hL y₀
  have hgf' : ∀ x, ‖x - x₀‖ < ρ → g x = f x := fun x hx => hgf x (mem_closedBall_zero_iff.2
    (by linarith [norm_le_insert' x x₀, norm_sub_rev x x₀]))
  have hc : ContinuousOn (fun t => ‖η t - x₀‖) (Ici 0) := fun t _ =>
    ((hηg t).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  have hin : ∀ t, 0 ≤ t → ‖η t - x₀‖ < r := by
    intro t ht
    refine lt_of_bootstrap hc (fun t ht hb => ?_) ht
    have hle : ∀ t' ∈ Ico 0 t, ‖η t' - x₀‖ ≤ r / 2 := by
      intro t' ht'
      have hsol : ∀ u ∈ Icc 0 t', HasDerivWithinAt η (f (η u)) (Icc 0 t') u := fun u hu => by
        rw [← hgf' _ (by linarith [hb u ⟨hu.1, hu.2.trans_lt ht'.2⟩])]
        exact (hηg u).hasDerivWithinAt
      have := hstab η t' (by rw [hη0, hy₀]; linarith [min_le_left δ (r / 2)]) hsol t' ⟨ht'.1, le_rfl⟩
      rw [dist_eq_norm] at this
      exact this.le
    rcases eq_or_lt_of_le ht with h | h
    · subst h; rw [hη0, ← dist_eq_norm, hy₀]; linarith [min_le_right δ (r / 2)]
    · have hlim : ‖η t - x₀‖ ≤ r / 2 := by
        refine le_of_tendsto (((hηg t).continuousAt.sub continuousAt_const).norm.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio t))) ?_
        filter_upwards [Ioo_mem_nhdsLT h] with u hu
        exact hle u ⟨hu.1.le, hu.2⟩
      linarith
  have hηf : ∀ t, 0 ≤ t → HasDerivAt η (f (η t)) t := fun t ht => by
    rw [← hgf' _ (by linarith [hin t ht])]; exact hηg t
  -- the time-`T` map in `ℂⁿ`
  set Y : ℕ → (Fin n → ℂ) := fun k => ofRealCLM (η (k * T) - x₀)
  have hwin : ∀ k : ℕ, ‖Y k - Pp (Y k)‖ ≤ ‖Pp (Y k)‖ →
      ∃ E, Y (k + 1) = NormedSpace.exp (T • matCLMℂ A) (Y k) + E ∧ ‖E‖ ≤ (2 * ε * Φ) * ‖Pp (Y k)‖ := by
    intro k hcone
    set t₀ : ℝ := k * T
    have ht₀ : 0 ≤ t₀ := by positivity
    have hsol : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt η (f (η t)) (Icc t₀ (t₀ + T)) t :=
      fun t ht => (hηf t (ht₀.trans ht.1)).hasDerivWithinAt
    have hnear : ‖η t₀ - x₀‖ * Real.exp ((‖D‖ + 1) * (t₀ + T - t₀)) < ρ := by
      rw [add_sub_cancel_left]
      calc ‖η t₀ - x₀‖ * Real.exp ((‖D‖ + 1) * T) ≤ r * eK :=
            mul_le_mul_of_nonneg_right (hin t₀ ht₀).le (Real.exp_pos _).le
        _ < ρ := hreK
    obtain ⟨-, hcmp⟩ := norm_sub_exp_le hε.le hε1 (by linarith : t₀ ≤ t₀ + T) hr hsol hnear
    rw [add_sub_cancel_left] at hcmp
    refine ⟨ofRealCLM (η (t₀ + T) - x₀ - NormedSpace.exp (T • D) (η t₀ - x₀)), ?_, ?_⟩
    · have hk1 : ((k + 1 : ℕ) : ℝ) * T = t₀ + T := by simp only [t₀]; push_cast; ring
      show ofRealCLM (η (((k + 1 : ℕ) : ℝ) * T) - x₀) = NormedSpace.exp (T • matCLMℂ A) (ofRealCLM (η t₀ - x₀)) +
        ofRealCLM (η (t₀ + T) - x₀ - NormedSpace.exp (T • D) (η t₀ - x₀))
      rw [hk1, ← ofRealCLM_exp, hDA, ← map_add]
      congr 1; abel
    · rw [norm_ofRealCLM]
      have hYk : ‖η t₀ - x₀‖ ≤ 2 * ‖Pp (Y k)‖ := by
        have e : ‖Y k‖ = ‖η t₀ - x₀‖ := norm_ofRealCLM _
        calc ‖η t₀ - x₀‖ = ‖Pp (Y k) + (Y k - Pp (Y k))‖ := by rw [← e, add_sub_cancel]
          _ ≤ ‖Pp (Y k)‖ + ‖Y k - Pp (Y k)‖ := norm_add_le _ _
          _ ≤ 2 * ‖Pp (Y k)‖ := by linarith
      calc ‖η (t₀ + T) - x₀ - NormedSpace.exp (T • D) (η t₀ - x₀)‖
          ≤ ε * (‖η t₀ - x₀‖ * Real.exp ((‖D‖ + 1) * T)) * T * Real.exp (‖D‖ * T) := hcmp
        _ = ε * Φ * ‖η t₀ - x₀‖ := by simp only [Φ, K₁]; ring
        _ ≤ ε * Φ * (2 * ‖Pp (Y k)‖) := mul_le_mul_of_nonneg_left hYk (by positivity)
        _ = 2 * ε * Φ * ‖Pp (Y k)‖ := by ring
  -- the cone is kept and `‖P₊ Y‖` doubles
  have hY0 : Y 0 = ofRealCLM (s • v) := by
    show ofRealCLM (η (((0 : ℕ) : ℝ) * T) - x₀) = _
    rw [Nat.cast_zero, zero_mul, hη0, show y₀ - x₀ = s • v by simp [y₀]]
  have hPY0 : Pp (Y 0) = Y 0 := by
    rw [hY0, map_smul, ← Complex.coe_smul, map_smul, hPv]
  set u₀ := ‖Pp (Y 0)‖
  have hu₀ : 0 < u₀ := by
    simp only [u₀]
    rw [hPY0, hY0, norm_ofRealCLM, norm_smul, Real.norm_of_nonneg hs.le]
    positivity
  have hloT : ∀ y, Real.exp (b * T) / C * ‖Pp y‖ ≤ ‖NormedSpace.exp (T • matCLMℂ A) (Pp y)‖ := fun y => by
    have h := hlo T hT.le y
    have e1 : Real.exp (b * T) / C * (C * Real.exp (-b * T)) = 1 := by
      rw [neg_mul, Real.exp_neg]; field_simp
    calc Real.exp (b * T) / C * ‖Pp y‖
        ≤ Real.exp (b * T) / C * (C * Real.exp (-b * T) * ‖NormedSpace.exp (T • matCLMℂ A) (Pp y)‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (Real.exp (b * T) / C * (C * Real.exp (-b * T))) * ‖NormedSpace.exp (T • matCLMℂ A) (Pp y)‖ := by ring
      _ = ‖NormedSpace.exp (T • matCLMℂ A) (Pp y)‖ := by rw [e1, one_mul]
  have hgrow : ∀ k : ℕ, 2 ^ k * u₀ ≤ ‖Pp (Y k)‖ ∧ ‖Y k - Pp (Y k)‖ ≤ ‖Pp (Y k)‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [u₀], ?_⟩
      rw [hPY0, sub_self, norm_zero]; exact norm_nonneg _
    | succ k ih =>
      obtain ⟨E, hE, hEn⟩ := hwin k ih.2
      have hcs := cone_step hC.le (by positivity) (by positivity) (fun y => (hPexp T y)) hPbd
        (hup T hT.le) hloT hGb hεΦ ih.2 hEn
      rw [← hE] at hcs
      refine ⟨?_, hcs.2⟩
      rw [pow_succ]
      nlinarith [ih.1, hcs.1]
  -- but `‖P₊ Y‖ ≤ C r` for ever
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * r / u₀) one_lt_two
  have h1 := (hgrow k).1
  have h2 : ‖Pp (Y k)‖ ≤ C * r := by
    refine (hPbd _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    show ‖ofRealCLM (η (k * T) - x₀)‖ ≤ r
    rw [norm_ofRealCLM]; exact (hin _ (by positivity)).le
  rw [div_lt_iff₀ hu₀] at hk
  linarith

end Real

section OpenDomain

open Metric

variable {n : ℕ}

/-- **Linearized instability on an open set (Berglund, Corollary 2.2.11).** For `f` of class `C¹` on an open set
`U ∋ x₀` with `f x₀ = 0`, if some complex eigenvalue of `Df(x₀)` has positive real part, then `x₀` is not Lyapunov
stable. The values of `f` outside `U` play no role. -/
theorem not_isLyapunovStable_of_re_pos_of_contDiffOn {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) (h0 : f x₀ = 0)
    (hre : ∃ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ f x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) μ ∧
      0 < μ.re) :
    ¬ IsLyapunovStable f x₀ := by
  obtain ⟨g, hg, r, hr, hfg⟩ := exists_contDiff_eventuallyEq hU hx₀ hf
  have hev : g =ᶠ[𝓝 x₀] f := Filter.eventuallyEq_of_mem (ball_mem_nhds x₀ hr) fun x hx => (hfg hx).symm
  have hD : fderiv ℝ g x₀ = fderiv ℝ f x₀ := hev.fderiv_eq
  have hg0 : g x₀ = 0 := by rw [← hfg (mem_ball_self hr), h0]
  intro hst
  exact not_isLyapunovStable_of_re_pos hg hg0 (by rw [hD]; exact hre)
    (hst.of_eqOn_ball hr (fun x hx => (hfg hx).symm))

end OpenDomain

end Lightlike.ODE
