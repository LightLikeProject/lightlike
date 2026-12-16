import Lightlike.Spin4.CoherentSuppression
import Lightlike.Spin4.CoherentTwoValent
import Lightlike.HarmonicAnalysis.SU2Conjugacy

/-!
# The tilted Chernoff bound for coherent intertwiners (SF5e)

For every unit vector `u` and every `s > 0`,
  `‖ι_J(g⃗)‖² ≤ Π_a (((1 + u·ν_a) + (1 - u·ν_a) s²) / (2 s))^{J_a}`,
`ν_a` the normals (`normSq_cohInt_le_tilt`); with `s = e^t` the factor is
`cosh t - sinh t (u·ν_a)` (`normSq_cohInt_le_tilt_cosh`). This is the Chernoff bound
`normSq_cohInt_le` along an arbitrary axis, by a global rotation taking `u` to the `z`-axis.
Minimising over the tilt `θ = t u` gives the bound `‖ι‖² ≤ e^{-n I}` for spins `J = nK`, at the
rate `I = -inf_θ Σ_a K_a log(cosh|θ| - sinh|θ| θ̂·ν_a)` (numerically the exact rate; not proved
for three or more legs, where no lower bound is proved here).

For two legs the bound is attained up to the factor `n + 1`: at the optimal tilt it equals
`((1 - ν₁·ν₂)/2)^n = (n + 1) ‖ι‖²` (`two_valent_tilt_tight`), the exact two-leg norm
(`norm_sq_cohInt_two`, Livine–Speziale (2007) (19)). The Gaussian exponent `-n Nᵀ H⁻¹ N / 2`
of the stationary-phase analysis is the quadratic part of `I` in the closure defect `N`.
No lower bound for three or more legs is proved here.
-/

open Matrix Finset Lightlike.HarmonicAnalysis

namespace Lightlike.Spin4

open SU2

variable {N : ℕ} {J : Fin N → ℕ}

/-- The `z`-component of the Bloch vector of `k⁻¹ g` is the dot product of the Bloch vectors of
`k` and `g`: a rotation taking `ν(k)` to the `z`-axis. -/
lemma bloch_star_mul_two (k : SU2) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    bloch ((k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g) 2 = bloch k ⬝ᵥ bloch g := by
  have h11 := su2_apply_one_one k
  have h10 := su2_apply_one_zero k
  have h01 : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -starRingEnd ℂ ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    rw [h10, map_neg, Complex.conj_conj, neg_neg]
  simp only [bloch, dotProduct, Fin.sum_univ_three, mul_apply, Fin.sum_univ_two,
    conjTranspose_apply, h11, h01, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, RCLike.star_def, map_neg,
    Complex.conj_conj]
  ring

/-- Every unit vector of `ℝ³` is a Bloch vector. -/
lemma exists_bloch_eq (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) : ∃ k : SU2, bloch k = u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hz : -1 ≤ u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1)]
  rcases hz.eq_or_lt with h | h
  · have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine ⟨su2OfColumn 0 1 (by simp), ?_⟩
    funext i
    fin_cases i <;> simp [bloch, su2OfColumn_coe, h0, h1, ← h]
  · set r : ℝ := Real.sqrt ((1 + u 2) / 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt (by linarith)
    set a : ℂ := (r : ℂ)
    set b : ℂ := ⟨u 0 / (2 * r), u 1 / (2 * r)⟩
    have hab : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      apply Complex.ext <;>
        simp only [a, b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im]
      · field_simp
        nlinarith [hr2, hu']
      · ring
    refine ⟨su2OfColumn a b hab, ?_⟩
    funext i
    fin_cases i <;>
      simp only [bloch, su2OfColumn_coe, a, b, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
        Complex.conj_im, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · field_simp; ring
    · field_simp; ring
    · field_simp
      nlinarith [hr2, hu']

/-- **The tilted Chernoff bound**: for every unit vector `u` and every `s > 0`,
`‖ι_J(g⃗)‖² ≤ Π_a (((1 + u·ν_a) + (1 - u·ν_a) s²) / (2 s))^{J_a}`. -/
theorem normSq_cohInt_le_tilt (g : Fin N → SU2) (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1)
    {s : ℝ} (hs : 0 < s) :
    ∑ k, Complex.normSq (cohInt J g k) ≤
      ∏ a, (((1 + u ⬝ᵥ bloch (g a)) + (1 - u ⬝ᵥ bloch (g a)) * s ^ 2) / (2 * s)) ^ J a := by
  obtain ⟨k, hk⟩ := exists_bloch_eq u hu
  rw [← cohInt_mul_left (star k) g]
  refine (normSq_cohInt_le _ hs).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun a _ => ?_
  have hm : ((star k * g a : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g a : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hz := bloch_star_mul_two k (g a : Matrix (Fin 2) (Fin 2) ℂ)
  have hc := normSq_col (star k * g a)
  rw [hk, ← hm] at hz
  have hz2 : Complex.normSq (((star k * g a : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
      Complex.normSq (((star k * g a : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
        u ⬝ᵥ bloch (g a) := by
    rw [← hz]; rfl
  congr 1
  rw [← hz2]
  field_simp
  linear_combination (s ^ 2 + 1) * hc

/-- The tilted Chernoff bound with `s = e^t`: `‖ι_J(g⃗)‖² ≤ Π_a (cosh t - sinh t (u·ν_a))^{J_a}`. -/
theorem normSq_cohInt_le_tilt_cosh (g : Fin N → SU2) (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1)
    (t : ℝ) :
    ∑ k, Complex.normSq (cohInt J g k) ≤
      ∏ a, (Real.cosh t - Real.sinh t * (u ⬝ᵥ bloch (g a))) ^ J a := by
  refine (normSq_cohInt_le_tilt g u hu (Real.exp_pos t)).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

/-- **Two legs: the tilted bound is tight** up to the factor `n + 1`. If the normals are neither
parallel nor antiparallel, then at the tilt along `N = ν₁ + ν₂` with
`s² = (1 + |N|/2)/(1 - |N|/2)` the bound equals `((1 - ν₁·ν₂)/2)^n = (n + 1) ‖ι‖²`. -/
theorem two_valent_tilt_tight {n : ℕ} (g : Fin 2 → SU2)
    (hpar : bloch (g 0) ⬝ᵥ bloch (g 1) ≠ 1) (hanti : bloch (g 0) ⬝ᵥ bloch (g 1) ≠ -1) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ ∃ s : ℝ, 0 < s ∧
      ∏ a, (((1 + u ⬝ᵥ bloch (g a)) + (1 - u ⬝ᵥ bloch (g a)) * s ^ 2) / (2 * s)) ^ n =
        ((1 - bloch (g 0) ⬝ᵥ bloch (g 1)) / 2) ^ n ∧
      ((1 - bloch (g 0) ⬝ᵥ bloch (g 1)) / 2) ^ n =
        ((n : ℝ) + 1) * ∑ k, Complex.normSq (cohInt (fun _ : Fin 2 => n) g k) := by
  set c := bloch (g 0) ⬝ᵥ bloch (g 1) with hc
  have h00 := bloch_dot_self (g 0)
  have h11 := bloch_dot_self (g 1)
  have hc1 : c ≤ 1 := by
    have := dotProduct_self_star_nonneg (bloch (g 0) - bloch (g 1))
    simp only [star_trivial, sub_dotProduct, dotProduct_sub, h00, h11,
      dotProduct_comm (bloch (g 1)) (bloch (g 0))] at this
    linarith
  have hcm : -1 ≤ c := by
    have := dotProduct_self_star_nonneg (bloch (g 0) + bloch (g 1))
    simp only [star_trivial, add_dotProduct, dotProduct_add, h00, h11,
      dotProduct_comm (bloch (g 1)) (bloch (g 0))] at this
    linarith
  have hlt : c < 1 := lt_of_le_of_ne hc1 hpar
  have hgt : -1 < c := lt_of_le_of_ne hcm (Ne.symm hanti)
  set Nv := bloch (g 0) + bloch (g 1)
  have hNN : Nv ⬝ᵥ Nv = 2 * (1 + c) := by
    simp only [Nv, add_dotProduct, dotProduct_add, h00, h11,
      dotProduct_comm (bloch (g 1)) (bloch (g 0)), ← hc]
    ring
  set L := Real.sqrt (2 * (1 + c)) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hL2 : L ^ 2 = 2 * (1 + c) := Real.sq_sqrt (by linarith)
  set w := L / 2 with hw
  have hw1 : w < 1 := by
    rw [hw, div_lt_one two_pos]
    nlinarith [hL2]
  have hw0 : 0 < w := by positivity
  have hNa' : ∀ a, Nv ⬝ᵥ bloch (g a) = 1 + c := by
    rw [Fin.forall_fin_two]
    constructor
    · simp only [Nv, add_dotProduct, h00]
      rw [dotProduct_comm, hc]
    · simp only [Nv, add_dotProduct, h11]
      rw [hc]; ring
  have hwa : ∀ a, (L⁻¹ • Nv) ⬝ᵥ bloch (g a) = w := by
    intro a
    have hNa := hNa' a
    rw [smul_dotProduct, hNa, hw, smul_eq_mul]
    field_simp
    nlinarith [hL2]
  refine ⟨L⁻¹ • Nv, ?_, Real.sqrt ((1 + w) / (1 - w)), ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, hNN, smul_eq_mul, smul_eq_mul, ← hL2]
    field_simp
  · exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  · simp only [hwa]
    rw [Fin.prod_univ_two, ← mul_pow]
    congr 1
    have hq : Real.sqrt ((1 + w) / (1 - w)) ^ 2 = (1 + w) / (1 - w) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hs0 : 0 < Real.sqrt ((1 + w) / (1 - w)) :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    have h1w : (1 - w) ≠ 0 := by linarith
    rw [hq, ← sq, div_pow, mul_pow, hq]
    have hw2 : w ^ 2 = (1 + c) / 2 := by rw [hw, div_pow, hL2]; ring
    field_simp
    nlinarith [hw2]
  · have h := norm_sq_cohInt_two (n := n) g
    rw [star_dotProduct_self_eq] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re] at h'
    rw [h', ← hc]
    field_simp
