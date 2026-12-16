import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The quadratic Gauss sum `Σ_{m < 2r} e^{iπ m²/(2r)} = (1 + i)√r`

For every `r ≥ 1`, `Σ_{m=0}^{2r-1} exp(iπ m² / (2r)) = (1 + i) √r`
(`sum_range_exp_sq_eq`). This is Gauss's evaluation of the quadratic Gauss sum at
modulus `4r` (half of the sum `Σ_{m < 4r} e^{2πi m²/(4r)} = (1 + i)·2√r`), with its sign.

The proof compares the two sides of Jacobi's theta function `θ(τ) = Σ_n e^{iπ n² τ}` at
`τ_ε = 1/(2r) + iε` as `ε → 0⁺`.
* Grouping `n` by its residue mod `2r` writes `θ(τ_ε)` as `Σ_m e^{iπ m²/(2r)}` times even Hurwitz
  kernels. Their functional equation gives `√ε θ(τ_ε) → (1/(2r)) Σ_m e^{iπ m²/(2r)}`.
* The functional equation `θ(τ) = (-iτ)^{-1/2} θ(-1/τ)` gives the other limit. Apply it once,
  shift by the period `2r`, then apply it again. The result is
  `√ε θ(τ_ε) → ((-i/(2r))^{1/2} · 2r)⁻¹ = (1 + i)/(2√r)`.
-/

open Complex Filter Topology Finset Asymptotics HurwitzZeta
open scoped Real

namespace Lightlike.TV.GaussSum

/-- The point `τ_ε = 1/(2r) + iε` of the upper half-plane. -/
noncomputable def tauE (r : ℕ) (ε : ℝ) : ℂ := 1 / (2 * r) + I * ε

/-- The point `-1/(2r) + i/((2r)² ε)`, which is `-1/w` for `w = 2r + (-1/τ_ε)`. -/
noncomputable def sigmaE (r : ℕ) (ε : ℝ) : ℂ :=
  ((-1 / (2 * r) : ℝ) : ℂ) + I * ((1 / ((2 * r) ^ 2 * ε) : ℝ) : ℂ)

lemma tauE_im (r : ℕ) (ε : ℝ) : (tauE r ε).im = ε := by
  simp [tauE, div_eq_mul_inv]

lemma sigmaE_im (r : ℕ) (ε : ℝ) : (sigmaE r ε).im = 1 / ((2 * r) ^ 2 * ε) := by
  simp only [sigmaE, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

lemma tauE_ne_zero (r : ℕ) {ε : ℝ} (hε : 0 < ε) : tauE r ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [tauE_im] at this
  simp at this
  exact hε.ne' this

/-- The theta term at `n = 2r k + m` splits into `e^{iπ m²/(2r)}` and a real Gaussian. -/
lemma term_shift {r : ℕ} (hr : r ≠ 0) (m : ℕ) (k : ℤ) (ε : ℝ) :
    jacobiTheta₂_term (k * ((2 * r : ℕ) : ℤ) + (m : ℤ)) 0 (tauE r ε) =
      cexp (π * I * m ^ 2 / (2 * r)) *
        ((Real.exp (-π * (k + (m : ℝ) / (2 * r)) ^ 2 * ((2 * r) ^ 2 * ε)) : ℝ) : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [jacobiTheta₂_term, ofReal_exp, ← Complex.exp_add]
  have e : 2 * π * I * ((k * ((2 * r : ℕ) : ℤ) + (m : ℤ) : ℤ) : ℂ) * 0 +
      π * I * ((k * ((2 * r : ℕ) : ℤ) + (m : ℤ) : ℤ) : ℂ) ^ 2 * tauE r ε =
      (π * I * m ^ 2 / (2 * r) + ((-π * (k + (m : ℝ) / (2 * r)) ^ 2 * ((2 * r) ^ 2 * ε) : ℝ) : ℂ)) +
        ((k * m + r * k ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
    unfold tauE
    push_cast
    have e1 : ((k : ℂ) + m / (2 * r)) ^ 2 * (2 * r) ^ 2 = (k * (2 * r) + m) ^ 2 := by
      field_simp
    have e2 : ((k : ℂ) * (2 * r) + m) ^ 2 / (2 * r) = m ^ 2 / (2 * r) + 2 * (k * m + r * k ^ 2) := by
      field_simp
      ring
    linear_combination (π * I) * e2 + (π * ε) * e1 + (π * ε * ((k : ℂ) * (2 * r) + m) ^ 2) * I_sq
  rw [e, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The fibre of the theta series over the residue `m` is an even Hurwitz kernel. -/
lemma hasSum_fiber {r : ℕ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    HasSum (fun k : ℤ => jacobiTheta₂_term (k * ((2 * r : ℕ) : ℤ) + (m : ℤ)) 0 (tauE r ε))
      (cexp (π * I * m ^ 2 / (2 * r)) *
        (evenKernel ((m : ℝ) / (2 * r) : ℝ) ((2 * r) ^ 2 * ε) : ℂ)) := by
  simp_rw [term_shift hr]
  have ht : 0 < ((2 : ℝ) * r) ^ 2 * ε := by
    have : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
    positivity
  exact (Complex.hasSum_ofReal.mpr (hasSum_int_evenKernel ((m : ℝ) / (2 * r)) ht)).mul_left _

/-- `θ(τ_ε)` regrouped by residues mod `2r`. -/
lemma jacobiTheta_tauE_eq_sum {r : ℕ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    jacobiTheta (tauE r ε) = ∑ m ∈ range (2 * r),
      cexp (π * I * m ^ 2 / (2 * r)) * (evenKernel ((m : ℝ) / (2 * r) : ℝ) ((2 * r) ^ 2 * ε) : ℂ) := by
  have : NeZero (2 * r) := ⟨by omega⟩
  let e : Fin (2 * r) × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv (2 * r)).symm
  have hτ : 0 < (tauE r ε).im := by rw [tauE_im]; exact hε
  have h1 : HasSum ((fun n : ℤ => jacobiTheta₂_term n 0 (tauE r ε)) ∘ e) (jacobiTheta₂ 0 (tauE r ε)) :=
    e.hasSum_iff.mpr (hasSum_jacobiTheta₂_term 0 hτ)
  have h2 := h1.prod_fiberwise (fun m => hasSum_fiber hr hε (m : ℕ))
  rw [jacobiTheta_eq_jacobiTheta₂, h2.unique (hasSum_fintype _)]
  exact Fin.sum_univ_eq_sum_range (fun m : ℕ => cexp (π * I * m ^ 2 / (2 * r)) *
    (evenKernel ((m : ℝ) / (2 * r) : ℝ) ((2 * r) ^ 2 * ε) : ℂ)) (2 * r)

/-- First side: `√ε θ(τ_ε) = (1/(2r)) Σ_m e^{iπ m²/(2r)} cosKernel(m/(2r), 1/((2r)² ε))`. -/
lemma sqrt_mul_jacobiTheta_eq_left {r : ℕ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt ε : ℂ) * jacobiTheta (tauE r ε) = 1 / (2 * r) * ∑ m ∈ range (2 * r),
      cexp (π * I * m ^ 2 / (2 * r)) * (cosKernel ((m : ℝ) / (2 * r) : ℝ) (1 / ((2 * r) ^ 2 * ε)) : ℂ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hsq : Real.sqrt (((2 : ℝ) * r) ^ 2 * ε) = 2 * r * Real.sqrt ε := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  rw [jacobiTheta_tauE_eq_sum hr hε, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [evenKernel_functional_equation, ← Real.sqrt_eq_rpow, hsq]
  have hs' : (Real.sqrt ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  push_cast
  field_simp

lemma tendsto_cosKernel_atTop (a : UnitAddCircle) : Tendsto (cosKernel a) atTop (𝓝 1) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_cosKernel_sub a
  have h0 : Tendsto (fun x : ℝ => Real.exp (-p * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
  simpa using (h.trans_tendsto h0).add_const 1

lemma tendsto_inv_scale {r : ℕ} (hr : r ≠ 0) :
    Tendsto (fun ε : ℝ => 1 / ((2 * r) ^ 2 * ε)) (𝓝[>] 0) atTop := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  simp_rw [one_div, mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

lemma tendsto_left {r : ℕ} (hr : r ≠ 0) :
    Tendsto (fun ε : ℝ => 1 / (2 * (r : ℂ)) * ∑ m ∈ range (2 * r),
      cexp (π * I * m ^ 2 / (2 * r)) * (cosKernel ((m : ℝ) / (2 * r) : ℝ) (1 / ((2 * r) ^ 2 * ε)) : ℂ))
      (𝓝[>] 0) (𝓝 (1 / (2 * r) * ∑ m ∈ range (2 * r), cexp (π * I * m ^ 2 / (2 * r)))) := by
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun m _ => ?_)
  have h := (Complex.continuous_ofReal.tendsto 1).comp
    ((tendsto_cosKernel_atTop ((m : ℝ) / (2 * r) : ℝ)).comp (tendsto_inv_scale hr))
  simpa using h.const_mul (cexp (π * I * m ^ 2 / (2 * r)))

lemma jacobiTheta₂_add_two_mul (z τ : ℂ) (k : ℕ) : jacobiTheta₂ z (τ + 2 * k) = jacobiTheta₂ z τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show τ + 2 * ((k + 1 : ℕ) : ℂ) = (τ + 2 * k) + 2 by push_cast; ring, jacobiTheta₂_add_right, ih]

lemma cpow_ne_zero' {x : ℂ} (hx : x ≠ 0) (y : ℂ) : x ^ y ≠ 0 := by
  rw [cpow_def_of_ne_zero hx]; exact Complex.exp_ne_zero _

lemma ofReal_mul_cpow_half {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0) :
    ((ε : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt ε : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hε' hz), cpow_def_of_ne_zero hz, log_ofReal_mul hε hz,
    add_mul, Complex.exp_add, Real.sqrt_eq_rpow, ofReal_cpow hε.le, cpow_def_of_ne_zero hε',
    ofReal_log hε.le]
  push_cast
  ring_nf

/-- Second side, from the functional equation twice:
`√ε θ(τ_ε) = θ(σ_ε) / ((-iτ_ε)^{1/2} (2r/τ_ε)^{1/2})`. -/
lemma sqrt_mul_jacobiTheta_eq_right {r : ℕ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt ε : ℂ) * jacobiTheta (tauE r ε) =
      jacobiTheta (sigmaE r ε) / ((-I * tauE r ε) ^ (1 / 2 : ℂ) * (2 * r / tauE r ε) ^ (1 / 2 : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hτ := tauE_ne_zero r hε
  have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have hs : (Real.sqrt ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  set τ := tauE r ε with hτdef
  set w : ℂ := 2 * r * I * ε / τ with hwdef
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr0) I_ne_zero) hε0) hτ
  have hw : w = -1 / τ + 2 * r := by
    rw [hwdef, eq_comm, div_add' _ _ _ hτ, hτdef]
    unfold tauE
    congr 1
    field_simp
    ring
  have hσ : -1 / w = sigmaE r ε := by
    rw [div_eq_iff hw0, hwdef, mul_div_assoc', eq_div_iff hτ, hτdef]
    unfold sigmaE tauE
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  have hIw : -I * w = (ε : ℂ) * (2 * r / τ) := by
    rw [hwdef]
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  have hz : (2 * r / τ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hr0) hτ
  have fe1 := jacobiTheta₂_functional_equation 0 τ
  have fe2 := jacobiTheta₂_functional_equation 0 w
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at fe1 fe2
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂, fe1,
    ← jacobiTheta₂_add_two_mul 0 (-1 / τ) r, ← hw, fe2, hσ, hIw, ofReal_mul_cpow_half hε hz]
  have h1 := cpow_ne_zero' (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ) (1 / 2 : ℂ)
  have h2 := cpow_ne_zero' hz (1 / 2 : ℂ)
  field_simp

lemma tendsto_tauE (r : ℕ) : Tendsto (tauE r) (𝓝[>] 0) (𝓝 (1 / (2 * r))) := by
  have h : Continuous (tauE r) := by
    unfold tauE; fun_prop
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [tauE] using this

lemma tendsto_jacobiTheta_sigmaE {r : ℕ} (hr : r ≠ 0) :
    Tendsto (fun ε => jacobiTheta (sigmaE r ε)) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT := tendsto_inv_scale hr
  have hE : Tendsto (fun ε : ℝ => Real.exp (-π * (1 / ((2 * r) ^ 2 * ε)))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hg : Tendsto (fun ε : ℝ => 2 / (1 - Real.exp (-π * (1 / ((2 * r) ^ 2 * ε)))) *
      Real.exp (-π * (1 / ((2 * r) ^ 2 * ε)))) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (2 : ℝ)).div (tendsto_const_nhds.sub hE) (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul hE
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hpos : 0 < (sigmaE r ε).im := by
    rw [sigmaE_im]; have : (0 : ℝ) < ε := hε; positivity
  have := norm_jacobiTheta_sub_one_le hpos
  rwa [sigmaE_im] at this

/-- `(x²)^{1/2} = x` when `Re x > 0`. -/
lemma sq_cpow_half {x : ℂ} (hx : 0 < x.re) : (x ^ 2) ^ (1 / 2 : ℂ) = x := by
  have h := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  rw [abs_lt] at h
  have := pow_cpow_nat_inv (x := x) (n := 2) two_ne_zero (by push_cast; linarith [h.1])
    (by push_cast; linarith [h.2])
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at this

/-- **Gauss's quadratic sum.** For every `r ≥ 1`, `Σ_{m < 2r} e^{iπ m²/(2r)} = (1 + i)√r`. -/
theorem sum_range_exp_sq_eq {r : ℕ} (hr : 1 ≤ r) :
    ∑ m ∈ range (2 * r), cexp (π * I * m ^ 2 / (2 * r)) = (1 + I) * (Real.sqrt r : ℂ) := by
  have hr' : r ≠ 0 := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
  set S := ∑ m ∈ range (2 * r), cexp (π * I * m ^ 2 / (2 * r))
  set s : ℂ := (Real.sqrt r : ℂ) with hsdef
  have hs2 : s ^ 2 = r := by
    rw [hsdef, ← ofReal_pow, Real.sq_sqrt hrR.le]; norm_cast
  have hs0 : s ≠ 0 := by
    rw [hsdef]; exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrR).ne'
  -- the two limits of `√ε θ(τ_ε)`
  have L1 : Tendsto (fun ε : ℝ => (Real.sqrt ε : ℂ) * jacobiTheta (tauE r ε)) (𝓝[>] 0)
      (𝓝 (1 / (2 * r) * S)) := by
    refine (tendsto_left hr').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sqrt_mul_jacobiTheta_eq_left hr' hε).symm
  have hA : Tendsto (fun ε => (-I * tauE r ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((-I * (1 / (2 * r))) ^ (1 / 2 : ℂ))) := by
    refine ((continuousAt_cpow_const ?_).tendsto).comp ((tendsto_tauE r).const_mul (-I))
    rw [mem_slitPlane_iff]; right
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    have : (1 / (2 * (r : ℂ))).re = 1 / (2 * r) := by
      rw [show (1 / (2 * (r : ℂ))) = ((1 / (2 * r) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [this]
    have : (0 : ℝ) < 1 / (2 * r) := by positivity
    intro h; linarith
  have hB : Tendsto (fun ε => (2 * r / tauE r ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((2 * r / (1 / (2 * r))) ^ (1 / 2 : ℂ))) := by
    refine ((continuousAt_cpow_const ?_).tendsto).comp
      (tendsto_const_nhds.div (tendsto_tauE r) (by simp [hr0]))
    rw [mem_slitPlane_iff]; left
    rw [show (2 * (r : ℂ) / (1 / (2 * r))) = (((2 * r) ^ 2 : ℝ) : ℂ) by field_simp; push_cast; ring, ofReal_re]
    positivity
  have hA0 : (-I * (1 / (2 * (r : ℂ)))) ^ (1 / 2 : ℂ) = (1 - I) / (2 * s) := by
    have hre : 0 < ((1 - I) / (2 * s)).re := by
      rw [show (1 - I) / (2 * s) = ((1 / (2 * Real.sqrt r) : ℝ) : ℂ) * (1 - I) by rw [hsdef]; push_cast; ring,
        re_ofReal_mul]
      simp only [sub_re, one_re, I_re, sub_zero, mul_one]
      have : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrR
      positivity
    rw [← sq_cpow_half hre, div_pow, mul_pow, hs2]
    congr 1
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  have hB0 : (2 * r / (1 / (2 * (r : ℂ)))) ^ (1 / 2 : ℂ) = 2 * r := by
    have hre : 0 < (2 * (r : ℂ)).re := by
      rw [show (2 * (r : ℂ)) = ((2 * r : ℝ) : ℂ) by push_cast; ring, ofReal_re]; positivity
    conv_rhs => rw [← sq_cpow_half hre]
    congr 1
    field_simp
  have L2 : Tendsto (fun ε : ℝ => (Real.sqrt ε : ℂ) * jacobiTheta (tauE r ε)) (𝓝[>] 0)
      (𝓝 (1 / ((1 - I) / (2 * s) * (2 * r)))) := by
    have hden : (1 - I) / (2 * s) * (2 * r) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero ?_ (mul_ne_zero two_ne_zero hs0)) (mul_ne_zero two_ne_zero hr0)
      intro h; have := congrArg Complex.im h; simp at this
    have := (tendsto_jacobiTheta_sigmaE hr').div (hA.mul hB) (by rwa [hA0, hB0])
    rw [hA0, hB0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sqrt_mul_jacobiTheta_eq_right hr' hε).symm
  have key := tendsto_nhds_unique L1 L2
  have h1I : (1 - I) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  field_simp at key
  linear_combination ((1 + I) / 2) * key + (S / 2) * I_sq

end Lightlike.TV.GaussSum
