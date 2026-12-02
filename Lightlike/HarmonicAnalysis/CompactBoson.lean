import Mathlib
import Lightlike.HarmonicAnalysis.ThetaFunctions
import Lightlike.HarmonicAnalysis.EtaModular

/-!
# The compact boson: modular invariance of the momentum–winding partition function, and T-duality

Units of Ginsparg (arXiv:hep-th/9108028, §8.1, eq. (8.7)): `p_{L,R} = m/(2r) ± n r` and
`Z(r, τ) = |η(τ)|^{-2} Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2}`, `q = e^{2πiτ}` (`compactBosonZ`).

* `compactBosonZ_add_one`: `Z` is invariant under `τ ↦ τ + 1` (`p_L² - p_R² = 2mn`).
* `compactBosonZ_S`: `Z` is invariant under `τ ↦ -1/τ`. Poisson summation in the momentum (the functional equation of
  `jacobiTheta₂`, `inner_poisson`) gives the Lagrangian form `Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2} =
  √(2r²/Im τ) Σ_{n,k} e^{-2πr²|k - nτ|²/Im τ}` (`bosonLattice_eq`), whose Gaussian sum is invariant under
  `(n, k) ↦ (-k, n)` (`tsum_gaussL_S`), and `|η(-1/τ)|² = |τ| |η(τ)|²` (`eta_S`).
* `compactBosonZ_dual`: T-duality `r ↔ 1/(2r)`, which in the radius `R = √2 r` (the units with `α′ = 2`) is `R ↔ 1/R`.
* `bosonMomentumZ_not_S`: without the winding sum the partition function is not invariant under `τ ↦ -1/τ`.
-/

open Complex Real

noncomputable section

namespace Lightlike.HarmonicAnalysis

/-- The left momentum `p_L = m/(2r) + n r`. -/
def pL (r : ℝ) (m n : ℤ) : ℝ := m / (2 * r) + n * r

/-- The right momentum `p_R = m/(2r) - n r`. -/
def pR (r : ℝ) (m n : ℤ) : ℝ := m / (2 * r) - n * r

/-- The term `q^{p_L²/2} q̄^{p_R²/2}` with `q = e^{2πiτ}`. -/
def bosonTerm (r : ℝ) (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (π * I * (τ * (pL r p.1 p.2 : ℂ) ^ 2 - (starRingEnd ℂ) τ * (pR r p.1 p.2 : ℂ) ^ 2))

lemma bosonTerm_eq {r : ℝ} (hr : r ≠ 0) (τ : ℂ) (m n : ℤ) :
    bosonTerm r τ (m, n) =
      ((Real.exp (-2 * π * τ.im * ((m : ℝ) ^ 2 / (4 * r ^ 2) + (n : ℝ) ^ 2 * r ^ 2)) : ℝ) : ℂ) *
        cexp (2 * π * I * τ.re * m * n) := by
  rw [ofReal_exp, ← Complex.exp_add]
  unfold bosonTerm pL pR
  congr 1
  conv_lhs => rw [← Complex.re_add_im τ]
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The terms are invariant under `τ ↦ τ + 1`: `p_L² - p_R² = 2mn`. -/
lemma bosonTerm_add_one {r : ℝ} (hr : r ≠ 0) (τ : ℂ) (p : ℤ × ℤ) : bosonTerm r (τ + 1) p = bosonTerm r τ p := by
  obtain ⟨m, n⟩ := p
  rw [bosonTerm_eq hr, bosonTerm_eq hr]
  simp only [add_im, one_im, add_zero, add_re, one_re]
  congr 1
  rw [show 2 * π * I * ((τ.re + 1 : ℝ) : ℂ) * m * n = 2 * π * I * τ.re * m * n + ((m * n : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The Gaussian `e^{-2π r² |k - nτ|²/Im τ}` of the Lagrangian form of the lattice sum. -/
def gaussL (r : ℝ) (τ : ℂ) (p : ℤ × ℤ) : ℝ :=
  Real.exp (-2 * π * r ^ 2 * Complex.normSq ((p.2 : ℂ) - p.1 * τ) / τ.im)

lemma bosonTerm_eq_theta_term {r : ℝ} (hr : r ≠ 0) (τ : ℂ) (m n : ℤ) :
    bosonTerm r τ (m, n) = ((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) *
      jacobiTheta₂_term m (τ.re * n) (I * τ.im / (2 * r ^ 2)) := by
  rw [bosonTerm_eq hr, jacobiTheta₂_term, ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma hasSum_bosonTerm_inner {r : ℝ} (hr : r ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    HasSum (fun m : ℤ => bosonTerm r τ (m, n)) (((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) *
      jacobiTheta₂ (τ.re * n) (I * τ.im / (2 * r ^ 2))) := by
  have hT : 0 < (I * τ.im / (2 * r ^ 2)).im := by
    have : (I * (τ.im : ℂ) / (2 * (r : ℂ) ^ 2)).im = τ.im / (2 * r ^ 2) := by
      rw [show (2 * (r : ℂ) ^ 2) = ((2 * r ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp
    rw [this]; positivity
  simp only [bosonTerm_eq_theta_term hr]
  exact (hasSum_jacobiTheta₂_term _ hT).mul_left _

lemma cpow_half_of_real_pos {x : ℝ} (hx : 0 < x) : ((x : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx.le, Real.sqrt_eq_rpow]

/-- **Poisson summation in the momentum** (the functional equation of `jacobiTheta₂`): the inner sum over the momenta
`m` at fixed winding `n` is `√(2r²/Im τ)` times the sum over `k` of `e^{-2π r² |k - nτ|²/Im τ}`. -/
lemma inner_poisson {r : ℝ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    ((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) *
      jacobiTheta₂ (τ.re * n) (I * τ.im / (2 * r ^ 2)) =
    ((Real.sqrt (2 * r ^ 2 / τ.im) : ℝ) : ℂ) * ∑' k : ℤ, ((gaussL r τ (n, k) : ℝ) : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [jacobiTheta₂_functional_equation]
  have hw : -I * (I * τ.im / (2 * r ^ 2)) = ((τ.im / (2 * r ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hw, cpow_half_of_real_pos (by positivity)]
  unfold jacobiTheta₂
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext k
  unfold jacobiTheta₂_term gaussL
  have hs : Real.sqrt (2 * r ^ 2 / τ.im) = (Real.sqrt (τ.im / (2 * r ^ 2)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hs]
  have hsq : Real.sqrt (τ.im / (2 * r ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [ofReal_exp, ofReal_exp, ofReal_inv]
  field_simp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.normSq_apply]
  simp only [sub_re, intCast_re, mul_re, intCast_im, sub_im, mul_im, zero_mul, sub_zero]
  push_cast
  field_simp
  ring_nf

lemma summable_gauss {a : ℝ} (ha : 0 < a) : Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) := by
  have hT : 0 < (I * ((a / π : ℝ) : ℂ)).im := by simp; positivity
  have h := (summable_norm_iff (E := ℂ)).2 ((summable_jacobiTheta₂_term_iff 0 _).2 hT)
  refine h.congr fun m => ?_
  rw [norm_jacobiTheta₂_term]
  simp only [mul_im, I_re, ofReal_re, I_im, ofReal_im, mul_zero, sub_zero, one_mul, zero_im]
  congr 1; field_simp; ring

lemma norm_bosonTerm {r : ℝ} (hr : r ≠ 0) (τ : ℂ) (p : ℤ × ℤ) :
    ‖bosonTerm r τ p‖ = Real.exp (-(π * τ.im / (2 * r ^ 2)) * (p.1 : ℝ) ^ 2) *
      Real.exp (-(2 * π * τ.im * r ^ 2) * (p.2 : ℝ) ^ 2) := by
  obtain ⟨m, n⟩ := p
  rw [bosonTerm_eq hr, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, zero_mul, I_im, mul_one,
    intCast_re, intCast_im, neg_mul, zero_add, mul_im, add_zero]
  field_simp
  ring

lemma summable_bosonTerm {r : ℝ} (hr : r ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) : Summable (bosonTerm r τ) := by
  refine Summable.of_norm ?_
  simp only [norm_bosonTerm hr]
  exact summable_mul_of_summable_norm (f := fun m : ℤ => Real.exp (-(π * τ.im / (2 * r ^ 2)) * (m : ℝ) ^ 2))
    (g := fun n : ℤ => Real.exp (-(2 * π * τ.im * r ^ 2) * (n : ℝ) ^ 2))
    ((summable_gauss (by positivity)).norm) ((summable_gauss (by positivity)).norm)

section Lagrangian

variable {r : ℝ} {τ : ℂ}

/-- The parameter `I Im τ/(2r²)` of the momentum sum as a `jacobiTheta₂`. -/
def bT (r : ℝ) (τ : ℂ) : ℂ := I * τ.im / (2 * r ^ 2)

lemma bT_im (hr : 0 < r) : (bT r τ).im = τ.im / (2 * r ^ 2) := by
  unfold bT
  rw [show (2 * (r : ℂ) ^ 2) = ((2 * r ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp

lemma neg_inv_bT_im (hr : 0 < r) (hτ : 0 < τ.im) : 0 < (-1 / bT r τ).im := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have : -1 / bT r τ = I * ((2 * r ^ 2 / τ.im : ℝ) : ℂ) := by
    unfold bT; push_cast; field_simp; ring_nf; rw [Complex.I_sq]
  rw [this, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add]
  exact div_pos (by positivity) hτ

/-- The Gaussian of the Lagrangian form as a `jacobiTheta₂` term after Poisson summation. -/
lemma gaussL_eq_term (hr : 0 < r) (hτ : 0 < τ.im) (n k : ℤ) :
    ((gaussL r τ (n, k) : ℝ) : ℂ) = ((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) *
      cexp (-π * I * (τ.re * n) ^ 2 / bT r τ) * jacobiTheta₂_term k (τ.re * n / bT r τ) (-1 / bT r τ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  unfold gaussL jacobiTheta₂_term bT
  rw [ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.normSq_apply]
  simp only [sub_re, intCast_re, mul_re, intCast_im, sub_im, mul_im, zero_mul, sub_zero]
  push_cast
  field_simp
  ring_nf

lemma hasSum_gaussL_inner (hr : 0 < r) (hτ : 0 < τ.im) (n : ℤ) :
    HasSum (fun k : ℤ => ((gaussL r τ (n, k) : ℝ) : ℂ))
      (((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) * cexp (-π * I * (τ.re * n) ^ 2 / bT r τ) *
        jacobiTheta₂ (τ.re * n / bT r τ) (-1 / bT r τ)) := by
  simp only [gaussL_eq_term hr hτ]
  exact (hasSum_jacobiTheta₂_term _ (neg_inv_bT_im hr hτ)).mul_left _

lemma summable_gaussL_inner (hr : 0 < r) (hτ : 0 < τ.im) (n : ℤ) : Summable (fun k : ℤ => gaussL r τ (n, k)) :=
  Complex.summable_ofReal.1 (hasSum_gaussL_inner hr hτ n).summable

/-- The inner Gaussian sum is `√(Im τ/(2r²))` times the inner momentum sum (`inner_poisson`). -/
lemma tsum_gaussL_inner (hr : 0 < r) (hτ : 0 < τ.im) (n : ℤ) :
    ((∑' k : ℤ, gaussL r τ (n, k) : ℝ) : ℂ) = ((Real.sqrt (τ.im / (2 * r ^ 2)) : ℝ) : ℂ) *
      (((Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) : ℝ) : ℂ) * jacobiTheta₂ (τ.re * n) (bT r τ)) := by
  have h := inner_poisson hr hτ n
  rw [Complex.ofReal_tsum]
  unfold bT
  rw [h, ← mul_assoc, ← ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm,
    show τ.im * (2 * r ^ 2) / (2 * r ^ 2 * τ.im) = 1 by field_simp, Real.sqrt_one, ofReal_one, one_mul]

lemma summable_gaussL (hr : 0 < r) (hτ : 0 < τ.im) : Summable (gaussL r τ) := by
  have h0 : 0 ≤ gaussL r τ := fun p => (Real.exp_pos _).le
  refine (summable_prod_of_nonneg h0).2 ⟨summable_gaussL_inner hr hτ, ?_⟩
  set C := ∑' m : ℤ, Real.exp (-(π * τ.im / (2 * r ^ 2)) * (m : ℝ) ^ 2)
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun k => h0 _) (fun n => ?_)
    ((summable_gauss (a := 2 * π * τ.im * r ^ 2) (by positivity)).mul_left (Real.sqrt (τ.im / (2 * r ^ 2)) * C))
  have hT := (summable_jacobiTheta₂_term_iff (τ.re * n : ℂ) (bT r τ)).2 (by rw [bT_im hr]; positivity)
  have hnorm := (summable_norm_iff (E := ℂ)).2 hT
  have hle : ‖jacobiTheta₂ (τ.re * n) (bT r τ)‖ ≤ C := by
    unfold jacobiTheta₂
    refine (norm_tsum_le_tsum_norm hnorm).trans (le_of_eq ?_)
    congr 1; funext m
    rw [norm_jacobiTheta₂_term, bT_im hr]
    simp only [mul_im, ofReal_re, intCast_im, mul_zero, ofReal_im, intCast_re, zero_mul, add_zero]
    congr 1; ring
  have hsum := congrArg (‖·‖) (tsum_gaussL_inner hr hτ n)
  simp only [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun k => h0 _), norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le] at hsum
  rw [hsum]
  have hs := Real.sqrt_nonneg (τ.im / (2 * r ^ 2))
  calc Real.sqrt (τ.im / (2 * r ^ 2)) * (Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) *
        ‖jacobiTheta₂ (τ.re * n) (bT r τ)‖)
      ≤ Real.sqrt (τ.im / (2 * r ^ 2)) * (Real.exp (-2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2) * C) := by gcongr
    _ = Real.sqrt (τ.im / (2 * r ^ 2)) * C * Real.exp (-(2 * π * τ.im * r ^ 2) * (n : ℝ) ^ 2) := by
        rw [show -2 * π * τ.im * (n : ℝ) ^ 2 * r ^ 2 = -(2 * π * τ.im * r ^ 2) * (n : ℝ) ^ 2 by ring]; ring

end Lagrangian

/-- The momentum–winding sum `Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2}`. -/
def bosonLattice (r : ℝ) (τ : ℂ) : ℂ := ∑' p : ℤ × ℤ, bosonTerm r τ p

/-- **The lattice sum in Lagrangian form**: `Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2} = √(2r²/Im τ) Σ_{n,k} e^{-2πr²|k - nτ|²/Im τ}`,
by Poisson summation in the momentum. -/
theorem bosonLattice_eq {r : ℝ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) :
    bosonLattice r τ = ((Real.sqrt (2 * r ^ 2 / τ.im) : ℝ) : ℂ) * ((∑' p, gaussL r τ p : ℝ) : ℂ) := by
  have hs := summable_bosonTerm hr.ne' hτ
  unfold bosonLattice
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  rw [Summable.tsum_prod' (f := fun p : ℤ × ℤ => bosonTerm r τ ((Equiv.prodComm ℤ ℤ) p))
    ((Equiv.prodComm ℤ ℤ).summable_iff.2 hs) (fun n => (hasSum_bosonTerm_inner hr.ne' hτ n).summable)]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  simp only [fun n => (hasSum_bosonTerm_inner hr.ne' hτ n).tsum_eq, fun n => inner_poisson hr hτ n]
  rw [tsum_mul_left, Summable.tsum_prod' (summable_gaussL hr hτ) (summable_gaussL_inner hr hτ), Complex.ofReal_tsum]
  congr 1; congr 1; funext n; rw [Complex.ofReal_tsum]

lemma neg_inv_im (τ : ℂ) : (-1 / τ).im = τ.im / Complex.normSq τ := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]

/-- Under `τ ↦ -1/τ` the Gaussian of `(n, k)` becomes that of `(-k, n)`. -/
lemma gaussL_S {r : ℝ} {τ : ℂ} (hτ : 0 < τ.im) (n k : ℤ) : gaussL r (-1 / τ) (n, k) = gaussL r τ (-k, n) := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hN : Complex.normSq τ ≠ 0 := (Complex.normSq_pos.2 hτ0).ne'
  unfold gaussL
  congr 1
  simp only
  rw [neg_inv_im, show ((k : ℂ) - n * (-1 / τ)) = ((n : ℂ) - ((-k : ℤ) : ℂ) * τ) / τ by push_cast; field_simp; ring,
    Complex.normSq_div]
  have hy : τ.im ≠ 0 := hτ.ne'
  field_simp

/-- The rotation `(n, k) ↦ (-k, n)` of `ℤ²`. -/
def rotZ2 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- **The Lagrangian Gaussian sum is invariant under `τ ↦ -1/τ`.** -/
theorem tsum_gaussL_S {r : ℝ} {τ : ℂ} (hτ : 0 < τ.im) : ∑' p, gaussL r (-1 / τ) p = ∑' p, gaussL r τ p := by
  rw [← rotZ2.tsum_eq (gaussL r τ)]
  congr 1; funext p
  obtain ⟨n, k⟩ := p
  rw [gaussL_S hτ]; rfl

/-- **`Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2}` picks up `|τ|` under `τ ↦ -1/τ`.** -/
theorem bosonLattice_S {r : ℝ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) :
    bosonLattice r (-1 / τ) = (‖τ‖ : ℂ) * bosonLattice r τ := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_inv_im]; exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  rw [bosonLattice_eq hr hτ', bosonLattice_eq hr hτ, tsum_gaussL_S hτ, neg_inv_im, ← mul_assoc]
  congr 1
  rw [← ofReal_mul]; congr 1
  rw [show 2 * r ^ 2 / (τ.im / Complex.normSq τ) = Complex.normSq τ * (2 * r ^ 2 / τ.im) by
    field_simp, Real.sqrt_mul (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **The partition function of the compact boson** of radius `r` (units of Ginsparg §8.1: `p_{L,R} = m/(2r) ± n r`):
`Z(r, τ) = |η(τ)|^{-2} Σ_{m,n} q^{p_L²/2} q̄^{p_R²/2}`, `q = e^{2πiτ}`. -/
def compactBosonZ (r : ℝ) (τ : ℂ) : ℂ := bosonLattice r τ / ((‖ModularForm.eta τ‖ ^ 2 : ℝ) : ℂ)

lemma norm_eta_add_one (τ : ℂ) : ‖ModularForm.eta (τ + 1)‖ = ‖ModularForm.eta τ‖ := by
  rw [eta_add_one, norm_mul, show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma norm_sq_eta_S {τ : ℂ} (hτ : 0 < τ.im) :
    ‖ModularForm.eta (-1 / τ)‖ ^ 2 = ‖τ‖ * ‖ModularForm.eta τ‖ ^ 2 := by
  rw [eta_S hτ, norm_mul, mul_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num [norm_mul]

/-- **The compact boson is invariant under `τ ↦ τ + 1`.** -/
theorem compactBosonZ_add_one {r : ℝ} (hr : r ≠ 0) (τ : ℂ) : compactBosonZ r (τ + 1) = compactBosonZ r τ := by
  unfold compactBosonZ bosonLattice
  simp only [bosonTerm_add_one hr, norm_eta_add_one]

/-- **The compact boson is invariant under `τ ↦ -1/τ`.** -/
theorem compactBosonZ_S {r : ℝ} (hr : 0 < r) {τ : ℂ} (hτ : 0 < τ.im) :
    compactBosonZ r (-1 / τ) = compactBosonZ r τ := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hn : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hτ0)
  unfold compactBosonZ
  rw [bosonLattice_S hr hτ, norm_sq_eta_S hτ, ofReal_mul]
  rw [mul_div_mul_left _ _ hn]

/-- **T-duality** `r ↔ 1/(2r)`: `p_L(1/(2r); m, n) = p_L(r; n, m)` and `p_R(1/(2r); m, n) = -p_R(r; n, m)`. In the radius
`R = √2 r` (the units with `α′ = 2`) this is `R ↔ 1/R`. -/
theorem compactBosonZ_dual {r : ℝ} (hr : r ≠ 0) (τ : ℂ) : compactBosonZ (1 / (2 * r)) τ = compactBosonZ r τ := by
  unfold compactBosonZ bosonLattice
  congr 1
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  congr 1; funext p
  obtain ⟨m, n⟩ := p
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, bosonTerm, pL, pR]
  congr 1
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp
  ring


/-- **The compact boson without the winding sum** (only `n = 0`): `|η|^{-2} Σ_m q^{p²/2} q̄^{p²/2}`, `p = m/(2r)`. -/
def bosonMomentumZ (r : ℝ) (τ : ℂ) : ℂ :=
  (∑' m : ℤ, bosonTerm r τ (m, 0)) / ((‖ModularForm.eta τ‖ ^ 2 : ℝ) : ℂ)

lemma tsum_bosonTerm_zero {r : ℝ} (hr : r ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' m : ℤ, bosonTerm r τ (m, 0) = jacobiTheta (bT r τ) := by
  rw [(hasSum_bosonTerm_inner hr hτ 0).tsum_eq, jacobiTheta_eq_jacobiTheta₂]
  simp [bT]

lemma jacobiTheta_I_mul_re_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ (jacobiTheta (I * t)).re := by
  have hT : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hs := (hasSum_jacobiTheta₂_term 0 hT)
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n 0 (I * t) = ((Real.exp (-π * t * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n; unfold jacobiTheta₂_term; rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp only [hterm] at hs
  have hr := Complex.hasSum_re hs
  simp only [Complex.ofReal_re] at hr
  have := le_hasSum hr 0 (fun n _ => (Real.exp_pos _).le)
  rw [jacobiTheta_eq_jacobiTheta₂]
  simpa using this

/-- **Without the winding sum the partition function is not invariant under `τ ↦ -1/τ`**: at the self-dual radius
`r = 1/√2` and `τ = 4i`, `Z_mom(-1/τ) = Z_mom(τ)/2 ≠ Z_mom(τ)`. Exact: `θ₃(i/4) = 2 θ₃(4i)`, `|η(i/4)|² = 4 |η(4i)|²`,
and `θ₃(4i) ≥ 1`. -/
theorem bosonMomentumZ_not_S :
    bosonMomentumZ (1 / Real.sqrt 2) (-1 / (4 * I)) ≠ bosonMomentumZ (1 / Real.sqrt 2) (4 * I) := by
  have hr : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hτ : 0 < (4 * I : ℂ).im := by simp
  have hτ' : 0 < (-1 / (4 * I) : ℂ).im := by rw [neg_inv_im]; exact div_pos hτ (by simp [Complex.normSq_apply])
  have hb1 : bT (1 / Real.sqrt 2) (4 * I) = 4 * I := by
    unfold bT; rw [show (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 1 / 2 by
      rw [← ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring]; simp; ring
  have hq : (-1 / (4 * I) : ℂ) = I / 4 := by
    field_simp; ring_nf; rw [Complex.I_sq]
  have hb2 : bT (1 / Real.sqrt 2) (-1 / (4 * I)) = -1 / (4 * I) := by
    unfold bT; rw [show (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 1 / 2 by
      rw [← ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring, hq]
    simp; ring
  unfold bosonMomentumZ
  rw [tsum_bosonTerm_zero hr hτ, tsum_bosonTerm_zero hr hτ', hb1, hb2, ← theta3_eq_jacobiTheta,
    ← theta3_eq_jacobiTheta, theta3_S hτ, norm_sq_eta_S hτ]
  have hsq : (-I * (4 * I)) ^ (1 / 2 : ℂ) = 2 := by
    rw [show -I * (4 * I) = ((4 : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      cpow_half_of_real_pos (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; push_cast; ring
  have hn4 : ‖(4 * I : ℂ)‖ = 4 := by simp
  rw [hsq, hn4]
  have hθ : theta3 (4 * I) ≠ 0 := by
    intro h
    have := jacobiTheta_I_mul_re_ge_one (t := 4) (by norm_num)
    rw [← theta3_eq_jacobiTheta, show (I * ((4 : ℝ) : ℂ)) = 4 * I by push_cast; ring, h] at this
    simp at this; linarith
  have hη : ‖ModularForm.eta (4 * I)‖ ≠ 0 := norm_ne_zero_iff.2 (ModularForm.eta_ne_zero hτ)
  have hη' : ((‖ModularForm.eta (4 * I)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hη
  intro h
  push_cast at h
  field_simp at h
  norm_num at h

end Lightlike.HarmonicAnalysis
