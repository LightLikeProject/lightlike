import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.KKL2
import Lightlike.Lorentz.SL2RPlancherel.BoxCharacter

/-!
# The `K × K` decomposition of `L²(SL(2,ℝ))` is onto

`kkIso : L²(SL(2,ℝ)) → ℓ²(ℤ², L²(0, ∞))` is a linear isometry whose components with `m₀ - m₁` odd vanish
(`kkL2_eq_zero_of_odd`: `-1 = k_π` acts on both sides).  Here its range is shown to be all of the rest
(`kkIso_surjective`): every `v ∈ ℓ²(ℤ², L²(0, ∞))` with `v_m = 0` for `m₀ - m₁` odd is `kkIso F`.

The test functions.  For `g = [[a, b], [c, d]]` let `z(g) = (a + d) + i(b - c)` and `w(g) = (a - d) - i(b + c)`
(`cartanZ`, `cartanW`).  On the Cartan form `g = k_α a(ξ) k_θ` they are `z = 2 cosh(ξ/2) e^{i(α+θ)}` and
`w = 2 sinh(ξ/2) e^{i(α-θ)}` (`cartanZ_kak`, `cartanW_kak`), and `|z|² = |w|² + 4` (`normSq_cartanZ`).  For integers
`s, d` and a smooth function `φ` with compact support in `(0, ∞)`, the function
`f(g) = (z/|z|)^s (w/|w|)^d φ(2 arsinh(|w|/2))` (`kkTest`) is continuous (it vanishes near `w = 0`), and on
`k_α a(ξ) k_θ`, `ξ > 0`, it is `e^{i((s+d)α + (s-d)θ)} φ(ξ)`.  So its only `K × K` component is `m = (s+d, s-d)`, equal to
`φ` (`kkCoeff_kkTest`), and it is square integrable.  An element of `ℓ²(ℤ², L²(0, ∞))` orthogonal to the range is
orthogonal to every `√(sinh ξ) φ(ξ)` in each component `m` with `m₀ - m₁` even, hence zero there, by the fundamental
lemma of the calculus of variations on `(0, ∞)`.
-/

open MeasureTheory Set Real Filter Topology Lightlike.Lorentz.SL2R
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- **The first Cartan coordinate** `z(g) = (a + d) + i(b - c)` of `g = [[a, b], [c, d]]`. -/
def cartanZ (g : SL2R) : ℂ := ⟨g 0 0 + g 1 1, g 0 1 - g 1 0⟩

/-- **The second Cartan coordinate** `w(g) = (a - d) - i(b + c)` of `g = [[a, b], [c, d]]`. -/
def cartanW (g : SL2R) : ℂ := ⟨g 0 0 - g 1 1, -(g 0 1 + g 1 0)⟩

lemma continuous_entrySL (i j : Fin 2) : Continuous fun g : SL2R => (g : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  continuous_subtype_val.matrix_elem i j

lemma continuous_cartanZ : Continuous cartanZ := by
  have h : cartanZ = fun g : SL2R => ((g 0 0 + g 1 1 : ℝ) : ℂ) + ((g 0 1 - g 1 0 : ℝ) : ℂ) * Complex.I := by
    funext g; apply Complex.ext <;> simp [cartanZ]
  rw [h]
  have e := continuous_entrySL
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  fun_prop

lemma continuous_cartanW : Continuous cartanW := by
  have h : cartanW = fun g : SL2R => ((g 0 0 - g 1 1 : ℝ) : ℂ) + ((-(g 0 1 + g 1 0) : ℝ) : ℂ) * Complex.I := by
    funext g; apply Complex.ext <;> simp [cartanW]
  rw [h]
  have e := continuous_entrySL
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  fun_prop

/-- `|z|² = |w|² + 4`, from `det g = 1`. -/
lemma normSq_cartanZ (g : SL2R) : Complex.normSq (cartanZ g) = Complex.normSq (cartanW g) + 4 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  simp only [cartanZ, cartanW, Complex.normSq_mk]
  linear_combination 4 * hdet

lemma cartanZ_ne_zero (g : SL2R) : cartanZ g ≠ 0 := by
  intro h
  have := normSq_cartanZ g
  rw [h, map_zero] at this
  linarith [Complex.normSq_nonneg (cartanW g)]

/-- On `k_α a(ξ) k_θ`: `z = 2 cosh(ξ/2) e^{i(α+θ)}`. -/
lemma cartanZ_kak (α ξ θ : ℝ) :
    cartanZ (rot α * aR ξ * rot θ) = ((2 * Real.cosh (ξ / 2) : ℝ) : ℂ) * Complex.exp (((α + θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [cartanZ, aR, diagSL, Matrix.SpecialLinearGroup.coe_mul, coe_rot, coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] <;>
    rw [Real.cosh_eq, Real.cos_add, Real.sin_add, Real.exp_neg] <;> ring

/-- On `k_α a(ξ) k_θ`: `w = 2 sinh(ξ/2) e^{i(α-θ)}`. -/
lemma cartanW_kak (α ξ θ : ℝ) :
    cartanW (rot α * aR ξ * rot θ) = ((2 * Real.sinh (ξ / 2) : ℝ) : ℂ) * Complex.exp (((α - θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [cartanW, aR, diagSL, Matrix.SpecialLinearGroup.coe_mul, coe_rot, coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] <;>
    rw [Real.sinh_eq, Real.cos_sub, Real.sin_sub, Real.exp_neg] <;> ring

/-- **The test function of the `K × K` type `(s + d, s - d)` with radial profile `φ`**:
`f(g) = (z/|z|)^s (w/|w|)^d φ(2 arsinh(|w|/2))`. -/
def kkTest (s d : ℤ) (φ : ℝ → ℝ) (g : SL2R) : ℂ :=
  (cartanZ g / (‖cartanZ g‖ : ℂ)) ^ s * (cartanW g / (‖cartanW g‖ : ℂ)) ^ d *
    ((φ (2 * Real.arsinh (‖cartanW g‖ / 2)) : ℝ) : ℂ)

lemma norm_cartanZ_ne_zero (g : SL2R) : ((‖cartanZ g‖ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (norm_ne_zero_iff.2 (cartanZ_ne_zero g))

lemma continuous_kkTest (s d : ℤ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioi 0) :
    Continuous (kkTest s d φ) := by
  have hZ : Continuous fun g => (cartanZ g / (‖cartanZ g‖ : ℂ)) ^ s :=
    (continuous_cartanZ.div (Complex.continuous_ofReal.comp continuous_cartanZ.norm)
      norm_cartanZ_ne_zero).zpow₀ s fun g => Or.inl (div_ne_zero (cartanZ_ne_zero g) (norm_cartanZ_ne_zero g))
  have hΦ : Continuous fun g => ((φ (2 * Real.arsinh (‖cartanW g‖ / 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hφ.comp (continuous_const.mul
      (Real.continuous_arsinh.comp (continuous_cartanW.norm.div_const 2))))
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases hw : cartanW g = 0
  · have hopen : IsOpen {g' : SL2R | 2 * Real.arsinh (‖cartanW g'‖ / 2) ∉ tsupport φ} :=
      (isClosed_tsupport φ).isOpen_compl.preimage (continuous_const.mul
        (Real.continuous_arsinh.comp (continuous_cartanW.norm.div_const 2)))
    have hmem : g ∈ {g' : SL2R | 2 * Real.arsinh (‖cartanW g'‖ / 2) ∉ tsupport φ} := by
      intro h
      have := hs h
      simp [hw] at this
    have hev : kkTest s d φ =ᶠ[𝓝 g] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hmem] with g' hg'
      simp [kkTest, image_eq_zero_of_notMem_tsupport hg']
    exact continuousAt_const.congr hev.symm
  · have hwn : ((‖cartanW g‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hw)
    have hW : ContinuousAt (fun g => (cartanW g / (‖cartanW g‖ : ℂ)) ^ d) g :=
      (continuous_cartanW.continuousAt.div (Complex.continuous_ofReal.comp continuous_cartanW.norm).continuousAt
        hwn).zpow₀ d (Or.inl (div_ne_zero hw hwn))
    exact (hZ.continuousAt.mul hW).mul hΦ.continuousAt

lemma unit_of_pos_mul_exp {r : ℝ} (hr : 0 < r) (β : ℝ) :
    ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) / ((‖(r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)‖ : ℝ) : ℂ) =
      Complex.exp ((β : ℂ) * Complex.I) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_comm, mul_div_assoc, div_self (by exact_mod_cast hr.ne'), mul_one]

/-- **The test function on `k_α a(ξ) k_θ`**, `ξ > 0`: `e^{i((s+d)α + (s-d)θ)} φ(ξ)`. -/
lemma kkTest_kak (s d : ℤ) (φ : ℝ → ℝ) (α θ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    kkTest s d φ (rot α * aR ξ * rot θ) =
      Complex.exp ((((s + d : ℤ) : ℂ) * (α : ℂ) + ((s - d : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) * ((φ ξ : ℝ) : ℂ) := by
  have hc : 0 < 2 * Real.cosh (ξ / 2) := by positivity
  have hsn : 0 < 2 * Real.sinh (ξ / 2) := by have := Real.sinh_pos_iff.2 (half_pos hξ); positivity
  unfold kkTest
  rw [cartanZ_kak, cartanW_kak, unit_of_pos_mul_exp hc, unit_of_pos_mul_exp hsn]
  have harg : 2 * Real.arsinh (‖((2 * Real.sinh (ξ / 2) : ℝ) : ℂ) * Complex.exp (((α - θ : ℝ) : ℂ) * Complex.I)‖ / 2) = ξ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hsn.le,
      show 2 * Real.sinh (ξ / 2) / 2 = Real.sinh (ξ / 2) by ring, Real.arsinh_sinh]
    ring
  rw [harg, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The `K × K` components of the test function**: only `m = (s+d, s-d)`, equal to `φ`. -/
lemma kkCoeff_kkTest (s d : ℤ) (φ : ℝ → ℝ) (n : Fin 2 → ℤ) {ξ : ℝ} (hξ : 0 < ξ) :
    kkCoeff (kkTest s d φ) n ξ = if n = ![s + d, s - d] then ((φ ξ : ℝ) : ℂ) else 0 := by
  have h : ∀ x : Fin 2 → ℝ, Complex.exp (-(2 * π * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) *
      kkProfile (kkTest s d φ) ξ x =
      Complex.exp (-(2 * π * Complex.I * ∑ i, ((n - ![s + d, s - d]) i : ℂ) * (x i : ℂ))) * ((φ ξ : ℝ) : ℂ) := by
    intro x
    rw [kkProfile, kkTest_kak s d φ _ _ hξ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring
  rw [kkCoeff]
  simp_rw [h]
  rw [integral_mul_const, integral_box_char]
  by_cases hn : n = ![s + d, s - d]
  · simp [hn]
  · have : n - ![s + d, s - d] ≠ 0 := fun h => hn (sub_eq_zero.1 h)
    rw [ite_eq_right this, ite_eq_right hn, zero_mul]

section Range

variable {φ : ℝ → ℝ}

lemma tsum_norm_sq_kkCoeff_kkTest (s d : ℤ) (φ : ℝ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∑' n : Fin 2 → ℤ, ‖kkCoeff (kkTest s d φ) n ξ‖ ^ 2 = ‖((φ ξ : ℝ) : ℂ)‖ ^ 2 := by
  simp_rw [kkCoeff_kkTest s d φ _ hξ, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero]
  rw [tsum_ite_eq]

/-- **The test function is square integrable.** -/
lemma memLp_kkTest (s d : ℤ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    MemLp (kkTest s d φ) 2 haarR := by
  have hcont := continuous_kkTest s d hφ hs
  set h : ℝ → ℝ := fun ξ => Real.sinh ξ * ((2 * π) ^ 2 * ‖((φ ξ : ℝ) : ℂ)‖ ^ 2) with hh
  have hhc : Continuous h := by
    have : Continuous fun ξ => ((φ ξ : ℝ) : ℂ) := Complex.continuous_ofReal.comp hφ
    fun_prop
  have hhs : HasCompactSupport h := by
    have h1 : HasCompactSupport fun ξ => (2 * π) ^ 2 * ‖((φ ξ : ℝ) : ℂ)‖ ^ 2 :=
      (hc.comp_left (g := fun r : ℝ => (2 * π) ^ 2 * ‖(r : ℂ)‖ ^ 2) (by simp))
    exact h1.mul_left
  have hint : Integrable h := hhc.integrable_of_hasCompactSupport hhs
  have hlt : ∫⁻ g, ENNReal.ofReal (‖kkTest s d φ g‖ ^ 2) ∂haarR < ⊤ := by
    rw [lintegral_norm_sq_eq_kk hcont]
    calc ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh ξ) *
          ENNReal.ofReal ((2 * π) ^ 2 * ∑' n : Fin 2 → ℤ, ‖kkCoeff (kkTest s d φ) n ξ‖ ^ 2)
        = ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal (h ξ) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun ξ hξ => ?_)
          rw [tsum_norm_sq_kkCoeff_kkTest s d φ hξ, hh, ENNReal.ofReal_mul (Real.sinh_pos_iff.2 hξ).le]
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (h ξ) := setLIntegral_le_lintegral _ _
      _ < ⊤ := hint.lintegral_lt_top
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
  exact hlt

/-- `√(sinh ξ) φ(ξ)` as a vector of `L²(0, ∞)`. -/
lemma memLp_sqrtSinh_mul (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun ξ => ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((φ ξ : ℝ) : ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : Continuous fun ξ => ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((φ ξ : ℝ) : ℂ) := by
    have : Continuous fun ξ => ((φ ξ : ℝ) : ℂ) := Complex.continuous_ofReal.comp hφ
    fun_prop
  have h2 : HasCompactSupport fun ξ => ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((φ ξ : ℝ) : ℂ) :=
    (hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_left
  exact (h1.memLp_of_hasCompactSupport h2).restrict _

/-- **The `K × K` components of the test function in `L²(0, ∞)`**: `√(sinh ξ) φ(ξ)` at `m = (s+d, s-d)`, zero
elsewhere. -/
lemma kkL2_kkTest (s d : ℤ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (n : Fin 2 → ℤ) :
    kkL2 ((memLp_kkTest s d hφ hc hs).toLp _) n =
      if n = ![s + d, s - d] then (memLp_sqrtSinh_mul hφ hc).toLp _ else 0 := by
  rw [kkL2_toLp (continuous_kkTest s d hφ hs)]
  split_ifs with hn
  · refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    subst hn
    simp [kkSrc, kkCoeff_kkTest s d φ _ hξ]
  · rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    simp [kkSrc, kkCoeff_kkTest s d φ n hξ, hn]

lemma kkIso_apply_eq (F : Lp ℂ 2 haarR) (m : Fin 2 → ℤ) :
    (kkIso F : ∀ _ : Fin 2 → ℤ, L2Ioi) m = ((2 * π : ℝ) : ℂ) • kkL2 F m := by
  show _ = ((2 * π : ℝ) : ℂ) • ((((2 * π : ℝ) : ℂ))⁻¹ • (kkIso F : ∀ _ : Fin 2 → ℤ, L2Ioi) m)
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)), one_smul]

/-- An element of `L²(0, ∞)` orthogonal to every `√(sinh ξ) φ(ξ)`, `φ` smooth with compact support in `(0, ∞)`,
vanishes. -/
lemma eq_zero_of_forall_inner_sqrtSinh (u : L2Ioi)
    (hu : ∀ φ : ℝ → ℝ, ∀ (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ Ioi 0 →
      ⟪(memLp_sqrtSinh_mul hφ.continuous hc).toLp _, u⟫_ℂ = 0) : u = 0 := by
  have hloc : LocallyIntegrable (fun x => ((Real.sqrt (Real.sinh x) : ℝ) : ℂ) * u x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).continuous_mul
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_sinh))
  have hzero := (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := fun x => ((Real.sqrt (Real.sinh x) : ℝ) : ℂ) * u x) (μ := volume.restrict (Ioi (0 : ℝ)))
    (hloc.locallyIntegrableOn _) ?_
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have := hx hx0
    rcases mul_eq_zero.1 this with h | h
    · have hp : 0 < Real.sqrt (Real.sinh x) := Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hx0)
      exact absurd (by exact_mod_cast h) hp.ne'
    · simpa using h
  · intro g hg hgc hgs
    have h0 := hu g hg hgc hgs
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sqrtSinh_mul hg.continuous hgc).coeFn_toLp] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
    ring

/-- **The `K × K` decomposition of `L²(SL(2,ℝ))` is onto**: every `v ∈ ℓ²(ℤ², L²(0, ∞))` whose components with
`m₀ - m₁` odd vanish is `kkIso F` for some `F ∈ L²(SL(2,ℝ))`. -/
theorem kkIso_surjective (v : KKSpace) (hv : ∀ m : Fin 2 → ℤ, Odd (m 0 - m 1) → v m = 0) :
    ∃ F : Lp ℂ 2 haarR, kkIso F = v := by
  set S : Submodule ℂ KKSpace := LinearMap.range kkIso.toLinearMap with hS
  have hSc : IsClosed (S : Set KKSpace) := by
    convert kkIso.isometry.isClosedEmbedding.isClosed_range using 1
    ext x; simp [hS]
  have : CompleteSpace S := hSc.completeSpace_coe
  have hodd : ∀ u ∈ S, ∀ m : Fin 2 → ℤ, Odd (m 0 - m 1) → (u : ∀ _ : Fin 2 → ℤ, L2Ioi) m = 0 := by
    rintro u ⟨F, rfl⟩ m hm
    have hm' : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    show (kkIso F : ∀ _ : Fin 2 → ℤ, L2Ioi) m = 0
    rw [kkIso_apply_eq, hm', kkL2_eq_zero_of_odd (by simpa [← hm'] using hm), smul_zero]
  have key : ∀ w ∈ Sᗮ, (∀ m : Fin 2 → ℤ, Odd (m 0 - m 1) → (w : ∀ _ : Fin 2 → ℤ, L2Ioi) m = 0) → w = 0 := by
    intro w hw hwo
    apply lp.ext
    funext m
    rw [lp.coeFn_zero, Pi.zero_apply]
    by_cases hm : Odd (m 0 - m 1)
    · exact hwo m hm
    · obtain ⟨k, hk⟩ := Int.not_odd_iff_even.1 hm
      have hmk : m = ![(m 1 + k) + k, (m 1 + k) - k] := by
        ext i; fin_cases i <;> simp; omega
      refine eq_zero_of_forall_inner_sqrtSinh _ fun φ hφ hc hs => ?_
      have hF : kkIso ((memLp_kkTest (m 1 + k) k hφ.continuous hc hs).toLp _) ∈ S := ⟨_, rfl⟩
      have h0 := Submodule.inner_right_of_mem_orthogonal hF hw
      rw [lp.inner_eq_tsum] at h0
      simp_rw [kkIso_apply_eq, kkL2_kkTest (m 1 + k) k hφ.continuous hc hs] at h0
      rw [← hmk] at h0
      simp only [smul_ite, smul_zero] at h0
      set vφ := (memLp_sqrtSinh_mul hφ.continuous hc).toLp _ with hvφ
      have hpt : ∀ i : Fin 2 → ℤ, ⟪if i = m then ((2 * π : ℝ) : ℂ) • vφ else 0, (w : ∀ _ : Fin 2 → ℤ, L2Ioi) i⟫_ℂ =
          if i = m then ⟪((2 * π : ℝ) : ℂ) • vφ, (w : ∀ _ : Fin 2 → ℤ, L2Ioi) m⟫_ℂ else 0 := by
        intro i
        split_ifs with h
        · subst h; rfl
        · exact inner_zero_left _
      rw [tsum_congr hpt, tsum_ite_eq, inner_smul_left] at h0
      exact (mul_eq_zero.1 h0).resolve_left (by simp [Real.pi_ne_zero])
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) v
  have hz0 : z = 0 := key z hz fun m hm => by
    have h1 := hv m hm
    rw [lp.coeFn_add, Pi.add_apply, hodd y hy m hm, zero_add] at h1
    exact h1
  obtain ⟨F, hF⟩ := hy
  exact ⟨F, by rw [hz0, add_zero]; exact hF⟩

end Range

end Lightlike.Lorentz.SL2RPlancherel
