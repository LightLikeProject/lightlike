import Mathlib
import Lightlike.Dirac.ConnesDistance

/-!
# Connes' distance formula on flat `ℝⁿ`

Milestone NC2 (needs GE5).  With the flat Dirac operator `D = ∑ γᵢ ∂ᵢ` the commutator `[D, f]` is
Clifford multiplication by `∇f` (`dirac_smul`), whose operator norm is `‖∇f‖` (`opNorm_cliff`).
Hence the unit ball of the commutator norm is the set `Lip1 ρ` of `C¹` functions with
`‖cliff(∇f)‖ ≤ 1`, and Connes' distance
`d(p, q) = sup { |f p - f q| : ‖[D, f]‖ ≤ 1 }` is the Euclidean distance (`connesDist_eq_norm`).

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators* (1992), source key
  `bgv-1992`, for the Dirac operator; the distance formula itself is Connes' (definition only, no
  equation number claimed).
-/

open CliffordAlgebra InnerProductSpace

namespace Lightlike.Dirac

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Scalar functions with `‖[D, f]‖ ≤ 1`: `C¹` and `‖cliff(∇f x)‖ ≤ 1` everywhere. -/
def Lip1 (ρ : CliffordRep n V) (f : E n → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x, ‖cliff ρ (gradient f x)‖ ≤ 1

/-- Connes' distance on `ℝⁿ` attached to the Dirac operator of the module `ρ`. -/
noncomputable def connesDist (ρ : CliffordRep n V) (p q : E n) : ℝ :=
  sSup {r | ∃ f, Lip1 ρ f ∧ r = |f p - f q|}

lemma norm_fderiv_eq_gradient (f : E n → ℝ) (x : E n) : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  simp [gradient]

lemma Lip1.norm_gradient_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] {f : E n → ℝ}
    (hf : Lip1 ρ f) (x : E n) : ‖gradient f x‖ ≤ 1 := by
  rw [← opNorm_cliff hρ]; exact hf.2 x

/-- Mean value inequality: functions in `Lip1` are `1`-Lipschitz. -/
lemma Lip1.abs_sub_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] {f : E n → ℝ}
    (hf : Lip1 ρ f) (p q : E n) : |f p - f q| ≤ ‖p - q‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := 1)
    (fun x _ => (hf.1.differentiable one_ne_zero).differentiableAt)
    (fun x _ => by rw [norm_fderiv_eq_gradient]; exact hf.norm_gradient_le hρ x)
    (Set.mem_univ q) (Set.mem_univ p)
  simpa [Real.norm_eq_abs] using h

lemma lip1_zero (ρ : CliffordRep n V) : Lip1 ρ (fun _ => 0) := by
  refine ⟨contDiff_const, fun x => ?_⟩
  simp [cliff_zero]

/-- The linear function `x ↦ ⟪u, x⟫` with `‖u‖ ≤ 1` lies in `Lip1`. -/
lemma lip1_inner {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (u : E n) (hu : ‖u‖ ≤ 1) :
    Lip1 ρ (fun x => inner ℝ u x) := by
  have hgrad : ∀ x, gradient (fun x : E n => inner ℝ u x) x = u := by
    intro x
    have h : HasGradientAt (fun x : E n => inner ℝ u x) u x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ u).hasFDerivAt (x := x)
    exact h.gradient
  refine ⟨(innerSL ℝ u).contDiff, fun x => ?_⟩
  rw [hgrad, opNorm_cliff hρ]
  exact hu

/-- The set defining the Connes distance is bounded by the Euclidean distance. -/
lemma connesDist_bdd {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    BddAbove {r | ∃ f, Lip1 ρ f ∧ r = |f p - f q|} :=
  ⟨‖p - q‖, by rintro r ⟨f, hf, rfl⟩; exact hf.abs_sub_le hρ p q⟩

/-- `d(p, q) ≤ ‖p - q‖`. -/
lemma connesDist_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    connesDist ρ p q ≤ ‖p - q‖ :=
  csSup_le ⟨_, 0, lip1_zero ρ, rfl⟩ (by rintro r ⟨f, hf, rfl⟩; exact hf.abs_sub_le hρ p q)

/-- `‖p - q‖ ≤ d(p, q)`: test with the linear function in the direction `p - q`. -/
lemma le_connesDist {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    ‖p - q‖ ≤ connesDist ρ p q := by
  by_cases hpq : p = q
  · subst hpq
    simp only [sub_self, norm_zero]
    exact le_csSup (connesDist_bdd hρ p p) ⟨_, lip1_zero ρ, by simp⟩
  · have hn : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    set u : E n := ‖p - q‖⁻¹ • (p - q) with hu
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hval : |inner ℝ u p - inner ℝ u q| = ‖p - q‖ := by
      rw [← inner_sub_right, hu, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, abs_mul, abs_inv, abs_norm]
      rw [abs_of_nonneg (by positivity)]
      field_simp
    exact hval.symm.le.trans (le_csSup (connesDist_bdd hρ p q) ⟨_, lip1_inner hρ u hu1, rfl⟩)

/-- **Connes' distance formula on `ℝⁿ`**: the spectral distance of the flat Dirac operator is the
Euclidean distance. -/
theorem connesDist_eq_norm {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    connesDist ρ p q = ‖p - q‖ :=
  le_antisymm (connesDist_le hρ p q) (le_connesDist hρ p q)

/-! ## The spectral distance with the commutator norm on `L²(ℝⁿ, V)`

Martinetti (arXiv:1604.00499, eqs. (2.7)-(2.11)): the spectral distance is the supremum of `|f(p) - f(q)|` over
the `f` of the algebra `C₀^∞` (smooth, vanishing at infinity) with `‖[D, f]‖ ≤ 1` in the operator norm on the
Hilbert space of square integrable spinors. Here the Hilbert space is `L²(ℝⁿ, V)` (`spinL2`), `D` is the flat
Dirac operator `dirac ρ` on its dense domain of smooth compactly supported spinors (`SpinDom`), and
`‖[D, f]‖ ≤ 1` is the operator bound `‖[D, f] ψ‖ ≤ ‖ψ‖` on that domain (`CommLe1`), which is the bound for the
closure. It holds exactly when `‖∇f‖ ≤ 1` everywhere (`commLe1_iff`), and the spectral distance is the Euclidean
distance (`specDist_eq_norm`). The functions are real: by Martinetti's Lemma 2.2 the supremum in (2.7) can be
searched on the selfadjoint elements of the algebra.
-/

open scoped ContDiff

/-- The `L²` norm of a spinor field. -/
noncomputable def spinL2 (ψ : E n → V) : ℝ := √(∫ x, ‖ψ x‖ ^ 2)

/-- The dense domain of `D`: smooth compactly supported spinors. -/
def SpinDom (ψ : E n → V) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- The commutator `[D, f] ψ = D (f ψ) - f D ψ`. -/
noncomputable def diracComm (ρ : CliffordRep n V) (f : E n → ℝ) (ψ : E n → V) : E n → V :=
  fun x => dirac ρ (fun y => f y • ψ y) x - f x • dirac ρ ψ x

/-- `‖[D, f]‖ ≤ 1` in the operator norm on `L²(ℝⁿ, V)`. -/
def CommLe1 (ρ : CliffordRep n V) (f : E n → ℝ) : Prop :=
  ∀ ψ, SpinDom ψ → spinL2 (diracComm ρ f ψ) ≤ spinL2 ψ

/-- The algebra `C₀^∞(ℝⁿ)` of smooth real functions vanishing at infinity. -/
def SmoothC0 (f : E n → ℝ) : Prop := ContDiff ℝ ∞ f ∧ Filter.Tendsto f (Filter.cocompact (E n)) (nhds 0)

/-- Martinetti's spectral distance (2.7) on `ℝⁿ`. -/
noncomputable def specDist (ρ : CliffordRep n V) (p q : E n) : ℝ :=
  sSup {r | ∃ f, SmoothC0 f ∧ CommLe1 ρ f ∧ r = |f p - f q|}


lemma contDiff_one_of_inf {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := by
  exact_mod_cast contDiff_infty.1 hf 1

lemma continuous_norm_gradient {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : Continuous fun x => ‖gradient f x‖ := by
  simp_rw [← norm_fderiv_eq_gradient]
  exact (hf.continuous_fderiv (by simp)).norm

/-- `[D, f] ψ = cliff (∇f) ψ` (Leibniz, `dirac_smul`). -/
lemma diracComm_apply (ρ : CliffordRep n V) {f : E n → ℝ} {ψ : E n → V} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) :
    diracComm ρ f ψ x = cliff ρ (gradient f x) (ψ x) := by
  simp only [diracComm]
  rw [dirac_smul ρ hf hψ]
  abel

lemma integrable_mul_normsq {g : E n → ℝ} (hg : Continuous g) {ψ : E n → V} (hψ : SpinDom ψ) :
    MeasureTheory.Integrable (fun x => g x * ‖ψ x‖ ^ 2) := by
  have hc : Continuous fun x => g x * ‖ψ x‖ ^ 2 := hg.mul (hψ.1.continuous.norm.pow 2)
  have hs0 : HasCompactSupport fun x => ‖ψ x‖ ^ 2 :=
    hψ.2.comp_left (g := fun v : V => ‖v‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport (hs0.mul_left (f := g))

lemma spinL2_diracComm {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) {f : E n → ℝ} (hf : ContDiff ℝ 1 f)
    {ψ : E n → V} (hψ : SpinDom ψ) :
    spinL2 (diracComm ρ f ψ) = √(∫ x, ‖gradient f x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  unfold spinL2
  congr 2
  funext x
  rw [diracComm_apply ρ (hf.differentiable (by simp) x) (hψ.1.differentiable (by simp) x), norm_cliff hρ, mul_pow]

/-- The witnesses `M (π/2 - arctan (√(‖x - q‖² + η²) / M))`: smooth, vanishing at infinity, with gradient of
norm at most `1`. -/
noncomputable def specWit (q : E n) (M η : ℝ) (x : E n) : ℝ :=
  M * (Real.pi / 2 - Real.arctan (√(‖x - q‖ ^ 2 + η ^ 2) / M))

lemma contDiff_specWit (q : E n) {M η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (specWit q M η) := by
  have h1 : ContDiff ℝ ∞ fun x : E n => ‖x - q‖ ^ 2 + η ^ 2 :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : E n => √(‖x - q‖ ^ 2 + η ^ 2) :=
    h1.sqrt fun x => by positivity
  exact contDiff_const.mul (contDiff_const.sub (Real.contDiff_arctan.comp (h2.div_const M)))

lemma abs_sqrt_sub_le (a b η : ℝ) : |√(a ^ 2 + η ^ 2) - √(b ^ 2 + η ^ 2)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, √(a ^ 2 + η ^ 2) ≤ √(b ^ 2 + η ^ 2) + |a - b| := fun a b => by
    have hB := Real.sqrt_nonneg (b ^ 2 + η ^ 2)
    have hB2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ b ^ 2 + η ^ 2)
    have hb : |b| ≤ √(b ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_le_left (by positivity)]
    have hab := abs_nonneg (a - b)
    have h3 : a ^ 2 ≤ b ^ 2 + 2 * |b| * |a - b| + (a - b) ^ 2 := by
      have : 2 * b * (a - b) ≤ 2 * |b| * |a - b| := by
        have h5 := le_abs_self (b * (a - b))
        rw [abs_mul] at h5
        linarith
      nlinarith
    have h4 : |b| * |a - b| ≤ √(b ^ 2 + η ^ 2) * |a - b| := mul_le_mul_of_nonneg_right hb hab
    nlinarith [h4, hB2, h3, sq_abs (a - b)]
  rw [abs_sub_le_iff]
  constructor
  · linarith [key a b]
  · linarith [key b a, abs_sub_comm a b]

lemma abs_arctan_sub_le (s t : ℝ) : |Real.arctan s - Real.arctan t| ≤ |s - t| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
    (C := 1) (fun x _ => Real.differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)) (Set.mem_univ t) (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using h

lemma lipschitz_specWit (q : E n) {M η : ℝ} (hM : 0 < M) : LipschitzWith 1 (specWit q M η) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [specWit, Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show M * (Real.pi / 2 - Real.arctan (√(‖x - q‖ ^ 2 + η ^ 2) / M)) -
      M * (Real.pi / 2 - Real.arctan (√(‖y - q‖ ^ 2 + η ^ 2) / M)) =
      -(M * (Real.arctan (√(‖x - q‖ ^ 2 + η ^ 2) / M) - Real.arctan (√(‖y - q‖ ^ 2 + η ^ 2) / M))) by ring,
    abs_neg, abs_mul, abs_of_pos hM]
  calc M * |Real.arctan (√(‖x - q‖ ^ 2 + η ^ 2) / M) - Real.arctan (√(‖y - q‖ ^ 2 + η ^ 2) / M)|
      ≤ M * |√(‖x - q‖ ^ 2 + η ^ 2) / M - √(‖y - q‖ ^ 2 + η ^ 2) / M| :=
        mul_le_mul_of_nonneg_left (abs_arctan_sub_le _ _) hM.le
    _ = |√(‖x - q‖ ^ 2 + η ^ 2) - √(‖y - q‖ ^ 2 + η ^ 2)| := by
        rw [← sub_div, abs_div, abs_of_pos hM]; field_simp
    _ ≤ |‖x - q‖ - ‖y - q‖| := abs_sqrt_sub_le _ _ _
    _ ≤ ‖x - y‖ := by
        have := abs_norm_sub_norm_le (x - q) (y - q)
        rwa [show x - q - (y - q) = x - y by abel] at this
    _ = dist x y := (dist_eq_norm x y).symm

lemma norm_gradient_specWit_le (q : E n) {M η : ℝ} (hM : 0 < M) (hη : 0 < η) (x : E n) :
    ‖gradient (specWit q M η) x‖ ≤ 1 := by
  rw [← norm_fderiv_eq_gradient]
  simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitz_specWit q hM (η := η)) (x₀ := x)

lemma tendsto_specWit (q : E n) {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    Filter.Tendsto (specWit q M η) (Filter.cocompact (E n)) (nhds 0) := by
  have hn : Filter.Tendsto (fun x : E n => ‖x‖ - ‖q‖) (Filter.cocompact (E n)) Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
  have hr : Filter.Tendsto (fun x : E n => √(‖x - q‖ ^ 2 + η ^ 2) / M) (Filter.cocompact (E n)) Filter.atTop := by
    refine Filter.Tendsto.atTop_div_const hM (Filter.tendsto_atTop_mono (fun x => ?_) hn)
    calc ‖x‖ - ‖q‖ ≤ ‖x - q‖ := norm_sub_norm_le x q
      _ = √(‖x - q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(‖x - q‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η))
  have h := (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hr).const_sub
    (Real.pi / 2)).const_mul M
  show Filter.Tendsto (fun x => M * (Real.pi / 2 - Real.arctan (√(‖x - q‖ ^ 2 + η ^ 2) / M))) _ _
  simpa using h

/-- The witness gap: `M (arctan(√(d² + η²)/M) - arctan(η/M)) ≥ (d - η)/(1 + (d² + η²)/M²)`. -/
lemma specWit_gap_ge (q p : E n) {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    (‖p - q‖ - η) / (1 + (‖p - q‖ ^ 2 + η ^ 2) / M ^ 2) ≤ specWit q M η q - specWit q M η p := by
  set d := ‖p - q‖
  set b := √(d ^ 2 + η ^ 2) / M
  set a := η / M
  have hq : specWit q M η q = M * (Real.pi / 2 - Real.arctan a) := by
    simp only [specWit, sub_self, norm_zero]
    rw [show (0 : ℝ) ^ 2 + η ^ 2 = η ^ 2 by ring, Real.sqrt_sq hη.le]
  have hp : specWit q M η p = M * (Real.pi / 2 - Real.arctan b) := rfl
  have hR : d ≤ √(d ^ 2 + η ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; nlinarith
  have hR2 : √(d ^ 2 + η ^ 2) ^ 2 = d ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hηR : η ≤ √(d ^ 2 + η ^ 2) := by
    rw [Real.le_sqrt hη.le (by positivity)]; nlinarith [sq_nonneg d]
  rw [hq, hp, show M * (Real.pi / 2 - Real.arctan a) - M * (Real.pi / 2 - Real.arctan b) =
    M * (Real.arctan b - Real.arctan a) by ring]
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right hηR hM.le
  -- `arctan b - arctan a ≥ (b - a)/(1 + b²)`
  have hmvt : (b - a) / (1 + b ^ 2) ≤ Real.arctan b - Real.arctan a := by
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope Real.arctan hlt Real.continuous_arctan.continuousOn
        (fun x _ => Real.differentiableAt_arctan x |>.differentiableWithinAt)
      rw [Real.deriv_arctan] at hcd
      have hc2 : c ^ 2 ≤ b ^ 2 := by nlinarith [hc.1, hc.2]
      have e : Real.arctan b - Real.arctan a = (b - a) * (1 / (1 + c ^ 2)) := by
        have hcd' : 1 / (1 + c ^ 2) = (Real.arctan b - Real.arctan a) / (b - a) := hcd
        rw [hcd']; field_simp [(sub_pos.2 hlt).ne']
      rw [e, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
        (sub_nonneg.2 hlt.le)
    · simp [heq]
  have hden : 1 + b ^ 2 = 1 + (d ^ 2 + η ^ 2) / M ^ 2 := by
    simp only [b, div_pow, hR2]
  calc (d - η) / (1 + (d ^ 2 + η ^ 2) / M ^ 2)
      ≤ (√(d ^ 2 + η ^ 2) - η) / (1 + (d ^ 2 + η ^ 2) / M ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = M * ((b - a) / (1 + b ^ 2)) := by
        rw [hden]; simp only [b, a]; field_simp
    _ ≤ M * (Real.arctan b - Real.arctan a) := mul_le_mul_of_nonneg_left hmvt hM.le

/-- **`‖[D, f]‖ ≤ 1` is `‖∇f‖ ≤ 1`.** -/
theorem commLe1_iff {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V]
    {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : CommLe1 ρ f ↔ ∀ x, ‖gradient f x‖ ≤ 1 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : Continuous fun x => ‖gradient f x‖ ^ 2 := (continuous_norm_gradient hf).pow 2
  constructor
  · intro hC x₀
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hev : ∀ᶠ y in nhds x₀, c < ‖gradient f y‖ :=
      ((continuous_norm_gradient hf).tendsto x₀).eventually (lt_mem_nhds hc2)
    obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.1 hev
    let b : ContDiffBump x₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set ψ : E n → V := fun x => b x • w with hψdef
    have hψ : SpinDom ψ := ⟨b.contDiff.smul contDiff_const, b.hasCompactSupport.smul_right⟩
    have hI1 := integrable_mul_normsq continuous_const hψ (g := fun _ => (1 : ℝ))
    have hI2 := integrable_mul_normsq hg hψ
    simp only [one_mul] at hI1
    -- `ψ` has positive mass
    have hpos : 0 < ∫ x, ‖ψ x‖ ^ 2 := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => by positivity) hI1]
      refine lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume x₀ (half_pos hε))
        (MeasureTheory.measure_mono fun x hx => ?_)
      have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [Function.mem_support, hψdef, h1, hw]
    -- `‖[D, f] ψ‖² ≥ c² ‖ψ‖²`
    have hpt : ∀ x, c ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
      by_cases hb : b x = 0
      · simp [hψdef, hb]
      have hx : x ∈ Metric.ball x₀ ε := by rw [← b.support_eq]; exact hb
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (hεc hx).le 2) (by positivity)
    have hge : c ^ 2 * ∫ x, ‖ψ x‖ ^ 2 ≤ ∫ x, ‖gradient f x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono (hI1.const_mul _) hI2 hpt
    have hle := hC ψ hψ
    rw [spinL2_diracComm hρ hf hψ, spinL2] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (MeasureTheory.integral_nonneg fun x => by positivity),
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun x => by positivity)] at hsq
    have hc1' : 1 < c ^ 2 := by nlinarith
    nlinarith
  · intro h ψ hψ
    have hI1 := integrable_mul_normsq continuous_const hψ (g := fun _ => (1 : ℝ))
    simp only [one_mul] at hI1
    rw [spinL2_diracComm hρ hf hψ, spinL2]
    exact Real.sqrt_le_sqrt (MeasureTheory.integral_mono (integrable_mul_normsq hg hψ) hI1 fun x =>
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (h x)))

/-- **Connes' distance on `ℝⁿ` with the commutator norm** (Martinetti (2.7), (2.10)-(2.11)): the spectral
distance of the flat Dirac operator on `L²(ℝⁿ, V)` with the algebra `C₀^∞(ℝⁿ)` is the Euclidean distance. -/
theorem specDist_eq_norm {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    specDist ρ p q = ‖p - q‖ := by
  have h0 : SmoothC0 (fun _ : E n => (0 : ℝ)) ∧ CommLe1 ρ (fun _ => 0) :=
    ⟨⟨contDiff_const, tendsto_const_nhds⟩, (commLe1_iff hρ contDiff_const).2 fun x => by simp⟩
  have hub : ∀ f, SmoothC0 f → CommLe1 ρ f → |f p - f q| ≤ ‖p - q‖ := fun f hf hC => by
    have h1 := (commLe1_iff hρ (contDiff_one_of_inf hf.1)).1 hC
    exact Lip1.abs_sub_le hρ ⟨contDiff_one_of_inf hf.1, fun x => by rw [opNorm_cliff hρ]; exact h1 x⟩ p q
  have hbdd : BddAbove {r | ∃ f, SmoothC0 f ∧ CommLe1 ρ f ∧ r = |f p - f q|} :=
    ⟨‖p - q‖, by rintro r ⟨f, hf, hC, rfl⟩; exact hub f hf hC⟩
  refine le_antisymm (csSup_le ⟨_, _, h0.1, h0.2, rfl⟩ fun r ⟨f, hf, hC, hr⟩ => hr ▸ hub f hf hC) ?_
  -- lower bound: the witnesses `specWit q M M⁻¹`
  set d := ‖p - q‖
  set G : ℝ → ℝ := fun t => (d - t) / (1 + (d ^ 2 + t ^ 2) * t ^ 2) with hG
  have hGc : ContinuousAt G 0 := by
    refine ((continuous_const.sub continuous_id).continuousAt).div
      ((continuous_const.add ((continuous_const.add (continuous_id.pow 2)).mul (continuous_id.pow 2))).continuousAt)
      (by simp)
  have hT : Filter.Tendsto (fun M : ℝ => G M⁻¹) Filter.atTop (nhds d) := by
    have := hGc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h0 : G 0 = d := by simp [hG]
    rw [h0] at this
    exact this
  refine le_of_tendsto hT (Filter.eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
  have hM : 0 < M := by linarith
  have hη : 0 < M⁻¹ := inv_pos.2 hM
  have hmem := le_csSup hbdd ⟨specWit q M M⁻¹, ⟨contDiff_specWit q hη, tendsto_specWit q hM hη⟩,
    (commLe1_iff hρ (contDiff_one_of_inf (contDiff_specWit q hη))).2 (norm_gradient_specWit_le q hM hη), rfl⟩
  refine le_trans ?_ hmem
  have hlow := specWit_gap_ge q p hM hη
  have e : (d - M⁻¹) / (1 + (d ^ 2 + M⁻¹ ^ 2) / M ^ 2) = G M⁻¹ := by
    simp only [hG]; congr 1; field_simp
  rw [← e]
  exact hlow.trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _))

end Lightlike.Dirac
