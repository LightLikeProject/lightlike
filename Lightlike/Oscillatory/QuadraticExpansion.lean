module

public import Lightlike.Oscillatory.PhaseReduction

/-!
# The quadratic-phase lemma to every order

Let `A` be a complex symmetric `n × n` matrix with `det A ≠ 0` and `Im ⟨A x, x⟩ ≥ 0` for real
`x`, and let `u` be smooth with compact support. Then for every `k`, as `τ → ∞`,

  `∫ u(x) e^{iτ⟨A x, x⟩/2} dx = (2π/τ)^{n/2} invSqrtDet(-iA) Σ_{j ≤ k} τ^{-j} (i/2)^j/j! (Δ_A^j u)(0)
      + O(τ^{-n/2-k-1})`,

with `Δ_A = Σ_{j m} (A⁻¹)_{j m} ∂_j ∂_m` (`quadratic_phase_expansion`). This is Hörmander,
*The Analysis of Linear Partial Differential Operators I*, Lemma 7.7.3, for smooth `u`, in the
form `(⟨A⁻¹D, D⟩/2i)^j/j! = ((i/2) Δ_A)^j/j!`, `D = -i∂`; the case `k = 0` is
`quadratic_phase`.

## The branch

`invSqrtDet(-iA)` is the product of the principal roots `λ^{-1/2}` over the eigenvalues `λ` of
`-iA`. Writing `A = B + iC` with `B`, `C` real symmetric, the Hermitian part of `-iA = C - iB` is
`C`, and `Im ⟨A x, x⟩ ≥ 0` says `C ≥ 0`; so every eigenvalue of `-iA` lies in the closed right
half-plane, and is nonzero since `det A ≠ 0`. The principal root is continuous there, so this is
Hörmander's branch: `(2π)^{n/2} invSqrtDet(-iA) = (det(A/2πi))^{-1/2}`, the branch continuous on
nonsingular symmetric `A` with `Im A ≥ 0` (continuity in `A` is not proved here). For real `A` it
is `|det A|^{-1/2} e^{iπ sgn A/4}`, checked for diagonal `A` in
`invSqrtDet_neg_I_real_diagonal`.

## Proof

Not by Fourier analysis but by an ODE in `τ`. Write `I_u(τ) = ∫ u e^{iτQ}`, `Q = ⟨A x, x⟩/2`, and
`J_u(τ) = τ^{n/2} I_u(τ)`. Two integrations by parts, using `∂_m e^{iτQ} = iτ (A x)_m e^{iτQ}`,
give

* `iτ ∫ u ⟨A x, x⟩ e^{iτQ} = -n I_u - Σ_m ∫ x_m ∂_m u e^{iτQ}` (`integral_qform_mul`),
* `Σ_m ∫ x_m ∂_m u e^{iτQ} = -(iτ)⁻¹ I_{Δ_A u}` (`integral_euler`),

so `J_u' = -(i/2τ²) J_{Δ_A u}` (`hasDerivAt_quadJ`). With the leading term
`J_u(∞) = (2π)^{n/2} invSqrtDet(-iA) u(0)` from `quadratic_phase`, integrating from `τ` to `∞`
gives each order from the previous one for `Δ_A u` (induction on `k` for all `u` at once).
-/

@[expose] public section

namespace Lightlike.Oscillatory

open MeasureTheory Complex Matrix Finset Set Filter
open scoped Real ContDiff Topology

variable {n : ℕ}

/-! ## The operator `Δ_A` -/

/-- `Δ_A u = Σ_{j m} (A⁻¹)_{j m} ∂_m ∂_j u`. -/
noncomputable def lapA (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    ℂ :=
  ∑ j, ∑ m, A⁻¹ j m * coordDeriv (coordDeriv u j) m x

lemma tsupport_coordDeriv_subset (u : (Fin n → ℝ) → ℂ) (l : Fin n) :
    tsupport (coordDeriv u l) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ _

lemma coordDeriv_eq_zero_of_notMem_tsupport {u : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} (hx : x ∉ tsupport u)
    (l : Fin n) : coordDeriv u l x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_coordDeriv_subset u l h)

lemma hasCompactSupport_coordDeriv {u : (Fin n → ℝ) → ℂ} (hus : HasCompactSupport u)
    (l : Fin n) : HasCompactSupport (coordDeriv u l) :=
  hus.fderiv_apply (𝕜 := ℝ) _

lemma contDiff_lapA (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℝ) → ℂ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lapA A u) :=
  ContDiff.sum fun j _ => ContDiff.sum fun m _ =>
    contDiff_const.mul (contDiff_coordDeriv (contDiff_coordDeriv hu j) m)

lemma hasCompactSupport_lapA (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℝ) → ℂ}
    (hus : HasCompactSupport u) : HasCompactSupport (lapA A u) := by
  refine HasCompactSupport.intro hus fun x hx => ?_
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
  rw [coordDeriv_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_coordDeriv_subset u j h)), mul_zero]

lemma contDiff_iterate_lapA (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℝ) → ℂ}
    (hu : ContDiff ℝ ∞ u) (j : ℕ) : ContDiff ℝ ∞ ((lapA A)^[j] u) := by
  induction j generalizing u with
  | zero => exact hu
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_lapA A hu)

lemma hasCompactSupport_iterate_lapA (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℝ) → ℂ}
    (hus : HasCompactSupport u) (j : ℕ) : HasCompactSupport ((lapA A)^[j] u) := by
  induction j generalizing u with
  | zero => exact hus
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (hasCompactSupport_lapA A hus)

/-! ## Integration by parts against `e^{iτQ}` -/

/-- The phase factor `e^{iτ⟨A x, x⟩/2}`. -/
noncomputable def quadExp (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (x : Fin n → ℝ) : ℂ :=
  cexp (I * τ * qform A x / 2)

lemma contDiff_quadExp (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) : ContDiff ℝ ∞ (quadExp A τ) :=
  ((contDiff_const.mul (contDiff_qform A)).div_const 2).cexp

lemma norm_quadExp_le (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (x : Fin n → ℝ) :
    ‖quadExp A τ x‖ ≤ Real.exp (|τ| * ‖qform A x‖ / 2) := by
  rw [quadExp, Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_two, one_mul]

/-- `∂_m e^{iτQ} = iτ (A x)_m e^{iτQ}`. -/
lemma coordDeriv_quadExp {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (τ : ℝ) (m : Fin n)
    (x : Fin n → ℝ) :
    coordDeriv (quadExp A τ) m x = I * τ * (A *ᵥ cvec x) m * quadExp A τ x := by
  have hF : Differentiable ℝ (fun y => qform A y / 2) :=
    ((contDiff_qform A).div_const 2).differentiable (by simp)
  have h := hasFDerivAt_cexp_phase hF τ x
  have e : quadExp A τ = fun y => cexp (I * τ * (qform A y / 2)) :=
    funext fun y => by rw [quadExp, mul_div_assoc]
  have hq := coordDeriv_qform_half hA m x
  rw [e]
  unfold coordDeriv at hq ⊢
  rw [h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [hq]
  ring

/-- One integration by parts: `∫ h ∂_m e^{iτQ} = -∫ ∂_m h e^{iτQ}`. -/
lemma integral_mul_coordDeriv_quadExp (A : Matrix (Fin n) (Fin n) ℂ) {h : (Fin n → ℝ) → ℂ}
    (hh : ContDiff ℝ ∞ h) (hhs : HasCompactSupport h) (τ : ℝ) (m : Fin n) :
    ∫ x, h x * coordDeriv (quadExp A τ) m x = -∫ x, coordDeriv h m x * quadExp A τ x := by
  have hE := contDiff_quadExp A τ
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((((hh.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hE.continuous).integrable_of_hasCompactSupport
        ((hhs.fderiv_apply (𝕜 := ℝ) _).mul_right))
    ((hh.continuous.mul ((hE.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hhs.mul_right)
    ((hh.continuous.mul hE.continuous).integrable_of_hasCompactSupport hhs.mul_right)
    (fun x _ => (hh.differentiable (by simp)) x)
    (fun x _ => (hE.differentiable (by simp)) x)

lemma integrable_mul_quadExp (A : Matrix (Fin n) (Fin n) ℂ) {h : (Fin n → ℝ) → ℂ}
    (hh : Continuous h) (hhs : HasCompactSupport h) (τ : ℝ) :
    Integrable fun x => h x * quadExp A τ x :=
  (hh.mul (contDiff_quadExp A τ).continuous).integrable_of_hasCompactSupport hhs.mul_right

lemma continuous_cvec_apply (i : Fin n) : Continuous fun x : Fin n → ℝ => ((x i : ℝ) : ℂ) :=
  continuous_ofReal.comp (continuous_apply i)

lemma contDiff_cvec_apply (i : Fin n) : ContDiff ℝ ∞ fun x : Fin n → ℝ => ((x i : ℝ) : ℂ) :=
  ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

/-- `⟨A x, x⟩ = Σ_m x_m (A x)_m`. -/
lemma qform_eq_sum (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    qform A x = ∑ m, (x m : ℂ) * (A *ᵥ cvec x) m := by
  simp only [qform, mulVec, dotProduct, cvec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Σ_k (A⁻¹)_{m k} (A x)_k = x_m`. -/
lemma sum_inv_mul_mulVec {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (x : Fin n → ℝ)
    (m : Fin n) : ∑ k, A⁻¹ m k * (A *ᵥ cvec x) k = (x m : ℂ) := by
  have h : A⁻¹ *ᵥ (A *ᵥ cvec x) = cvec x := by
    rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have h' := congrFun h m
  simpa [mulVec, dotProduct, cvec] using h'

lemma coordDeriv_coord_mul {u : (Fin n → ℝ) → ℂ} (hu : Differentiable ℝ u) (m : Fin n)
    (x : Fin n → ℝ) :
    coordDeriv (fun y => (y m : ℂ) * u y) m x = u x + (x m : ℂ) * coordDeriv u m x := by
  have hc : HasFDerivAt (fun y : Fin n → ℝ => ((y m : ℝ) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj m)) x :=
    ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply m x)
  have hm : HasFDerivAt (fun y => (y m : ℂ) * u y)
      (((x m : ℝ) : ℂ) • fderiv ℝ u x + u x • ofRealCLM.comp (ContinuousLinearMap.proj m)) x :=
    hc.mul (hu x).hasFDerivAt
  unfold coordDeriv
  rw [hm.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    ofRealCLM_apply, ofReal_one]
  ring

/-- **First integration by parts**:
`iτ ∫ u ⟨A x, x⟩ e^{iτQ} = -n ∫ u e^{iτQ} - Σ_m ∫ x_m ∂_m u e^{iτQ}`. -/
theorem integral_qform_mul {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    {u : (Fin n → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) (τ : ℝ) :
    I * τ * ∫ x, u x * qform A x * quadExp A τ x =
      -(n * ∫ x, u x * quadExp A τ x) -
        ∑ m, ∫ x, (x m : ℂ) * coordDeriv u m x * quadExp A τ x := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hh : ∀ m, ContDiff ℝ ∞ fun y => (y m : ℂ) * u y := fun m => (contDiff_cvec_apply m).mul hu
  have hhs : ∀ m, HasCompactSupport fun y => (y m : ℂ) * u y := fun m => hus.mul_left
  -- the left side as a sum of `∫ x_m u ∂_m e^{iτQ}`
  have hL : I * τ * ∫ x, u x * qform A x * quadExp A τ x =
      ∑ m, ∫ x, ((x m : ℂ) * u x) * coordDeriv (quadExp A τ) m x := by
    have hint : ∀ m, Integrable fun x => ((x m : ℂ) * u x) * coordDeriv (quadExp A τ) m x :=
      fun m => ((hh m).continuous.mul (((contDiff_quadExp A τ).continuous_fderiv
        (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hhs m).mul_right
    rw [← integral_finsetSum _ fun m _ => hint m, ← integral_const_mul]
    congr 1
    funext x
    simp only [coordDeriv_quadExp hA, qform_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hL]
  simp only [integral_mul_coordDeriv_quadExp A (hh _) (hhs _),
    coordDeriv_coord_mul hud]
  have hint1 : Integrable fun x => u x * quadExp A τ x :=
    integrable_mul_quadExp A hu.continuous hus τ
  have hint2 : ∀ m, Integrable fun x => (x m : ℂ) * coordDeriv u m x * quadExp A τ x := fun m =>
    integrable_mul_quadExp A ((continuous_cvec_apply m).mul
      (contDiff_coordDeriv hu m).continuous) (hasCompactSupport_coordDeriv hus m).mul_left τ
  have hsplit : ∀ m, ∫ x, (u x + (x m : ℂ) * coordDeriv u m x) * quadExp A τ x =
      (∫ x, u x * quadExp A τ x) + ∫ x, (x m : ℂ) * coordDeriv u m x * quadExp A τ x := by
    intro m
    rw [← integral_add hint1 (hint2 m)]
    congr 1; funext x; ring
  simp only [hsplit, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Second integration by parts**: `Σ_m ∫ x_m ∂_m u e^{iτQ} = -(iτ)⁻¹ ∫ Δ_A u e^{iτQ}`. -/
theorem integral_euler {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    {u : (Fin n → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) {τ : ℝ}
    (hτ : τ ≠ 0) :
    ∑ m, ∫ x, (x m : ℂ) * coordDeriv u m x * quadExp A τ x =
      -(1 / (I * τ)) * ∫ x, lapA A u x * quadExp A τ x := by
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have hIτ : I * (τ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hτc
  have hv : ∀ j, ContDiff ℝ ∞ (coordDeriv u j) := fun j => contDiff_coordDeriv hu j
  have hvs : ∀ j, HasCompactSupport (coordDeriv u j) := fun j => hasCompactSupport_coordDeriv hus j
  -- `x_m e^{iτQ} = (iτ)⁻¹ Σ_k (A⁻¹)_{m k} ∂_k e^{iτQ}`
  have hpt : ∀ m x, (x m : ℂ) * coordDeriv u m x * quadExp A τ x =
      ∑ k, (1 / (I * τ)) * A⁻¹ m k * (coordDeriv u m x * coordDeriv (quadExp A τ) k x) := by
    intro m x
    simp only [coordDeriv_quadExp hA]
    rw [← sum_inv_mul_mulVec hdet x m, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hint : ∀ m k, Integrable fun x =>
      (1 / (I * τ)) * A⁻¹ m k * (coordDeriv u m x * coordDeriv (quadExp A τ) k x) :=
    fun m k => (((hv m).continuous.mul (((contDiff_quadExp A τ).continuous_fderiv
      (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hvs m).mul_right).const_mul _
  have hint2 : ∀ m k, Integrable fun x =>
      A⁻¹ m k * coordDeriv (coordDeriv u m) k x * quadExp A τ x := fun m k =>
    integrable_mul_quadExp A (continuous_const.mul (contDiff_coordDeriv (hv m) k).continuous)
      (hasCompactSupport_coordDeriv (hvs m) k).mul_left τ
  calc ∑ m, ∫ x, (x m : ℂ) * coordDeriv u m x * quadExp A τ x
      = ∑ m, ∑ k, (1 / (I * τ)) * A⁻¹ m k *
          ∫ x, coordDeriv u m x * coordDeriv (quadExp A τ) k x := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [hpt m]
        rw [integral_finsetSum _ fun k _ => hint m k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
    _ = -(1 / (I * τ)) * ∑ m, ∑ k, ∫ x, A⁻¹ m k * coordDeriv (coordDeriv u m) k x *
          quadExp A τ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_mul_coordDeriv_quadExp A (hv m) (hvs m)]
        have e : ∫ x, A⁻¹ m k * coordDeriv (coordDeriv u m) k x * quadExp A τ x =
            A⁻¹ m k * ∫ x, coordDeriv (coordDeriv u m) k x * quadExp A τ x := by
          rw [← integral_const_mul]; congr 1; funext x; ring
        rw [e]; ring
    _ = -(1 / (I * τ)) * ∫ x, lapA A u x * quadExp A τ x := by
        congr 1
        have e2 : ∀ m, ∑ k, ∫ x, A⁻¹ m k * coordDeriv (coordDeriv u m) k x * quadExp A τ x =
            ∫ x, ∑ k, A⁻¹ m k * coordDeriv (coordDeriv u m) k x * quadExp A τ x := fun m =>
          (integral_finsetSum _ fun k _ => hint2 m k).symm
        simp only [e2]
        rw [← integral_finsetSum _ fun m _ => integrable_finsetSum _ fun k _ => hint2 m k]
        congr 1; funext x
        simp only [lapA, Finset.sum_mul]

/-! ## The derivative in `τ` -/

/-- `I_u(τ) = ∫ u e^{iτQ}`. -/
noncomputable def quadInt (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (τ : ℝ) : ℂ :=
  ∫ x, u x * quadExp A τ x

/-- `I_u'(τ) = ∫ u (i⟨A x, x⟩/2) e^{iτQ}`. -/
theorem hasDerivAt_quadInt (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℝ) → ℂ}
    (hu : Continuous u) (hus : HasCompactSupport u) (τ : ℝ) :
    HasDerivAt (quadInt A u) (∫ x, u x * (I * qform A x / 2) * quadExp A τ x) τ := by
  set b : (Fin n → ℝ) → ℝ := fun x =>
    ‖u x‖ * (‖qform A x‖ / 2) * Real.exp ((|τ| + 1) * ‖qform A x‖ / 2)
  have hq := (contDiff_qform A).continuous
  have hb : Integrable b := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hu.norm.mul (hq.norm.div_const 2)).mul
        (Real.continuous_exp.comp ((continuous_const.mul hq.norm).div_const 2))
    · exact HasCompactSupport.intro hus fun x hx => by
        simp [b, image_eq_zero_of_notMem_tsupport hx]
  have hderiv : ∀ x (t : ℝ), HasDerivAt (fun s : ℝ => u x * quadExp A s x)
      (u x * (I * qform A x / 2) * quadExp A t x) t := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ => I * (s : ℂ) * qform A x / 2) (I * 1 * qform A x / 2) t :=
      ((((hasDerivAt_id t).ofReal_comp).const_mul I).mul_const (qform A x)).div_const 2
    have h2 := (h1.cexp).const_mul (u x)
    convert h2 using 1
    · rfl
    · rw [show quadExp A t x = cexp (I * t * qform A x / 2) from rfl]; ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := τ)
    (F := fun s x => u x * quadExp A s x)
    (F' := fun s x => u x * (I * qform A x / 2) * quadExp A s x) (bound := b) (Metric.ball_mem_nhds τ one_pos)
    (Eventually.of_forall fun s => (integrable_mul_quadExp A hu hus s).aestronglyMeasurable)
    (integrable_mul_quadExp A hu hus τ)
    ((hu.mul ((continuous_const.mul hq).div_const 2)).mul
      (contDiff_quadExp A τ).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      have hs' : |s| ≤ |τ| + 1 := by
        have := mem_ball_iff_norm.mp hs
        rw [Real.norm_eq_abs] at this
        have := abs_sub_abs_le_abs_sub s τ
        linarith
      rw [norm_mul, norm_mul]
      have hn : ‖I * qform A x / 2‖ = ‖qform A x‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_two]
      rw [hn]
      refine mul_le_mul_of_nonneg_left ((norm_quadExp_le A s x).trans ?_) (by positivity)
      rw [Real.exp_le_exp]
      have := norm_nonneg (qform A x)
      nlinarith)
    hb (Eventually.of_forall fun x s _ => hderiv x s)
  exact this.2

/-- **The ODE**: `I_u'(τ) = (1/2τ)(-n I_u(τ) + (iτ)⁻¹ I_{Δ_A u}(τ))` for `τ ≠ 0`. -/
theorem deriv_quadInt_eq {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    {u : (Fin n → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) {τ : ℝ}
    (hτ : τ ≠ 0) :
    ∫ x, u x * (I * qform A x / 2) * quadExp A τ x =
      1 / (2 * τ) * (-(n * quadInt A u τ) + 1 / (I * τ) * quadInt A (lapA A u) τ) := by
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have h1 := integral_qform_mul hA hu hus τ
  have h2 := integral_euler hA hdet hu hus hτ
  rw [h2] at h1
  have e : ∫ x, u x * (I * qform A x / 2) * quadExp A τ x =
      I / 2 * ∫ x, u x * qform A x * quadExp A τ x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e, quadInt, quadInt]
  set a := ∫ x, u x * qform A x * quadExp A τ x
  calc I / 2 * a = 1 / (2 * τ) * (I * τ * a) := by field_simp
    _ = _ := by rw [h1]; ring

/-! ## The scaled integral `J_u = τ^{n/2} I_u` -/

/-- `J_u(τ) = τ^{n/2} I_u(τ)`. -/
noncomputable def quadJ (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (τ : ℝ) : ℂ :=
  ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * quadInt A u τ

/-- **The ODE for `J`**: `J_u'(τ) = -(i/2τ²) J_{Δ_A u}(τ)` for `τ > 0`. -/
theorem hasDerivAt_quadJ {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    {u : (Fin n → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) {τ : ℝ}
    (hτ : 0 < τ) :
    HasDerivAt (quadJ A u) (-(I / (2 * τ ^ 2)) * quadJ A (lapA A u) τ) τ := by
  have hr : HasDerivAt (fun s : ℝ => ((s ^ ((n : ℝ) / 2) : ℝ) : ℂ))
      ((((n : ℝ) / 2 * τ ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ)) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).ofReal_comp
  have h : HasDerivAt (quadJ A u) _ τ := hr.mul (hasDerivAt_quadInt A hu.continuous hus τ)
  refine h.congr_deriv ?_
  rw [deriv_quadInt_eq hA hdet hu hus hτ.ne', quadJ, Real.rpow_sub_one hτ.ne']
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hp : ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ _).ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma continuousAt_quadJ {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    {u : (Fin n → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) {τ : ℝ}
    (hτ : 0 < τ) : ContinuousAt (quadJ A u) τ :=
  (hasDerivAt_quadJ hA hdet hu hus hτ).continuousAt

/-! ## The expansion polynomial -/

/-- The coefficient `(i/2)^j/j! (Δ_A^j u)(0)`. -/
noncomputable def quadCoeff (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (j : ℕ) : ℂ :=
  (I / 2) ^ j / (j.factorial : ℂ) * (lapA A)^[j] u 0

/-- `Σ_{j ≤ k} τ^{-j} (i/2)^j/j! (Δ_A^j u)(0)`. -/
noncomputable def quadPoly (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ)
    (τ : ℝ) : ℂ :=
  ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) * quadCoeff A u j

lemma quadCoeff_zero (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) :
    quadCoeff A u 0 = u 0 := by
  simp [quadCoeff]

lemma quadCoeff_succ (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (j : ℕ) :
    ((j : ℂ) + 1) * quadCoeff A u (j + 1) = I / 2 * quadCoeff A (lapA A u) j := by
  simp only [quadCoeff, Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  field_simp

/-- `P_{k+1}(u)' = -(i/2τ²) P_k(Δ_A u)`. -/
theorem hasDerivAt_quadPoly (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ)
    {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (quadPoly A u (k + 1)) (-(I / (2 * τ ^ 2)) * quadPoly A (lapA A u) k τ) τ := by
  have e : quadPoly A u (k + 1) = fun s => (∑ j ∈ range (k + 1),
      ((s⁻¹ ^ (j + 1) : ℝ) : ℂ) * quadCoeff A u (j + 1)) + quadCoeff A u 0 := by
    funext s
    rw [quadPoly, Finset.sum_range_succ']
    simp
  rw [e]
  have hterm : ∀ j : ℕ, HasDerivAt (fun s : ℝ => ((s⁻¹ ^ (j + 1) : ℝ) : ℂ) * quadCoeff A u (j + 1))
      ((((j + 1 : ℕ) : ℝ) * τ⁻¹ ^ j * (-(τ ^ 2)⁻¹) : ℝ) * quadCoeff A u (j + 1)) τ := by
    intro j
    have h := ((hasDerivAt_inv hτ).pow (j + 1)).ofReal_comp.mul_const (quadCoeff A u (j + 1))
    convert h using 2
    simp
  refine (HasDerivAt.fun_sum fun j _ => hterm j).add_const _ |>.congr_deriv ?_
  rw [quadPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := quadCoeff_succ A u j
  push_cast
  linear_combination (-((τ : ℂ)⁻¹ ^ j * ((τ : ℂ) ^ 2)⁻¹)) * hc

lemma continuousAt_quadPoly (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ)
    {τ : ℝ} (hτ : τ ≠ 0) : ContinuousAt (quadPoly A u k) τ := by
  unfold quadPoly
  refine tendsto_finsetSum _ fun j _ => ?_
  exact ((continuous_ofReal.continuousAt.comp ((continuousAt_inv₀ hτ).pow j)).mul
    continuousAt_const)

lemma tendsto_quadPoly (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ) :
    Tendsto (quadPoly A u k) atTop (𝓝 (u 0)) := by
  have h : Tendsto (quadPoly A u k) atTop
      (𝓝 (∑ j ∈ range (k + 1), (((0 : ℝ) ^ j : ℝ) : ℂ) * quadCoeff A u j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.pow j)).mul_const _
  rw [Finset.sum_range_succ'] at h
  simpa [quadCoeff_zero] using h

/-! ## Integrating the ODE from `τ` to `∞` -/

/-- If `E → 0` at `∞` and `‖E'(s)‖ ≤ C s^{-(p+1)}` for `s ≥ τ₀ > 0`, then
`‖E(τ)‖ ≤ (C/p) τ^{-p}` for `τ ≥ τ₀`. -/
theorem norm_le_of_hasDerivAt_of_tendsto {E E' : ℝ → ℂ} {τ₀ C p : ℝ} (hτ₀ : 0 < τ₀)
    (hp : 0 < p) (hd : ∀ s, τ₀ ≤ s → HasDerivAt E (E' s) s) (hc : ContinuousOn E' (Ici τ₀))
    (hb : ∀ s, τ₀ ≤ s → ‖E' s‖ ≤ C * s ^ (-(p + 1))) (hlim : Tendsto E atTop (𝓝 0))
    (τ : ℝ) (hτ : τ₀ ≤ τ) : ‖E τ‖ ≤ C / p * τ ^ (-p) := by
  have hτpos : 0 < τ := hτ₀.trans_le hτ
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb τ₀ le_rfl)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hτ₀ _)
  have key : ∀ T, τ ≤ T → ‖E τ‖ ≤ ‖E T‖ + C / p * τ ^ (-p) := by
    intro T hT
    have hsub : Icc τ T ⊆ Ici τ₀ := fun s hs => le_trans hτ hs.1
    have hint : IntervalIntegrable E' volume τ T :=
      (hc.mono hsub).intervalIntegrable_of_Icc hT
    have hFTC : ∫ s in τ..T, E' s = E T - E τ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s ?_) hint
      rw [uIcc_of_le hT] at hs
      exact le_trans hτ hs.1
    have h0 : (0 : ℝ) ∉ uIcc τ T := by
      rw [uIcc_of_le hT]; exact fun h => (lt_irrefl 0) (hτpos.trans_le h.1)
    have hgi : IntervalIntegrable (fun s => C * s ^ (-(p + 1))) volume τ T :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul C
    have hnorm : ‖∫ s in τ..T, E' s‖ ≤ ∫ s in τ..T, C * s ^ (-(p + 1)) :=
      intervalIntegral.norm_integral_le_of_norm_le hT
        (ae_of_all _ fun s hs => hb s (le_trans hτ hs.1.le)) hgi
    have hval : ∫ s in τ..T, C * s ^ (-(p + 1)) = C / p * (τ ^ (-p) - T ^ (-p)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have e : -(p + 1) + 1 = -p := by ring
      rw [e]
      field_simp
      ring
    have hT0 : 0 ≤ C / p * T ^ (-p) :=
      mul_nonneg (div_nonneg hC hp.le) (Real.rpow_nonneg (hτpos.le.trans hT) _)
    calc ‖E τ‖ = ‖E T - (E T - E τ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖E T‖ + ‖E T - E τ‖ := norm_sub_le _ _
      _ ≤ ‖E T‖ + C / p * τ ^ (-p) := by
        rw [← hFTC]
        have := hnorm.trans (le_of_eq hval)
        nlinarith
  have ht : Tendsto (fun T => ‖E T‖ + C / p * τ ^ (-p)) atTop (𝓝 (0 + C / p * τ ^ (-p))) := by
    have := hlim.norm
    rw [norm_zero] at this
    exact this.add_const _
  rw [zero_add] at ht
  exact ge_of_tendsto ht ((eventually_ge_atTop τ).mono key)

/-! ## The expansion -/

/-- The leading constant `(2π)^{n/2} invSqrtDet(-iA)`. -/
noncomputable def quadLead (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * invSqrtDet (-I • A)

/-- The leading term for `J`: `‖J_u(τ) - c₀ u(0)‖ ≤ C τ⁻¹`. -/
theorem quadJ_expansion_zero {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) {u : (Fin n → ℝ) → ℂ}
    (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) :
    ∃ C τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      ‖quadJ A u τ - quadLead A * quadPoly A u 0 τ‖ ≤ C * τ ^ (-((0 : ℕ) : ℝ) - 1) := by
  obtain ⟨C, τ₀, hτ₀, h⟩ := quadratic_phase hA hIm hdet hu hus
  refine ⟨C, τ₀, hτ₀, fun τ hτ => ?_⟩
  have hτpos : 0 < τ := hτ₀.trans_le hτ
  have hr : 0 < τ ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hτpos _
  have e : quadJ A u τ - quadLead A * quadPoly A u 0 τ =
      ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((∫ x, u x * cexp (I * τ * qform A x / 2)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) * u 0) := by
    have hpow : ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← ofReal_mul, Real.div_rpow (by positivity) hτpos.le, mul_div_cancel₀ _ hr.ne']
    simp only [quadJ, quadInt, quadExp, quadLead, quadPoly, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, Complex.ofReal_one, one_mul, quadCoeff_zero]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hpow]
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc τ ^ ((n : ℝ) / 2) * ‖_‖ ≤ τ ^ ((n : ℝ) / 2) * (C * τ ^ (-((n : ℝ) / 2) - 1)) :=
        mul_le_mul_of_nonneg_left (h τ hτ) hr.le
    _ = C * τ ^ (-((0 : ℕ) : ℝ) - 1) := by
        rw [mul_left_comm, ← Real.rpow_add hτpos]
        congr 2; push_cast; ring

/-- **Every order for `J`**: `‖J_u(τ) - c₀ P_k(u)(τ)‖ ≤ C τ^{-k-1}`. -/
theorem quadJ_expansion {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) (k : ℕ) :
    ∀ {u : (Fin n → ℝ) → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∃ C τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
        ‖quadJ A u τ - quadLead A * quadPoly A u k τ‖ ≤ C * τ ^ (-(k : ℝ) - 1) := by
  induction k with
  | zero => exact fun hu hus => quadJ_expansion_zero hA hIm hdet hu hus
  | succ k ih =>
    intro u hu hus
    obtain ⟨C₁, τ₁, hτ₁, h₁⟩ := ih (contDiff_lapA A hu) (hasCompactSupport_lapA A hus)
    obtain ⟨C₀, τ₀, hτ₀, h₀⟩ := quadJ_expansion_zero hA hIm hdet hu hus
    set E : ℝ → ℂ := fun τ => quadJ A u τ - quadLead A * quadPoly A u (k + 1) τ
    set E' : ℝ → ℂ := fun τ => -(I / (2 * τ ^ 2)) *
      (quadJ A (lapA A u) τ - quadLead A * quadPoly A (lapA A u) k τ)
    have hd : ∀ s, τ₁ ≤ s → HasDerivAt E (E' s) s := by
      intro s hs
      have hs0 : 0 < s := hτ₁.trans_le hs
      have := (hasDerivAt_quadJ hA hdet hu hus hs0).sub
        ((hasDerivAt_quadPoly A u k hs0.ne').const_mul (quadLead A))
      convert this using 1
      simp only [E']; ring
    have hc : ContinuousOn E' (Ici τ₁) := by
      intro s hs
      have hs0 : 0 < s := hτ₁.trans_le hs
      have hs0' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ ((continuousAt_quadJ hA hdet (contDiff_lapA A hu)
        (hasCompactSupport_lapA A hus) hs0).sub
          ((continuousAt_quadPoly A _ k hs0.ne').const_mul _))
      refine ContinuousAt.neg (continuousAt_const.div ?_ ?_)
      · exact continuousAt_const.mul (continuous_ofReal.continuousAt.pow 2)
      · simpa using hs0'
    have hb : ∀ s, τ₁ ≤ s → ‖E' s‖ ≤ C₁ / 2 * s ^ (-(((k : ℝ) + 2) + 1)) := by
      intro s hs
      have hs0 : 0 < s := hτ₁.trans_le hs
      simp only [E']
      rw [norm_mul, norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_two, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have h1 := h₁ s hs
      have e : s ^ (-(((k : ℝ) + 2) + 1)) = (s ^ 2)⁻¹ * s ^ (-(k : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
        congr 1; push_cast; ring
      rw [e]
      have hs2 : 0 < s ^ 2 := by positivity
      calc 1 / (2 * s ^ 2) * ‖_‖ ≤ 1 / (2 * s ^ 2) * (C₁ * s ^ (-(k : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₁ / 2 * ((s ^ 2)⁻¹ * s ^ (-(k : ℝ) - 1)) := by field_simp
    have hlim : Tendsto E atTop (𝓝 0) := by
      have hJ : Tendsto (fun τ => quadJ A u τ - quadLead A * quadPoly A u 0 τ) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
          ((eventually_ge_atTop τ₀).mono fun τ hτ => h₀ τ hτ) ?_
        have : Tendsto (fun τ : ℝ => τ ^ (-((0 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
          refine (tendsto_rpow_neg_atTop (y := 1) one_pos).congr fun τ => ?_
          norm_num
        simpa using this.const_mul C₀
      have hP : Tendsto (fun τ => quadPoly A u 0 τ - quadPoly A u (k + 1) τ) atTop (𝓝 0) := by
        simpa using (tendsto_quadPoly A u 0).sub (tendsto_quadPoly A u (k + 1))
      have := hJ.add (hP.const_mul (quadLead A))
      simp only [mul_zero, add_zero] at this
      refine this.congr fun τ => ?_
      simp only [E]; ring
    refine ⟨C₁ / 2 / ((k : ℝ) + 2), τ₁, hτ₁, fun τ hτ => ?_⟩
    have := norm_le_of_hasDerivAt_of_tendsto (p := (k : ℝ) + 2) hτ₁ (by positivity) hd hc hb
      hlim τ hτ
    refine this.trans (le_of_eq ?_)
    rw [show (-((k + 1 : ℕ) : ℝ) - 1) = -((k : ℝ) + 2) by push_cast; ring]

/-- **The quadratic-phase lemma to every order** (Hörmander, Lemma 7.7.3, smooth `u`): for
`A` complex symmetric with `det A ≠ 0` and `Im ⟨A x, x⟩ ≥ 0`, `u` smooth with compact support,
and every `k`,
`∫ u e^{iτ⟨A x, x⟩/2} = (2π/τ)^{n/2} invSqrtDet(-iA) Σ_{j ≤ k} τ^{-j} (i/2)^j/j! (Δ_A^j u)(0)
  + O(τ^{-n/2-k-1})`. The factor `(2π)^{n/2} invSqrtDet(-iA)` is Hörmander's `(det(A/2πi))^{-1/2}`
(module doc, *The branch*); for real `A` it is `|det A|^{-1/2} e^{iπ sgn A/4}`. -/
theorem quadratic_phase_expansion {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) {u : (Fin n → ℝ) → ℂ}
    (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) (k : ℕ) :
    ∃ C τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      ‖(∫ x, u x * cexp (I * τ * qform A x / 2)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
            ((I / 2) ^ j / (j.factorial : ℂ) * (lapA A)^[j] u 0)‖ ≤
        C * τ ^ (-((n : ℝ) / 2) - k - 1) := by
  obtain ⟨C, τ₀, hτ₀, h⟩ := quadJ_expansion hA hIm hdet k hu hus
  refine ⟨C, τ₀, hτ₀, fun τ hτ => ?_⟩
  have hτpos : 0 < τ := hτ₀.trans_le hτ
  have hr : 0 < τ ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hτpos _
  have hrc : ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have e : (∫ x, u x * cexp (I * τ * qform A x / 2)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
            ((I / 2) ^ j / (j.factorial : ℂ) * (lapA A)^[j] u 0) =
      ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (quadJ A u τ - quadLead A * quadPoly A u k τ) := by
    simp only [quadJ, quadInt, quadExp, quadLead, quadPoly, quadCoeff]
    rw [Real.div_rpow (by positivity) hτpos.le]
    push_cast
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc (τ ^ ((n : ℝ) / 2))⁻¹ * ‖_‖ ≤ (τ ^ ((n : ℝ) / 2))⁻¹ * (C * τ ^ (-(k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (h τ hτ) (by positivity)
    _ = C * τ ^ (-((n : ℝ) / 2) - k - 1) := by
        rw [← Real.rpow_neg hτpos.le, mul_left_comm, ← Real.rpow_add hτpos]
        congr 2; ring

/-! ## Uniform constants

The induction above carries constants uniform in the amplitude once the leading term does:
`quadratic_phase_uniform` bounds the leading-term error by `C N(u) τ^{-n/2-1}` with `C` depending
only on `A` and `N(u) = |u(0)| + ∫ |ξ|² |𝓕(u e^{|x|²/2})(ξ)| dξ` (`quadNorm`). Order `k` then has
the error `C_k M_k(u) τ^{-n/2-k-1}`, `M_k(u) = Σ_{j ≤ k} N(Δ_A^j u)` (`quadSemi`). -/

section Uniform

open scoped FourierTransform

/-- `N(u) = |u(0)| + ∫ |ξ|² |𝓕(u e^{|x|²/2})(ξ)| dξ`, the norm of `quadratic_phase_uniform`. -/
noncomputable def quadNorm (u : (Fin n → ℝ) → ℂ) : ℝ :=
  ‖u 0‖ + ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (toEuc (gaussWeighted u)) ξ‖

/-- `M_k(u) = Σ_{j ≤ k} N(Δ_A^j u)`. -/
noncomputable def quadSemi (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), quadNorm ((lapA A)^[j] u)

lemma quadNorm_nonneg (u : (Fin n → ℝ) → ℂ) : 0 ≤ quadNorm u :=
  add_nonneg (norm_nonneg _) (integral_nonneg fun _ => by positivity)

lemma quadSemi_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ) :
    0 ≤ quadSemi A u k :=
  Finset.sum_nonneg fun _ _ => quadNorm_nonneg _

lemma quadSemi_zero (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) :
    quadSemi A u 0 = quadNorm u := by
  simp [quadSemi]

lemma quadSemi_lapA_le (A : Matrix (Fin n) (Fin n) ℂ) (u : (Fin n → ℝ) → ℂ) (k : ℕ) :
    quadSemi A (lapA A u) k ≤ quadSemi A u (k + 1) := by
  rw [quadSemi, quadSemi, Finset.sum_range_succ' _ (k + 1)]
  simp only [Function.iterate_succ_apply]
  linarith [quadNorm_nonneg ((lapA A)^[0] u)]

/-- The leading term for `J`, uniform: `‖J_u(τ) - c₀ u(0)‖ ≤ C N(u) τ⁻¹` for `τ ≥ τ₀`, with `C`,
`τ₀` depending only on `A`. -/
theorem quadJ_expansion_zero_uniform {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) :
    ∃ C τ₀ : ℝ, 0 ≤ C ∧ 0 < τ₀ ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ τ ≥ τ₀, ‖quadJ A u τ - quadLead A * quadPoly A u 0 τ‖ ≤
        C * quadSemi A u 0 * τ ^ (-((0 : ℕ) : ℝ) - 1) := by
  obtain ⟨C, τ₀, hτ₀, h⟩ := quadratic_phase_uniform hA hIm hdet
  refine ⟨max C 0, τ₀, le_max_right _ _, hτ₀, fun u hu hus τ hτ => ?_⟩
  have hτpos : 0 < τ := hτ₀.trans_le hτ
  have hr : 0 < τ ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hτpos _
  have e : quadJ A u τ - quadLead A * quadPoly A u 0 τ =
      ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((∫ x, u x * cexp (I * τ * qform A x / 2)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) * u 0) := by
    have hpow : ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← ofReal_mul, Real.div_rpow (by positivity) hτpos.le, mul_div_cancel₀ _ hr.ne']
    simp only [quadJ, quadInt, quadExp, quadLead, quadPoly, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, Complex.ofReal_one, one_mul, quadCoeff_zero]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hpow]
  have hN : quadSemi A u 0 = quadNorm u := quadSemi_zero A u
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hN]
  have h1 := h u hu hus τ hτ
  have hN0 := quadNorm_nonneg u
  calc τ ^ ((n : ℝ) / 2) * ‖_‖
      ≤ τ ^ ((n : ℝ) / 2) * (max C 0 * quadNorm u * τ ^ (-((n : ℝ) / 2) - 1)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hr.le
        have ht : 0 ≤ τ ^ (-((n : ℝ) / 2) - 1) := Real.rpow_nonneg hτpos.le _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0) ht
    _ = max C 0 * quadNorm u * τ ^ (-((0 : ℕ) : ℝ) - 1) := by
        rw [mul_left_comm, ← Real.rpow_add hτpos]
        congr 2; push_cast; ring

/-- **Every order for `J`, uniform in the amplitude**: there is `τ₀`, depending only on `A`, and
for each `k` a constant `C`, depending only on `A` and `k`, with
`‖J_u(τ) - c₀ P_k(u)(τ)‖ ≤ C M_k(u) τ^{-k-1}` for all smooth compactly supported `u`, `τ ≥ τ₀`. -/
theorem quadJ_expansion_uniform {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u →
      HasCompactSupport u → ∀ τ ≥ τ₀,
        ‖quadJ A u τ - quadLead A * quadPoly A u k τ‖ ≤ C * quadSemi A u k * τ ^ (-(k : ℝ) - 1) := by
  obtain ⟨C₀, τ₀, hC₀, hτ₀, h₀⟩ := quadJ_expansion_zero_uniform hA hIm hdet
  refine ⟨τ₀, hτ₀, fun k => ?_⟩
  induction k with
  | zero => exact ⟨C₀, hC₀, h₀⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih
    refine ⟨C₁ / 2 / ((k : ℝ) + 2), by positivity, fun u hu hus τ hτ => ?_⟩
    set S := quadSemi A (lapA A u) k with hS
    set E : ℝ → ℂ := fun τ => quadJ A u τ - quadLead A * quadPoly A u (k + 1) τ
    set E' : ℝ → ℂ := fun τ => -(I / (2 * τ ^ 2)) *
      (quadJ A (lapA A u) τ - quadLead A * quadPoly A (lapA A u) k τ)
    have hd : ∀ s, τ₀ ≤ s → HasDerivAt E (E' s) s := by
      intro s hs
      have hs0 : 0 < s := hτ₀.trans_le hs
      have := (hasDerivAt_quadJ hA hdet hu hus hs0).sub
        ((hasDerivAt_quadPoly A u k hs0.ne').const_mul (quadLead A))
      convert this using 1
      simp only [E']; ring
    have hc : ContinuousOn E' (Ici τ₀) := by
      intro s hs
      have hs0 : 0 < s := hτ₀.trans_le hs
      have hs0' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ ((continuousAt_quadJ hA hdet (contDiff_lapA A hu)
        (hasCompactSupport_lapA A hus) hs0).sub
          ((continuousAt_quadPoly A _ k hs0.ne').const_mul _))
      refine ContinuousAt.neg (continuousAt_const.div ?_ ?_)
      · exact continuousAt_const.mul (continuous_ofReal.continuousAt.pow 2)
      · simpa using hs0'
    have hb : ∀ s, τ₀ ≤ s → ‖E' s‖ ≤ C₁ * S / 2 * s ^ (-(((k : ℝ) + 2) + 1)) := by
      intro s hs
      have hs0 : 0 < s := hτ₀.trans_le hs
      simp only [E']
      rw [norm_mul, norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_two, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have h1 := h₁ (lapA A u) (contDiff_lapA A hu) (hasCompactSupport_lapA A hus) s hs
      have e : s ^ (-(((k : ℝ) + 2) + 1)) = (s ^ 2)⁻¹ * s ^ (-(k : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
        congr 1; push_cast; ring
      rw [e]
      have hs2 : 0 < s ^ 2 := by positivity
      calc 1 / (2 * s ^ 2) * ‖_‖ ≤ 1 / (2 * s ^ 2) * (C₁ * S * s ^ (-(k : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₁ * S / 2 * ((s ^ 2)⁻¹ * s ^ (-(k : ℝ) - 1)) := by field_simp
    have hlim : Tendsto E atTop (𝓝 0) := by
      have hJ : Tendsto (fun τ => quadJ A u τ - quadLead A * quadPoly A u 0 τ) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
          ((eventually_ge_atTop τ₀).mono fun τ hτ => h₀ u hu hus τ hτ) ?_
        have : Tendsto (fun τ : ℝ => τ ^ (-((0 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
          refine (tendsto_rpow_neg_atTop (y := 1) one_pos).congr fun τ => ?_
          norm_num
        simpa using this.const_mul (C₀ * quadSemi A u 0)
      have hP : Tendsto (fun τ => quadPoly A u 0 τ - quadPoly A u (k + 1) τ) atTop (𝓝 0) := by
        simpa using (tendsto_quadPoly A u 0).sub (tendsto_quadPoly A u (k + 1))
      have := hJ.add (hP.const_mul (quadLead A))
      simp only [mul_zero, add_zero] at this
      refine this.congr fun τ => ?_
      simp only [E]; ring
    have hτpos : 0 < τ := hτ₀.trans_le hτ
    have := norm_le_of_hasDerivAt_of_tendsto (p := (k : ℝ) + 2) hτ₀ (by positivity) hd hc hb
      hlim τ hτ
    have hSle : S ≤ quadSemi A u (k + 1) := quadSemi_lapA_le A u k
    have hpow : 0 ≤ τ ^ (-((k : ℝ) + 2)) := Real.rpow_nonneg hτpos.le _
    refine this.trans ?_
    rw [show (-((k + 1 : ℕ) : ℝ) - 1) = -((k : ℝ) + 2) by push_cast; ring]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc C₁ * S / 2 / ((k : ℝ) + 2) * τ ^ (-((k : ℝ) + 2))
        = C₁ / 2 / ((k : ℝ) + 2) * S * τ ^ (-((k : ℝ) + 2)) := by ring
      _ ≤ C₁ / 2 / ((k : ℝ) + 2) * quadSemi A u (k + 1) * τ ^ (-((k : ℝ) + 2)) := by
        gcongr

/-- **The quadratic-phase lemma to every order, uniform in the amplitude** (Hörmander,
Lemma 7.7.3, with a Fourier norm): for `A` complex symmetric with `det A ≠ 0` and
`Im ⟨A x, x⟩ ≥ 0` there is `τ₀ > 0`, and for each `k` a constant `C`, depending only on `A` and
`k`, such that for every smooth compactly supported `u` and `τ ≥ τ₀`
`|∫ u e^{iτ⟨A x, x⟩/2} - (2π/τ)^{n/2} invSqrtDet(-iA) Σ_{j ≤ k} τ^{-j} (i/2)^j/j! (Δ_A^j u)(0)|
  ≤ C M_k(u) τ^{-n/2-k-1}`,
with `M_k(u) = Σ_{j ≤ k} (|Δ_A^j u(0)| + ∫ |ξ|² |𝓕(Δ_A^j u · e^{|x|²/2})(ξ)| dξ)` (`quadSemi`).
Theorem 7.7.5 bounds the error of the full expansion by `Σ_{|α| ≤ 2k} sup |D^α u|`; this
Fourier norm of `u e^{|x|²/2}` and of `Δ_A^j u e^{|x|²/2}` is a different seminorm, needing more
derivatives, and is not compared with it here. -/
theorem quadratic_phase_expansion_uniform {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hIm : ∀ x, 0 ≤ (qform A x).im) (hdet : A.det ≠ 0) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ u →
      HasCompactSupport u → ∀ τ ≥ τ₀,
        ‖(∫ x, u x * cexp (I * τ * qform A x / 2)) -
          ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) *
            ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
              ((I / 2) ^ j / (j.factorial : ℂ) * (lapA A)^[j] u 0)‖ ≤
          C * quadSemi A u k * τ ^ (-((n : ℝ) / 2) - k - 1) := by
  obtain ⟨τ₀, hτ₀, hk⟩ := quadJ_expansion_uniform hA hIm hdet
  refine ⟨τ₀, hτ₀, fun k => ?_⟩
  obtain ⟨C, hC, h⟩ := hk k
  refine ⟨C, hC, fun u hu hus τ hτ => ?_⟩
  have hτpos : 0 < τ := hτ₀.trans_le hτ
  have hr : 0 < τ ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hτpos _
  have hrc : ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have e : (∫ x, u x * cexp (I * τ * qform A x / 2)) -
        ((2 * π / τ) ^ ((n : ℝ) / 2) : ℝ) * invSqrtDet (-I • A) *
          ∑ j ∈ range (k + 1), ((τ⁻¹ ^ j : ℝ) : ℂ) *
            ((I / 2) ^ j / (j.factorial : ℂ) * (lapA A)^[j] u 0) =
      ((τ ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (quadJ A u τ - quadLead A * quadPoly A u k τ) := by
    simp only [quadJ, quadInt, quadExp, quadLead, quadPoly, quadCoeff]
    rw [Real.div_rpow (by positivity) hτpos.le]
    push_cast
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc (τ ^ ((n : ℝ) / 2))⁻¹ * ‖_‖
      ≤ (τ ^ ((n : ℝ) / 2))⁻¹ * (C * quadSemi A u k * τ ^ (-(k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (h u hu hus τ hτ) (by positivity)
    _ = C * quadSemi A u k * τ ^ (-((n : ℝ) / 2) - k - 1) := by
        rw [← Real.rpow_neg hτpos.le, mul_left_comm, ← Real.rpow_add hτpos]
        congr 2; ring

end Uniform

end Lightlike.Oscillatory
