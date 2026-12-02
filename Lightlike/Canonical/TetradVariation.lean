import Lightlike.Canonical.ConnectionEquation
import Lightlike.Spacetime.VariationExchange

/-!
# The first variation of a tetrad action density at a point

The Palatini density `det e · e^α_I e^β_J F_αβ^{IJ}`, the dual (Holst) term `det e · e^α_I e^β_J ε^{IJ}_{KL} F_αβ^{KL}`
and the Holst density of `Lightlike/Canonical/Holst.lean` are all of the form

`frameDensity c e ω x = det e · Σ e^α_I e^β_J c_{IJKL} (F_αβ η)_{KL}`

for a fixed coefficient array `c` (`palatiniCoeff`, `starCoeff`, `holstCoeff γ`; `palatiniDensity_eq`,
`holstStarDensity_eq`, `holstDensity_eq`). This file computes, for every `c`, the derivative at `t = 0` of the density
of `(e + t δe, ω + t δω)` at a point (`hasDerivAt_frameDensity`): with `f = e⁻¹`,

`det e · tr(f δe) · S − det e · Σ c ((f δe f)^α_I f^β_J + f^α_I (f δe f)^β_J) (F_αβ η)_{KL} + det e · Σ f f c (δF_αβ η)_{KL}`

(`frameVar`), where `S` is the sum of the density and `δF_αβ = D_α δω_β − D_β δω_α` with
`D_α δω_β = ∂_α δω_β + [ω_α, δω_β]` (`covVar`), from the expansion of the curvature of `ω + t δω`
(`gaugeCurv_add_smul`). It also shows that the family `(t, x) ↦ frameDensity c (e + t δe) (ω + t δω) x` is `C¹` near
`(0, x)` for `x` in an open set where `e` and `ω` are smooth and `det e x ≠ 0` (`contDiffAt_frameDensity_family`), the
hypothesis of differentiation under the integral sign (`Lightlike.hasDerivAt_integral_family`).
-/

open Matrix
open scoped ContDiff Topology

noncomputable section

namespace Lightlike.Canonical

/-! ## The densities as frame densities -/

/-- **The frame density with coefficients `c`**: `det e · Σ e^α_I e^β_J c_{IJKL} (F_αβ η)_{KL}`, `F = gaugeCurv ω`. -/
def frameDensity (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (e x).det * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
    (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K L * (gaugeCurv om x α β * etaI) K L

/-- The coefficients of the Palatini term: `c_{IJKL} = δ_IK δ_JL`. -/
def palatiniCoeff (I J K L : Fin 4) : ℝ := if I = K ∧ J = L then 1 else 0

/-- The coefficients of the dual (Holst) term: `c_{IJKL} = η_II η_JJ ε_IJKL`. -/
def starCoeff (I J K L : Fin 4) : ℝ := etaI I I * etaI J J * eps4 I J K L

/-- The coefficients of the Holst density `½ (P − (1/γ) · ½ ⋆P)`. -/
def holstCoeff (γ : ℝ) (I J K L : Fin 4) : ℝ :=
  (1 / 2) * (palatiniCoeff I J K L - (1 / γ) * ((1 / 2) * starCoeff I J K L))

/-- The Palatini density is the frame density with `palatiniCoeff`. -/
lemma palatiniDensity_eq (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    palatiniDensity e om x = frameDensity palatiniCoeff e om x := by
  unfold palatiniDensity frameDensity palatiniCoeff
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun J _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_eq_single I (fun K _ hK => by simp [Ne.symm hK]) (by simp)]
  rw [Finset.sum_eq_single J (fun L _ hL => by simp [Ne.symm hL]) (by simp)]
  simp

/-- The dual term is the frame density with `starCoeff`. -/
lemma holstStarDensity_eq (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    holstStarDensity e om x = frameDensity starCoeff e om x := by
  unfold holstStarDensity frameDensity starCoeff
  rfl

/-- The frame density is linear in its coefficients. -/
lemma frameDensity_linear (a b : ℝ) (c c' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    frameDensity (fun I J K L => a * c I J K L + b * c' I J K L) e om x =
      a * frameDensity c e om x + b * frameDensity c' e om x := by
  unfold frameDensity
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => by ring

/-- **The Holst density is the frame density with `holstCoeff γ`** (for every `γ`; at `γ = 0` Lean's `1/0 = 0` makes
it `½` the Palatini density). -/
lemma holstDensity_eq (γ : ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    holstDensity γ e om x = frameDensity (holstCoeff γ) e om x := by
  have h := frameDensity_linear (1 / 2) (-(1 / 2) * ((1 / γ) * (1 / 2))) palatiniCoeff starCoeff e om x
  have hc : (fun I J K L => (1 / 2) * palatiniCoeff I J K L + -(1 / 2) * ((1 / γ) * (1 / 2)) * starCoeff I J K L) =
      holstCoeff γ := by
    funext I J K L; unfold holstCoeff; ring
  rw [hc] at h
  rw [h, holstDensity, palatiniDensity_eq, holstStarDensity_eq]
  ring

/-! ## The curvature of `ω + t δω` -/

/-- `D_α δω_β = ∂_α δω_β + [ω_α, δω_β]`. -/
def covVar (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  pdMat α (fun y => dom y β) x + (om x α * dom x β - dom x β * om x α)

/-- `∂_μ (t A) = t ∂_μ A` for `A` differentiable at `x`. -/
lemma pdMat_smul {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (t : ℝ) (μ : Fin 4) :
    pdMat μ (fun y => t • A y) x = t • pdMat μ A x := by
  ext i j
  simp only [pdMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact Lightlike.pd_const_mul t (hA i j) μ

/-- **The curvature of `ω + t δω`**: `F_αβ + t (D_α δω_β − D_β δω_α) + t² [δω_α, δω_β]`, for `ω`, `δω`
differentiable at `x`. -/
lemma gaugeCurv_add_smul {om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hom : ∀ μ i j, DifferentiableAt ℝ (fun y => om y μ i j) x)
    (hdom : ∀ μ i j, DifferentiableAt ℝ (fun y => dom y μ i j) x) (t : ℝ) (α β : Fin 4) :
    gaugeCurv (fun y μ => om y μ + t • dom y μ) x α β =
      gaugeCurv om x α β + t • (covVar om dom x α β - covVar om dom x β α) +
        t ^ 2 • (dom x α * dom x β - dom x β * dom x α) := by
  have hs : ∀ μ i j, DifferentiableAt ℝ (fun y => (t • dom y μ) i j) x := fun μ i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact (hdom μ i j).const_mul t
  have h1 : ∀ μ ν, pdMat μ (fun y => om y ν + t • dom y ν) x = pdMat μ (fun y => om y ν) x +
      t • pdMat μ (fun y => dom y ν) x := fun μ ν => by
    rw [pdMat_add (fun i j => hom ν i j) (fun i j => hs ν i j), pdMat_smul (fun i j => hdom ν i j)]
  simp only [gaugeCurv, covVar, h1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  module

/-! ## The first variation at a point -/

/-- **The first variation of the frame density at `x`** in the direction `(δe, δω)` (see the module docstring). -/
def frameVar (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (e x).det * ((e x)⁻¹ * de x).trace * (∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
    (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K L * (gaugeCurv om x α β * etaI) K L) +
  (e x).det * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
    ((-((e x)⁻¹ * de x * (e x)⁻¹) α I * (e x)⁻¹ β J + (e x)⁻¹ α I * -((e x)⁻¹ * de x * (e x)⁻¹) β J) *
        c I J K L * (gaugeCurv om x α β * etaI) K L +
      (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K L *
        ((covVar om dom x α β - covVar om dom x β α) * etaI) K L)

/-- **The pointwise first variation**: `d/dt frameDensity c (e + t δe) (ω + t δω) x = frameVar c e ω δe δω x` at
`t = 0`, for `det e x ≠ 0` and `ω`, `δω` differentiable at `x`. -/
theorem hasDerivAt_frameDensity (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {x : Fin 4 → ℝ} (hx : (e x).det ≠ 0)
    (hom : ∀ μ i j, DifferentiableAt ℝ (fun y => om y μ i j) x)
    (hdom : ∀ μ i j, DifferentiableAt ℝ (fun y => dom y μ i j) x) :
    HasDerivAt (fun t : ℝ => frameDensity c (fun y => e y + t • de y) (fun y μ => om y μ + t • dom y μ) x)
      (frameVar c e om de dom x) 0 := by
  set E := e x with hE
  set Δ := de x with hΔ
  set Fm : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun α β => gaugeCurv om x α β with hFm
  set Gm : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun α β => covVar om dom x α β - covVar om dom x β α with hGm
  set Hm : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun α β => dom x α * dom x β - dom x β * dom x α with hHm
  have hfun : (fun t : ℝ => frameDensity c (fun y => e y + t • de y) (fun y μ => om y μ + t • dom y μ) x) =
      fun t => (E + t • Δ).det * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
        (E + t • Δ)⁻¹ α I * (E + t • Δ)⁻¹ β J * c I J K L * ((Fm α β + t • Gm α β + t ^ 2 • Hm α β) * etaI) K L := by
    funext t
    simp only [frameDensity, gaugeCurv_add_smul hom hdom t]
    rfl
  rw [hfun]
  have hdet : HasDerivAt (fun t : ℝ => (E + t • Δ).det) (E.det * (E⁻¹ * Δ).trace) 0 := by
    have h := Lightlike.hasDerivAt_det_path (fun t => E + t • Δ) Δ (fun i j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ i j)).const_add (E i j)) (by simpa using hx)
    simpa using h
  have hinv : ∀ i j, HasDerivAt (fun t : ℝ => (E + t • Δ)⁻¹ i j) (-(E⁻¹ * Δ * E⁻¹) i j) 0 :=
    fun i j => Lightlike.hasDerivAt_inv_add_smul E Δ hx i j
  have hQ : ∀ α β K L, HasDerivAt (fun t : ℝ => ((Fm α β + t • Gm α β + t ^ 2 • Hm α β) * etaI) K L)
      ((Gm α β * etaI) K L) 0 := by
    intro α β K L
    have hlin : (fun t : ℝ => ((Fm α β + t • Gm α β + t ^ 2 • Hm α β) * etaI) K L) =
        fun t => (Fm α β * etaI) K L + t * (Gm α β * etaI) K L + t ^ 2 * (Hm α β * etaI) K L := by
      funext t
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hlin]
    have h1 : HasDerivAt (fun t : ℝ => t * (Gm α β * etaI) K L) ((Gm α β * etaI) K L) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((Gm α β * etaI) K L)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (Hm α β * etaI) K L) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((Hm α β * etaI) K L))
    simpa using ((hasDerivAt_const (0 : ℝ) ((Fm α β * etaI) K L)).fun_add h1).fun_add h2
  have hS : HasDerivAt (fun t : ℝ => ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
      (E + t • Δ)⁻¹ α I * (E + t • Δ)⁻¹ β J * c I J K L * ((Fm α β + t • Gm α β + t ^ 2 • Hm α β) * etaI) K L)
      (∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
        ((-(E⁻¹ * Δ * E⁻¹) α I * E⁻¹ β J + E⁻¹ α I * -(E⁻¹ * Δ * E⁻¹) β J) * c I J K L * (Fm α β * etaI) K L +
          E⁻¹ α I * E⁻¹ β J * c I J K L * (Gm α β * etaI) K L)) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.fun_sum fun I _ =>
      HasDerivAt.fun_sum fun J _ => HasDerivAt.fun_sum fun K _ => HasDerivAt.fun_sum fun L _ => ?_
    have h := (((hinv α I).fun_mul (hinv β J)).mul_const (c I J K L)).fun_mul (hQ α β K L)
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    convert h using 1
  have h := hdet.fun_mul hS
  simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact h.congr_deriv rfl

/-! ## Smoothness of the family -/

/-- The determinant of a matrix with entries `C^m` at `p` is `C^m` at `p`. -/
lemma contDiffAt_det_entries {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F → Matrix (Fin 4) (Fin 4) ℝ}
    {p : F} {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun q => M q i j) p) :
    ContDiffAt ℝ m (fun q => (M q).det) p := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  have : ContDiffAt ℝ m (fun q => ∏ i, M q (σ i) i) p := by
    have h := contDiffAt_prod (t := Finset.univ) (f := fun i q => M q (σ i) i) (fun i _ => hM (σ i) i)
    simpa using h
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- The entries of the inverse of a matrix with `C^m` entries and nonzero determinant at `p` are `C^m` at `p`. -/
lemma contDiffAt_inv_entries {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F → Matrix (Fin 4) (Fin 4) ℝ}
    {p : F} {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun q => M q i j) p) (hp : (M p).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ m (fun q => (M q)⁻¹ i j) p := by
  have hd := contDiffAt_det_entries hM
  have ha : ContDiffAt ℝ m (fun q => (M q).adjugate i j) p := by
    simp only [Matrix.adjugate_apply]
    refine contDiffAt_det_entries fun a b => ?_
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne h]; exact hM a b
  have : (fun q => (M q)⁻¹ i j) = fun q => ((M q).det)⁻¹ * (M q).adjugate i j := by
    funext q; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact (hd.inv hp).mul ha

/-- **The family of frame densities is `C¹` near `(0, x)`**: for `e` and `ω` smooth on the open `U`, `δe` and `δω`
smooth, `x ∈ U` and `det e x ≠ 0`, `(t, y) ↦ frameDensity c (e + t δe) (ω + t δω) y` is `C¹` at `(0, x)`. -/
theorem contDiffAt_frameDensity_family (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U)
    (hde : ∀ i j, ContDiff ℝ ∞ (fun y => de y i j)) (hdom : ∀ μ i j, ContDiff ℝ ∞ (fun y => dom y μ i j))
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hdet : (e x).det ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) =>
      frameDensity c (fun y => e y + p.1 • de y) (fun y μ => om y μ + p.1 • dom y μ) p.2) (0, x) := by
  set p₀ : ℝ × (Fin 4 → ℝ) := (0, x) with hp₀
  have hUp : ∀ᶠ p in 𝓝 p₀, p.2 ∈ U := (continuous_snd.continuousAt (x := p₀)).preimage_mem_nhds (hU.mem_nhds hx)
  -- atoms
  have aSnd : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => f p.2) p₀ :=
    fun hf => ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).comp p₀ contDiffAt_snd
  have aSndG : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => f p.2) p₀ :=
    fun hf => ((hf.contDiffAt).of_le (by simp)).comp p₀ contDiffAt_snd
  have aFst : ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => p.1) p₀ := contDiffAt_fst
  have hdomU : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => dom y μ i j) U := fun μ i j => (hdom μ i j).contDiffOn
  have pdOm : ∀ ν μ i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => Lightlike.pd ν (fun y => om y μ i j) p.2) p₀ :=
    fun ν μ i j => aSnd (Lightlike.contDiffOn_pd (hom μ i j) hU ν)
  have pdDom : ∀ ν μ i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => Lightlike.pd ν (fun y => dom y μ i j) p.2) p₀ :=
    fun ν μ i j => aSnd (Lightlike.contDiffOn_pd (hdomU μ i j) hU ν)
  -- the matrix `e + t δe` and its inverse
  have hM : ∀ i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => (e p.2 + p.1 • de p.2) i j) p₀ := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (aSnd (he i j)).add (aFst.mul (aSndG (hde i j)))
  have hM0 : (e p₀.2 + p₀.1 • de p₀.2).det ≠ 0 := by simpa [hp₀] using hdet
  have hD := contDiffAt_det_entries hM
  have hI := contDiffAt_inv_entries hM hM0
  -- the curvature entries
  have mulE : ∀ {A B : ℝ × (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ},
      (∀ i j, ContDiffAt ℝ 1 (fun p => A p i j) p₀) → (∀ i j, ContDiffAt ℝ 1 (fun p => B p i j) p₀) →
      ∀ i j, ContDiffAt ℝ 1 (fun p => (A p * B p) i j) p₀ := fun hA hB i j => by
    simp only [Matrix.mul_apply]; exact ContDiffAt.sum fun k _ => (hA i k).mul (hB k j)
  have hOm : ∀ μ i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => om p.2 μ i j) p₀ := fun μ i j => aSnd (hom μ i j)
  have hDom : ∀ μ i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => dom p.2 μ i j) p₀ := fun μ i j =>
    aSndG (hdom μ i j)
  set Q : Fin 4 → Fin 4 → ℝ × (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun α β p =>
    gaugeCurv om p.2 α β + p.1 • (covVar om dom p.2 α β - covVar om dom p.2 β α) +
      p.1 ^ 2 • (dom p.2 α * dom p.2 β - dom p.2 β * dom p.2 α) with hQdef
  have hcov : ∀ α β i j, ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => covVar om dom p.2 α β i j) p₀ := by
    intro α β i j
    simp only [covVar, Matrix.add_apply, Matrix.sub_apply, pdMat, Matrix.of_apply]
    exact (pdDom α β i j).add ((mulE (fun i j => hOm α i j) (fun i j => hDom β i j) i j).sub
      (mulE (fun i j => hDom β i j) (fun i j => hOm α i j) i j))
  have hQc : ∀ α β i j, ContDiffAt ℝ 1 (fun p => Q α β p i j) p₀ := by
    intro α β i j
    simp only [hQdef, gaugeCurv, pdMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    refine (((((pdOm α β i j).sub (pdOm β α i j)).add (mulE (fun i j => hOm α i j) (fun i j => hOm β i j) i j)).sub
      (mulE (fun i j => hOm β i j) (fun i j => hOm α i j) i j)).add
      (aFst.mul ((hcov α β i j).sub (hcov β α i j)))).add ((aFst.pow 2).mul
        ((mulE (fun i j => hDom α i j) (fun i j => hDom β i j) i j).sub
          (mulE (fun i j => hDom β i j) (fun i j => hDom α i j) i j)))
  have hQη : ∀ α β K L, ContDiffAt ℝ 1 (fun p => (Q α β p * etaI) K L) p₀ := fun α β K L =>
    mulE (B := fun _ => etaI) (fun i j => hQc α β i j) (fun _ _ => contDiffAt_const) K L
  have hRHS : ContDiffAt ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => (e p.2 + p.1 • de p.2).det * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
      (e p.2 + p.1 • de p.2)⁻¹ α I * (e p.2 + p.1 • de p.2)⁻¹ β J * c I J K L * (Q α β p * etaI) K L) p₀ :=
    hD.mul (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ContDiffAt.sum fun I _ => ContDiffAt.sum fun J _ =>
      ContDiffAt.sum fun K _ => ContDiffAt.sum fun L _ =>
        (((hI α I).mul (hI β J)).mul contDiffAt_const).mul (hQη α β K L))
  refine hRHS.congr_of_eventuallyEq ?_
  filter_upwards [hUp] with p hp
  have hd1 : ∀ μ i j, DifferentiableAt ℝ (fun y => om y μ i j) p.2 := fun μ i j =>
    Lightlike.differentiableAt_of_contDiffOn (hom μ i j) hU hp
  have hd2 : ∀ μ i j, DifferentiableAt ℝ (fun y => dom y μ i j) p.2 := fun μ i j =>
    ((hdom μ i j).differentiable (by simp)).differentiableAt
  simp only [frameDensity, hQdef, gaugeCurv_add_smul hd1 hd2 p.1]

end Lightlike.Canonical
