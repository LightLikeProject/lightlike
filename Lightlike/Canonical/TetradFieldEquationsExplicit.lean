import Lightlike.Canonical.TetradVariation
import Lightlike.Spacetime.VariationIntegral

/-!
# The Euler–Lagrange equations of tetrad actions

For a frame density `frameDensity c` (`Lightlike/Canonical/TetradVariation.lean`; the Palatini, dual and Holst
densities are of this form), a tetrad `e` and a connection `ω` smooth on an open `U ⊆ ℝ⁴` with `det e ≠ 0` there,
`(e, ω)` is a critical point of the action (`IsActionCritical`, variations of compact support in `U`, the variation
of `ω` Lorentz-valued) **exactly when the explicit Euler–Lagrange equations hold on `U`**
(`isActionCritical_frame_iff`):

* the **tetrad equations** `tetradEL c e ω x K μ = 0`: the coefficient of `δe^K_μ` in the first variation, i.e. the
  first variation of the density at `x` in the direction of the unit matrix `E_{Kμ}`, with `δω = 0` (a closed
  algebraic expression in `e`, `e⁻¹` and the curvature of `ω`: no derivative of `e`);
* the **connection equations** `connEL c e ω x β P Q = W^β_{PQ} η_{QQ} − W^β_{QP} η_{PP} = 0`, the part of the
  coefficient `W^β_{PQ}` of `δω_β^P_Q` (after an integration by parts) that pairs with `so(1, 3)`, where with
  `Ẑ^{αβ}_{KL} = Z^{αβ}_{KL} − Z^{βα}_{KL}`, `Z^{αβ}_{KL} = det e · Σ_IJ e^α_I e^β_J c_{IJKL}` (`frameZ`, `frameZhat`):
  `W^β_{PQ} = Σ_α (−∂_α Ẑ^{αβ}_{PQ} η_{QQ} + Σ_K Ẑ^{αβ}_{KQ} η_{QQ} ω_α^K_P − Σ_L Ẑ^{αβ}_{PL} η_{LL} ω_α^Q_L)`
  (`connW`).

The steps: the first variation under the integral sign (`hasDerivAt_integral_frameDensity`, from
`Lightlike.hasDerivAt_integral_family` and the pointwise variation `hasDerivAt_frameDensity`); its split into the
tetrad part, linear in `δe` (`frameVar_tetrad`), and the connection part, which is `Σ δω W` plus coordinate
derivatives of compactly supported functions (`frameVar_conn`), whose integrals vanish (`setIntegral_pd_eq_zero`);
and the fundamental lemma of the calculus of variations on the open set `U`
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) with the continuity of the coefficients.
-/

open Matrix MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Lightlike.Canonical

/-! ## The coefficients -/

/-- `Z^{αβ}_{KL} = det e · Σ_IJ e^α_I e^β_J c_{IJKL}`. -/
def frameZ (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (α β K L : Fin 4) : ℝ :=
  (e x).det * ∑ I, ∑ J, (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K L

/-- `Ẑ^{αβ}_{KL} = Z^{αβ}_{KL} − Z^{βα}_{KL}`. -/
def frameZhat (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (α β K L : Fin 4) : ℝ :=
  frameZ c e x α β K L - frameZ c e x β α K L

/-- **The tetrad Euler–Lagrange expression**: the first variation of the frame density at `x` in the direction of the
unit matrix `E_{Kμ}` of the tetrad, with `δω = 0`. -/
def tetradEL (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (K μ : Fin 4) : ℝ :=
  frameVar c e om (fun _ => Matrix.single K μ (1 : ℝ)) (fun _ _ => 0) x

/-- The coefficient `W^β_{PQ}` of `δω_β^P_Q` in the first variation, after an integration by parts. -/
def connW (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (β P Q : Fin 4) : ℝ :=
  ∑ α, (-(Lightlike.pd α (fun y => frameZhat c e y α β P Q) x) * etaI Q Q +
    ∑ K, frameZhat c e x α β K Q * etaI Q Q * om x α K P - ∑ L, frameZhat c e x α β P L * etaI L L * om x α Q L)

/-- **The connection Euler–Lagrange expression**: `W^β_{PQ} η_{QQ} − W^β_{QP} η_{PP}`, the part of `W` that pairs
with `so(1, 3)`. -/
def connEL (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (β P Q : Fin 4) : ℝ :=
  connW c e om x β P Q * etaI Q Q - connW c e om x β Q P * etaI P P

/-! ## Splitting the pointwise variation -/

/-- `D_α 0 = 0`. -/
lemma covVar_zero (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    covVar om (fun _ _ => 0) x α β = 0 := by
  ext i j
  simp [covVar, pdMat, Lightlike.pd_const]

/-- The first variation splits into the tetrad part and the connection part. -/
lemma frameVar_split (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    frameVar c e om de dom x = frameVar c e om de (fun _ _ => 0) x + frameVar c e om (fun _ => 0) dom x := by
  simp only [frameVar, covVar_zero, sub_self, Matrix.zero_apply, Matrix.trace_zero,
    neg_zero, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_add_distrib, mul_add]
  ring

/-- The tetrad part as a function of the matrix `δe(x)`. -/
private def tetradPart (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (e x).det * ((e x)⁻¹ * A).trace * (∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
    (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K L * (gaugeCurv om x α β * etaI) K L) +
  (e x).det * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
    ((-((e x)⁻¹ * A * (e x)⁻¹) α I * (e x)⁻¹ β J + (e x)⁻¹ α I * -((e x)⁻¹ * A * (e x)⁻¹) β J) *
        c I J K L * (gaugeCurv om x α β * etaI) K L)

private lemma frameVar_eq_tetradPart (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : frameVar c e om de (fun _ _ => 0) x = tetradPart c e om x (de x) := by
  simp only [frameVar, tetradPart, covVar_zero, sub_self, Matrix.zero_mul, Matrix.zero_apply, mul_zero, add_zero]

/-- The tetrad part as a linear map of `δe(x)`. -/
private def tetradPartL (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun := tetradPart c e om x
  map_add' A B := by
    simp only [tetradPart, Matrix.trace_add, Matrix.add_apply, neg_add, add_mul,
      mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r A := by
    simp only [tetradPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    ring_nf
    simp only [Finset.mul_sum]
    refine congrArg₂ _ ?_ ?_ <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

/-- **The tetrad part is `Σ δe^K_μ · tetradEL^K_μ`.** -/
theorem frameVar_tetrad (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    frameVar c e om de (fun _ _ => 0) x = ∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ := by
  rw [frameVar_eq_tetradPart]
  have hA : de x = ∑ K, ∑ μ, de x K μ • Matrix.single K μ (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (de x)]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h := congrArg (tetradPartL c e om x) hA
  simp only [map_sum, map_smul, smul_eq_mul] at h
  refine h.trans (Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun μ _ => ?_)
  rw [tetradEL, frameVar_eq_tetradPart]
  rfl

/-- A reindexing of the commutator terms, for one pair `α, β`. -/
lemma comm_reindex (Z w d : Fin 4 → Fin 4 → ℝ) (η : Fin 4 → ℝ) :
    ∑ K, ∑ L, Z K L * η L * ∑ M, (w K M * d M L - d K M * w M L) =
      ∑ P, ∑ Q, d P Q * (∑ K, Z K Q * η Q * w K P - ∑ L, Z P L * η L * w Q L) := by
  simp only [Fin.sum_univ_four]
  ring

/-- The connection part of the first variation, before the integration by parts: `Σ Ẑ^{αβ}_{KL} (D_α δω_β)^K_L η_LL`. -/
lemma frameVar_conn_Zhat (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    frameVar c e om (fun _ => 0) dom x =
      ∑ α, ∑ β, ∑ K, ∑ L, frameZhat c e x α β K L * etaI L L * covVar om dom x α β K L := by
  have h1 : frameVar c e om (fun _ => 0) dom x = ∑ α, ∑ β, ∑ K, ∑ L, frameZ c e x α β K L *
      ((covVar om dom x α β - covVar om dom x β α) K L * etaI L L) := by
    simp only [frameVar, Matrix.trace_zero, Matrix.zero_apply, neg_zero, zero_mul,
      mul_zero, zero_add, add_zero]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
    rw [sum_swap_pairs, Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ => ?_
    simp only [frameZ, mul_etaI_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  rw [h1]
  simp only [Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, frameZhat]
  have h2 : ∑ α, ∑ β, ∑ K, ∑ L, frameZ c e x α β K L * (covVar om dom x β α K L * etaI L L) =
      ∑ α, ∑ β, ∑ K, ∑ L, frameZ c e x β α K L * etaI L L * covVar om dom x α β K L := by
    rw [Finset.sum_comm (f := fun α β => ∑ K, ∑ L, frameZ c e x α β K L * (covVar om dom x β α K L * etaI L L))]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun K _ =>
      Finset.sum_congr rfl fun L _ => by ring
  have h3 : ∑ α, ∑ β, ∑ K, ∑ L, frameZ c e x α β K L * (covVar om dom x α β K L * etaI L L) =
      ∑ α, ∑ β, ∑ K, ∑ L, frameZ c e x α β K L * etaI L L * covVar om dom x α β K L :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun K _ =>
      Finset.sum_congr rfl fun L _ => by ring
  rw [h2, h3]

/-- **The connection part of the first variation** at a point where `Ẑ` and `δω` are differentiable:
`Σ δω_β^P_Q W^β_{PQ}` plus the coordinate derivatives `∂_α (Ẑ^{αβ}_{PQ} η_QQ δω_β^P_Q)`. -/
theorem frameVar_conn (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (hZ : ∀ α β P Q, DifferentiableAt ℝ (fun y => frameZhat c e y α β P Q) x)
    (hdom : ∀ μ i j, DifferentiableAt ℝ (fun y => dom y μ i j) x) :
    frameVar c e om (fun _ => 0) dom x =
      ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q +
        ∑ α, ∑ β, ∑ P, ∑ Q, Lightlike.pd α (fun y => frameZhat c e y α β P Q * etaI Q Q * dom y β P Q) x := by
  rw [frameVar_conn_Zhat]
  have hpd : ∀ α β P Q, Lightlike.pd α (fun y => frameZhat c e y α β P Q * etaI Q Q * dom y β P Q) x =
      Lightlike.pd α (fun y => frameZhat c e y α β P Q) x * etaI Q Q * dom x β P Q +
        frameZhat c e x α β P Q * etaI Q Q * Lightlike.pd α (fun y => dom y β P Q) x := fun α β P Q => by
    rw [Lightlike.pd_mul ((hZ α β P Q).mul_const _) (hdom β P Q), Lightlike.pd_mul (hZ α β P Q)
      (differentiableAt_const _), Lightlike.pd_const]
    ring
  have hcov : ∀ α β K L, covVar om dom x α β K L = Lightlike.pd α (fun y => dom y β K L) x +
      ∑ M, (om x α K M * dom x β M L - dom x β K M * om x α M L) := fun α β K L => by
    simp [covVar, pdMat, Matrix.mul_apply, Finset.sum_sub_distrib]
  -- the commutator coefficients
  set cf : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β P Q =>
    ∑ K, frameZhat c e x α β K Q * etaI Q Q * om x α K P - ∑ L, frameZhat c e x α β P L * etaI L L * om x α Q L
    with hcf
  have hL : ∑ α, ∑ β, ∑ K, ∑ L, frameZhat c e x α β K L * etaI L L * covVar om dom x α β K L =
      ∑ α, ∑ β, ∑ P, ∑ Q, (frameZhat c e x α β P Q * etaI Q Q * Lightlike.pd α (fun y => dom y β P Q) x +
        dom x β P Q * cf α β P Q) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hc := comm_reindex (fun K L => frameZhat c e x α β K L) (fun K M => om x α K M)
      (fun M L => dom x β M L) (fun L => etaI L L)
    simp only [hcov, mul_add, Finset.sum_add_distrib]
    rw [hc]
  have hR1 : ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q =
      ∑ α, ∑ β, ∑ P, ∑ Q, (dom x β P Q * (-(Lightlike.pd α (fun y => frameZhat c e y α β P Q) x) * etaI Q Q) +
        dom x β P Q * cf α β P Q) := by
    have e1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        ∑ β, ∑ P, ∑ Q, ∑ α, G α β P Q = ∑ α, ∑ β, ∑ P, ∑ Q, G α β P Q := fun G => by
      simp only [Fin.sum_univ_four]; ring
    rw [← e1]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    simp only [connW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [hcf]
    ring
  rw [hL, hR1]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun P _ =>
    Finset.sum_congr rfl fun Q _ => ?_
  rw [hpd]
  ring

/-! ## Under the integral sign -/

variable {e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
  {U : Set (Fin 4 → ℝ)}

/-- The family `Φ(t, y)` of densities along `(e + t δe, ω + t δω)`. -/
private def famΦ (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × (Fin 4 → ℝ)) : ℝ :=
  frameDensity c (fun y => e y + p.1 • de y) (fun y μ => om y μ + p.1 • dom y μ) p.2

section Integral

variable (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hU : IsOpen U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
  (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U)
  {de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
  (hde : ∀ i j, ContDiff ℝ ∞ (fun y => de y i j)) (hdom : ∀ μ i j, ContDiff ℝ ∞ (fun y => dom y μ i j))
include hU he hdet hom hde hdom

/-- The `t`-derivative of the family at `(0, x)` is the pointwise first variation, for `x ∈ U`. -/
private lemma fderiv_famΦ {x : Fin 4 → ℝ} (hx : x ∈ U) :
    fderiv ℝ (famΦ c e de om dom) (0, x) (1, 0) = frameVar c e om de dom x := by
  have hΦ := contDiffAt_frameDensity_family c hU he hom hde hdom hx (hdet x hx)
  have hd := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Fin 4 → ℝ)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
  have h1 := hd.comp_hasDerivAt (0 : ℝ) hl
  have h2 := hasDerivAt_frameDensity c (e := e) (de := de) (om := om) (dom := dom) (hdet x hx)
    (fun μ i j => Lightlike.differentiableAt_of_contDiffOn (hom μ i j) hU hx)
    (fun μ i j => ((hdom μ i j).differentiable (by simp)).differentiableAt)
  exact h1.unique h2

/-- **The first variation of the action** over a compact `T ⊆ U`: `d/dt ∫_T frameDensity c (e + t δe) (ω + t δω)` at
`t = 0` is `∫_T frameVar c e ω δe δω`. -/
theorem hasDerivAt_integral_frameDensity {T : Set (Fin 4 → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U) :
    HasDerivAt (fun t : ℝ => ∫ x in T, frameDensity c (fun y => e y + t • de y) (fun y μ => om y μ + t • dom y μ) x)
      (∫ x in T, frameVar c e om de dom x) 0 := by
  have h := Lightlike.hasDerivAt_integral_family (μ := volume) hT (famΦ c e de om dom) (fun x hx =>
    contDiffAt_frameDensity_family c hU he hom hde hdom (hTU hx) (hdet x (hTU hx)))
  rw [setIntegral_congr_fun hT.isClosed.measurableSet
    (fun x hx => fderiv_famΦ c hU he hdet hom hde hdom (hTU hx))] at h
  exact h

/-- The pointwise first variation is continuous on `U`. -/
theorem continuousOn_frameVar : ContinuousOn (frameVar c e om de dom) U := by
  intro x hx
  have hΦ := contDiffAt_frameDensity_family c hU he hom hde hdom hx (hdet x hx)
  have hD : ContinuousAt (fun p => fderiv ℝ (famΦ c e de om dom) p (1, 0)) (0, x) :=
    ((hΦ.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have hc : ContinuousAt (fun y : Fin 4 → ℝ => fderiv ℝ (famΦ c e de om dom) (0, y) (1, 0)) x :=
    hD.comp (continuous_const.prodMk continuous_id).continuousAt
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [hU.mem_nhds hx] with y hy using fderiv_famΦ c hU he hdet hom hde hdom hy

end Integral

/-- A function smooth on the open `U` times a smooth function with support in `U` is smooth. -/
lemma contDiff_mul_of_tsupport {f g : (Fin 4 → ℝ) → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U) : ContDiff ℝ ∞ (fun y => f y * g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hy)).mul hg.contDiffAt
  · have hny : y ∉ tsupport g := fun h => hy (hs h)
    have hz : (fun y => f y * g y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hny] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- **The integral of a coordinate derivative of a smooth function supported in a compact `T` vanishes on `T`.** -/
lemma setIntegral_pd_eq_zero {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {T : Set (Fin 4 → ℝ)} (hT : IsCompact T)
    (hs : tsupport g ⊆ T) (α : Fin 4) : ∫ x in T, Lightlike.pd α g x = 0 := by
  have hc : HasCompactSupport g := hT.of_isClosed_subset (isClosed_tsupport g) hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · exact Lightlike.integral_pd_eq_zero g (hg.of_le (by simp)) hc α
  · have hny : x ∉ tsupport g := fun h => hx (hs h)
    rw [Lightlike.pd_congr (notMem_tsupport_iff_eventuallyEq.1 hny) α]
    exact Lightlike.pd_const α 0 x

/-- `Ẑ` is smooth on `U`. -/
lemma contDiffOn_frameZhat (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (α β K L : Fin 4) : ContDiffOn ℝ ∞ (fun y => frameZhat c e y α β K L) U := by
  have hD := Lightlike.contDiffOn_det he
  have hI := Lightlike.contDiffOn_inv_entry he hdet
  have hZ : ∀ a b, ContDiffOn ℝ ∞ (fun y => frameZ c e y a b K L) U := fun a b =>
    hD.mul (ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ => ((hI a I).mul (hI b J)).mul contDiffOn_const)
  exact (hZ α β).sub (hZ β α)

/-! ## The integrated first variation -/

/-- **The integrated first variation in Euler–Lagrange form**: `∫_T frameVar = ∫_T (Σ δe tetradEL + Σ δω W)` when the
variations are supported in the compact `T ⊆ U`. -/
theorem integral_frameVar_eq (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hU : IsOpen U)
    (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
    (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U)
    {de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hde : ∀ i j, ContDiff ℝ ∞ (fun y => de y i j)) (hdom : ∀ μ i j, ContDiff ℝ ∞ (fun y => dom y μ i j))
    {T : Set (Fin 4 → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U) (hsd : ∀ μ i j, tsupport (fun y => dom y μ i j) ⊆ T) :
    ∫ x in T, frameVar c e om de dom x =
      ∫ x in T, (∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ +
        ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q) := by
  set g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ :=
    fun α β P Q y => frameZhat c e y α β P Q * etaI Q Q * dom y β P Q with hgdef
  have hg : ∀ α β P Q, ContDiff ℝ ∞ (g α β P Q) := fun α β P Q =>
    contDiff_mul_of_tsupport hU ((contDiffOn_frameZhat c he hdet α β P Q).mul contDiffOn_const) (hdom β P Q)
      ((hsd β P Q).trans hTU)
  have hgs : ∀ α β P Q, tsupport (g α β P Q) ⊆ T := fun α β P Q =>
    (tsupport_mul_subset_right (f := fun y => frameZhat c e y α β P Q * etaI Q Q)).trans (hsd β P Q)
  have hpt : ∀ x ∈ T, frameVar c e om de dom x =
      (∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ + ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q) +
        ∑ α, ∑ β, ∑ P, ∑ Q, Lightlike.pd α (g α β P Q) x := by
    intro x hx
    have hxU := hTU hx
    rw [frameVar_split, frameVar_tetrad, frameVar_conn c e om dom x
      (fun α β P Q => Lightlike.differentiableAt_of_contDiffOn (contDiffOn_frameZhat c he hdet α β P Q) hU hxU)
      (fun μ i j => ((hdom μ i j).differentiable (by simp)).differentiableAt)]
    ring
  rw [setIntegral_congr_fun hT.isClosed.measurableSet hpt]
  have hpdc : ∀ α β P Q, Continuous (Lightlike.pd α (g α β P Q)) := fun α β P Q =>
    ((hg α β P Q).continuous_fderiv (by simp)).clm_apply continuous_const
  have hpdi : IntegrableOn (fun x => ∑ α, ∑ β, ∑ P, ∑ Q, Lightlike.pd α (g α β P Q) x) T :=
    (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ => continuous_finsetSum _ fun P _ =>
      continuous_finsetSum _ fun Q _ => hpdc α β P Q).continuousOn.integrableOn_compact hT
  have hzero : ∫ x in T, ∑ α, ∑ β, ∑ P, ∑ Q, Lightlike.pd α (g α β P Q) x = 0 := by
    rw [integral_finsetSum _ fun α _ => ?_]
    · refine Finset.sum_eq_zero fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => ?_]
      · refine Finset.sum_eq_zero fun β _ => ?_
        rw [integral_finsetSum _ fun P _ => ?_]
        · refine Finset.sum_eq_zero fun P _ => ?_
          rw [integral_finsetSum _ fun Q _ => ?_]
          · exact Finset.sum_eq_zero fun Q _ => setIntegral_pd_eq_zero (hg α β P Q) hT (hgs α β P Q) α
          · exact (hpdc α β P Q).continuousOn.integrableOn_compact hT
        · exact (continuous_finsetSum _ fun Q _ => hpdc α β P Q).continuousOn.integrableOn_compact hT
      · exact (continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ =>
          hpdc α β P Q).continuousOn.integrableOn_compact hT
    · exact (continuous_finsetSum _ fun β _ => continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ =>
        hpdc α β P Q).continuousOn.integrableOn_compact hT
  have hmain : IntegrableOn (frameVar c e om de dom) T :=
    ((continuousOn_frameVar c hU he hdet hom hde hdom).mono hTU).integrableOn_compact hT
  have hfirst : IntegrableOn (fun x => ∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ +
      ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q) T := by
    have : EqOn (fun x => ∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ +
        ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q)
        (fun x => frameVar c e om de dom x - ∑ α, ∑ β, ∑ P, ∑ Q, Lightlike.pd α (g α β P Q) x) T := fun x hx => by
      beta_reduce
      rw [hpt x hx]; ring
    exact (hmain.sub hpdi).congr_fun this.symm hT.isClosed.measurableSet
  rw [integral_add hfirst hpdi, hzero, add_zero]

/-! ## Lorentz test directions and the fundamental lemma -/

/-- The generator `E_{PQ} η_QQ − E_{QP} η_PP` of `so(1, 3)` (zero for `P = Q`). -/
def lorentzUnit (P Q : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.single P Q (etaI Q Q) - Matrix.single Q P (etaI P P)

/-- `lorentzUnit P Q` lies in `so(1, 3)`. -/
lemma isLorentzMat_lorentzUnit (P Q : Fin 4) : IsLorentzMat (lorentzUnit P Q) := by
  rw [isLorentzMat_iff]
  intro a b
  simp only [lorentzUnit, Matrix.sub_apply, Matrix.single_apply]
  by_cases h1 : P = a <;> by_cases h2 : Q = b <;> by_cases h3 : Q = a <;> by_cases h4 : P = b <;>
    simp_all <;> ring

/-- A multiple of an element of `so(1, 3)` lies in `so(1, 3)`. -/
lemma IsLorentzMat.smul {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMat M) (r : ℝ) : IsLorentzMat (r • M) := by
  unfold IsLorentzMat at hM ⊢
  rw [Matrix.mul_smul, Matrix.transpose_smul, hM, smul_neg]

/-- `0 ∈ so(1, 3)`. -/
lemma isLorentzMat_zero : IsLorentzMat 0 := by
  simp [IsLorentzMat]

/-- Pairing with `lorentzUnit`: `Σ (lorentzUnit P Q)_{ab} W_{ab} = W_PQ η_QQ − W_QP η_PP`. -/
lemma sum_lorentzUnit_mul (W : Matrix (Fin 4) (Fin 4) ℝ) (P Q : Fin 4) :
    ∑ a, ∑ b, lorentzUnit P Q a b * W a b = W P Q * etaI Q Q - W Q P * etaI P P := by
  simp only [lorentzUnit, Matrix.sub_apply, Matrix.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    ite_and]
  simp [Finset.sum_ite_eq, mul_comm]

/-- **An element of `so(1, 3)` pairs to zero with `W`** when `W_PQ η_QQ − W_QP η_PP = 0` for all `P, Q`. -/
lemma sum_lorentz_mul_eq_zero {M W : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMat M)
    (h : ∀ P Q, W P Q * etaI Q Q - W Q P * etaI P P = 0) : ∑ P, ∑ Q, M P Q * W P Q = 0 := by
  have h1 : ∀ P Q, M P Q * W P Q = -(M Q P * W Q P) := by
    intro P Q
    have a := hM.mul_eta P Q
    have b := h P Q
    have sP := etaI_sq P
    have sQ := etaI_sq Q
    calc M P Q * W P Q = (M P Q * etaI Q Q) * (W P Q * etaI Q Q) := by
          linear_combination (-(M P Q * W P Q)) * sQ
      _ = (-(M Q P * etaI P P)) * (W Q P * etaI P P) := by
          rw [a, show W P Q * etaI Q Q = W Q P * etaI P P by linarith]
      _ = -(M Q P * W Q P) := by linear_combination (-(M Q P * W Q P)) * sP
  have h2 : ∑ P, ∑ Q, M P Q * W P Q = -∑ P, ∑ Q, M P Q * W P Q := by
    calc ∑ P, ∑ Q, M P Q * W P Q = ∑ P, ∑ Q, -(M Q P * W Q P) :=
          Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => h1 P Q
      _ = -∑ Q, ∑ P, M Q P * W Q P := by simp [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
      _ = -∑ P, ∑ Q, M P Q * W P Q := rfl
  linarith

/-- A function continuous on the open `U` that vanishes almost everywhere on `U` vanishes on `U`. -/
lemma eq_zero_of_ae_of_continuousOn {f : (Fin 4 → ℝ) → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ᵐ x ∂(volume : Measure (Fin 4 → ℝ)), x ∈ U → f x = 0) : ∀ x ∈ U, f x = 0 := by
  intro x hx
  by_contra hne
  have hV : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos : 0 < volume (U ∩ f ⁻¹' {0}ᶜ) := hV.measure_pos volume ⟨x, hx, hne⟩
  have hnull : volume {y | ¬(y ∈ U → f y = 0)} = 0 := ae_iff.1 h
  have hsub : U ∩ f ⁻¹' {0}ᶜ ⊆ {y | ¬(y ∈ U → f y = 0)} := fun y ⟨hy, hfy⟩ => by
    simp only [mem_ofPred_eq, not_imp]; exact ⟨hy, hfy⟩
  exact (measure_mono_null hsub hnull ▸ hpos).false

/-- **The fundamental lemma on an open set**: a function continuous on `U` whose integrals against every smooth `φ`
with compact support in `U` vanish is zero on `U`. -/
lemma eq_zero_of_forall_bump {f : (Fin 4 → ℝ) → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ φ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in tsupport φ, φ x * f x = 0) : ∀ x ∈ U, f x = 0 := by
  refine eq_zero_of_ae_of_continuousOn hU hf ?_
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hU.measurableSet) ?_
  intro φ hφ hφc hφU
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]]
  simpa [smul_eq_mul] using h φ hφ hφc hφU

/-- `connW` is continuous on `U`. -/
lemma continuousOn_connW (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hU : IsOpen U)
    (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
    (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) (β P Q : Fin 4) :
    ContinuousOn (fun x => connW c e om x β P Q) U := by
  have hZ : ∀ α β K L, ContinuousOn (fun y => frameZhat c e y α β K L) U := fun α β K L =>
    (contDiffOn_frameZhat c he hdet α β K L).continuousOn
  have hpZ : ∀ α β K L, ContinuousOn (fun y => Lightlike.pd α (fun z => frameZhat c e z α β K L) y) U :=
    fun α β K L => (Lightlike.contDiffOn_pd (contDiffOn_frameZhat c he hdet α β K L) hU α).continuousOn
  have hO : ∀ μ i j, ContinuousOn (fun y => om y μ i j) U := fun μ i j => (hom μ i j).continuousOn
  unfold connW
  exact continuousOn_finsetSum _ fun α _ => (((hpZ α β P Q).neg.mul continuousOn_const).add
    (continuousOn_finsetSum _ fun K _ => ((hZ α β K Q).mul continuousOn_const).mul (hO α K P))).sub
    (continuousOn_finsetSum _ fun L _ => ((hZ α β P L).mul continuousOn_const).mul (hO α Q L))

/-- **The field equations of a frame density are its explicit Euler–Lagrange equations**: for `e` and `ω` smooth on
the open `U` with `det e ≠ 0` on `U`, `(e, ω)` is a critical point of the action with density `frameDensity c` on `U`
(`IsActionCritical`) iff on `U` the tetrad equations `tetradEL c e ω x K μ = 0` and the connection equations
`connEL c e ω x β P Q = 0` hold. -/
theorem isActionCritical_frame_iff (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hU : IsOpen U)
    (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
    (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) :
    IsActionCritical (frameDensity c) e om U ↔
      ∀ x ∈ U, (∀ K μ, tetradEL c e om x K μ = 0) ∧ (∀ β P Q, connEL c e om x β P Q = 0) := by
  constructor
  · intro hcrit
    -- the tetrad equations
    have hTet : ∀ K μ, ∀ x ∈ U, tetradEL c e om x K μ = 0 := by
      intro K μ
      refine eq_zero_of_forall_bump hU (continuousOn_frameVar c hU he hdet hom (de := fun _ => Matrix.single K μ 1)
        (dom := fun _ _ => 0) (fun _ _ => contDiff_const) (fun _ _ _ => contDiff_const)) ?_
      intro φ hφ hφc hφU
      set de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y => φ y • Matrix.single K μ (1 : ℝ) with hde
      have hded : ∀ i j, ContDiff ℝ ∞ (fun y => de y i j) := fun i j => by
        simp only [hde, Matrix.smul_apply, smul_eq_mul]; exact hφ.mul contDiff_const
      have hdes : ∀ i j, tsupport (fun y => de y i j) ⊆ tsupport φ := fun i j => by
        simp only [hde, Matrix.smul_apply, smul_eq_mul]; exact tsupport_mul_subset_left
      have hc := hcrit de (fun _ _ => 0) hded (fun _ _ _ => contDiff_const) (fun _ _ => isLorentzMat_zero)
        hφc hφU hdes (fun _ _ _ => by simp)
      have hv := hasDerivAt_integral_frameDensity c hU he hdet hom (dom := fun _ _ => 0) hded
        (fun _ _ _ => contDiff_const) hφc hφU
      have h0 := hv.unique hc
      rw [← h0]
      refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x _ => ?_
      rw [frameVar_tetrad]
      simp only [hde, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, ite_and]
      simp [Finset.sum_ite_eq]
    -- the connection equations
    have hCon : ∀ β P Q, ∀ x ∈ U, connEL c e om x β P Q = 0 := by
      intro β P Q
      refine eq_zero_of_forall_bump hU (((continuousOn_connW c hU he hdet hom β P Q).mul continuousOn_const).sub
        ((continuousOn_connW c hU he hdet hom β Q P).mul continuousOn_const)) ?_
      intro φ hφ hφc hφU
      set dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
        fun y ν => if ν = β then φ y • lorentzUnit P Q else 0 with hdom
      have hdomd : ∀ ν i j, ContDiff ℝ ∞ (fun y => dom y ν i j) := fun ν i j => by
        by_cases hν : ν = β
        · simp only [hdom, hν, ite_true, Matrix.smul_apply, smul_eq_mul]; exact hφ.mul contDiff_const
        · simp only [hdom, hν, ite_false, Matrix.zero_apply]; exact contDiff_const
      have hdoms : ∀ ν i j, tsupport (fun y => dom y ν i j) ⊆ tsupport φ := fun ν i j => by
        by_cases hν : ν = β
        · simp only [hdom, hν, ite_true, Matrix.smul_apply, smul_eq_mul]; exact tsupport_mul_subset_left
        · simp [hdom, hν]
      have hdomL : ∀ y ν, IsLorentzMat (dom y ν) := fun y ν => by
        by_cases hν : ν = β
        · simp only [hdom, hν, ite_true]; exact (isLorentzMat_lorentzUnit P Q).smul _
        · simp only [hdom, hν, ite_false]; exact isLorentzMat_zero
      have hc := hcrit (fun _ => 0) dom (fun _ _ => contDiff_const) hdomd hdomL hφc hφU (fun _ _ => by simp) hdoms
      have hv := hasDerivAt_integral_frameDensity c hU he hdet hom (de := fun _ => 0) (fun _ _ => contDiff_const)
        hdomd hφc hφU
      have h0 := hv.unique hc
      rw [integral_frameVar_eq c hU he hdet hom (de := fun _ => 0) (fun _ _ => contDiff_const) hdomd hφc hφU
        hdoms] at h0
      rw [← h0]
      refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x _ => ?_
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single β (fun ν _ hν => by simp [hdom, hν]) (by simp)]
      simp only [hdom, ite_true, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      have hl := sum_lorentzUnit_mul (Matrix.of fun a b => connW c e om x β a b) P Q
      simp only [Matrix.of_apply] at hl
      simp only [connEL]
      linear_combination (-(φ x)) * hl
    exact fun x hx => ⟨fun K μ => hTet K μ x hx, fun β P Q => hCon β P Q x hx⟩
  · intro h de dom hde hdom hL T hT hTU hsde hsdom
    have hv := hasDerivAt_integral_frameDensity c hU he hdet hom hde hdom hT hTU
    rw [integral_frameVar_eq c hU he hdet hom hde hdom hT hTU hsdom] at hv
    have hz : ∫ x in T, (∑ K, ∑ μ, de x K μ * tetradEL c e om x K μ +
        ∑ β, ∑ P, ∑ Q, dom x β P Q * connW c e om x β P Q) = 0 := by
      rw [setIntegral_congr_fun hT.isClosed.measurableSet (g := fun _ => (0 : ℝ)) fun x hx => ?_]
      · simp
      · have hx' := h x (hTU hx)
        simp only [hx'.1, mul_zero, Finset.sum_const_zero, zero_add]
        refine Finset.sum_eq_zero fun β _ => ?_
        exact sum_lorentz_mul_eq_zero (W := Matrix.of fun a b => connW c e om x β a b) (hL x β)
          (fun P Q => by simpa [connEL] using hx'.2 β P Q)
    rwa [hz] at hv

/-- **Trust check: flat space is a solution.** The flat tetrad `e = 1` with the zero connection is a critical point of
every frame density on `ℝ⁴` (so of the Palatini and Holst actions): its tetrad and connection Euler–Lagrange
expressions vanish. -/
theorem isActionCritical_frame_flat (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    IsActionCritical (frameDensity c) (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => 0) Set.univ := by
  refine (isActionCritical_frame_iff (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (om := fun _ _ => 0)
    (U := Set.univ) c isOpen_univ (fun _ _ => contDiffOn_const) (fun _ _ => by simp)
    (fun _ _ _ => contDiffOn_const)).2 fun x _ => ?_
  refine ⟨fun K μ => ?_, fun β P Q => ?_⟩
  · simp [tetradEL, frameVar, gaugeCurv, pdMat, covVar, Lightlike.pd_const]
  · simp [connEL, connW, frameZhat, frameZ, Lightlike.pd_const]

/-- **The field equations of the Palatini action** are the explicit Euler–Lagrange equations of `palatiniCoeff`. -/
theorem isActionCritical_palatini_iff (hU : IsOpen U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) :
    IsActionCritical palatiniDensity e om U ↔ ∀ x ∈ U, (∀ K μ, tetradEL palatiniCoeff e om x K μ = 0) ∧
      (∀ β P Q, connEL palatiniCoeff e om x β P Q = 0) := by
  have h : palatiniDensity = frameDensity palatiniCoeff := by
    funext e' om' x; exact palatiniDensity_eq e' om' x
  rw [h]
  exact isActionCritical_frame_iff palatiniCoeff hU he hdet hom

/-- **The field equations of the Holst action** with parameter `γ` are the explicit Euler–Lagrange equations of
`holstCoeff γ` (for every `γ`; at `γ = 0` Lean's `1/0 = 0` makes the Holst density half the Palatini one). -/
theorem isActionCritical_holst_iff (γ : ℝ) (hU : IsOpen U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) :
    IsActionCritical (holstDensity γ) e om U ↔ ∀ x ∈ U, (∀ K μ, tetradEL (holstCoeff γ) e om x K μ = 0) ∧
      (∀ β P Q, connEL (holstCoeff γ) e om x β P Q = 0) := by
  have h : holstDensity γ = frameDensity (holstCoeff γ) := by
    funext e' om' x; exact holstDensity_eq γ e' om' x
  rw [h]
  exact isActionCritical_frame_iff (holstCoeff γ) hU he hdet hom

end Lightlike.Canonical
