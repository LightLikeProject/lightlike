import Lightlike.Canonical.HolstTermVariation
import Lightlike.GR.Einstein

/-!
# The Palatini and Holst field equations are the vacuum Einstein equations

For a smooth tetrad `e` with nonzero determinant on an open `U ⊆ ℝ⁴`, the metric `g = eᵀ η e` there (a coordinate metric
with `IsTetrad e g U`), and a smooth Lorentz connection `ω` on `U`, and **for every Barbero–Immirzi parameter `γ`**:

`IsActionCritical (holstDensity γ) e ω U ↔ (ω = tetradConn e g on U) ∧ (Ric g = 0 on U)` (`holst_critical_iff`), and the
same for the Palatini density (`palatini_critical_iff`); so the two sets of field equations coincide
(`palatini_critical_iff_holst_critical`). At `γ = 0` Lean's `1/0 = 0` makes `holstDensity 0` half the Palatini density,
for which the statement is the Palatini one.

The field equations are the explicit Euler–Lagrange equations of `isActionCritical_frame_iff`:

* **connection equations**: `connEL` of the Holst coefficients is `−(Y − (1/γ) ⋆Y)` for `Y_PQ = η_PP η_QQ connEq_PQ`
  (`connEL_holst_eq`), from `W = −η_PP connEq` (Palatini, `connW_pal`) and `W = −η_QQ Σ ε_{IJPQ} connEq^{IJ}` (dual term,
  `connW_star`, by the Lorentz invariance of `ε`, `star_inv`); `1 − α⋆` is invertible, so they hold iff
  `connEq = 0`, i.e. `ω = tetradConn e g` (`connEq_eq_zero_iff`). This is Holst, arXiv:gr-qc/9511026, eqs. (2)-(3);
* **tetrad equations**: on `ω(e)` the dual term drops out (`tetradEL_star_tetradConn`, by the cyclic identity of the
  Riemann tensor; Holst's eq. (4)), and the Palatini one is `det e · (e^μ_K R − 2 e^α_K (g⁻¹ Ric)^μ_α)`, that is
  `−2 det e · e^α_K G^μ_α` with the mixed Einstein tensor (`tetradEL_pal_tetradConn`); it vanishes iff `Ric = 0`
  (contract with `e`, then take the trace: `tetradEL_pal_tetradConn_eq_zero_iff`).

The vacuum equations in the form `IsVacuumSolution 0 g U` (`G = 0`) are `holst_critical_iff_vacuum` and
`palatini_critical_iff_vacuum`.

**Differences from the source.** Holst states that the action gives general relativity for all complex values of
`α = 1/γ` (`α ≠ ±i` for the connection equations), at the level of the action; here `γ` is real (so `1 − α⋆` is
always invertible, as `⋆⋆ = −1`), the statement is local on an open `U ⊆ ℝ⁴`, and the connection is Lorentz-valued
and varied in Lorentz directions only (`IsActionCritical`). The value `γ = 0` is Lean's `1/0 = 0` (the Palatini
action, halved), not a physical parameter.
-/

open Matrix
open scoped ContDiff Topology

noncomputable section

namespace Lightlike.Canonical

/-! ## Linearity in the coefficients -/

/-- The frame variation is linear in the coefficients. -/
lemma frameVar_linear (a b : ℝ) (c c' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    frameVar (fun I J K L => a * c I J K L + b * c' I J K L) e om de dom x =
      a * frameVar c e om de dom x + b * frameVar c' e om de dom x := by
  set f := (e x)⁻¹
  set Δ := de x
  set F : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun α β => gaugeCurv om x α β * etaI
  set G : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun α β => (covVar om dom x α β - covVar om dom x β α) * etaI
  have h6 : ∀ (u : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L, u α β I J K L * (a * c I J K L + b * c' I J K L) =
      a * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L, u α β I J K L * c I J K L +
        b * ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L, u α β I J K L * c' I J K L := fun u => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hS := h6 fun α β I J K L => f α I * f β J * (F α β) K L
  have hT := h6 fun α β I J K L => (-(f * Δ * f) α I * f β J + f α I * -(f * Δ * f) β J) * (F α β) K L +
    f α I * f β J * (G α β) K L
  have eS : ∀ (c₀ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
      f α I * f β J * c₀ I J K L * (gaugeCurv om x α β * etaI) K L =
      ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L, f α I * f β J * (F α β) K L * c₀ I J K L := fun c₀ => by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eT : ∀ (c₀ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L,
      ((-(f * Δ * f) α I * f β J + f α I * -(f * Δ * f) β J) * c₀ I J K L * (gaugeCurv om x α β * etaI) K L +
        f α I * f β J * c₀ I J K L * ((covVar om dom x α β - covVar om dom x β α) * etaI) K L) =
      ∑ α, ∑ β, ∑ I, ∑ J, ∑ K, ∑ L, ((-(f * Δ * f) α I * f β J + f α I * -(f * Δ * f) β J) * (F α β) K L +
        f α I * f β J * (G α β) K L) * c₀ I J K L := fun c₀ => by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold frameVar
  rw [eS, eS, eS, eT, eT, eT, hS, hT]
  ring

/-- The Holst coefficients as a combination of the Palatini and dual ones. -/
lemma holstCoeff_eq (γ : ℝ) : holstCoeff γ = fun I J K L =>
    (1 / 2) * palatiniCoeff I J K L + (-(1 / 2) * ((1 / γ) * (1 / 2))) * starCoeff I J K L := by
  funext I J K L; unfold holstCoeff; ring

/-- `tetradEL` of the Holst coefficients. -/
lemma tetradEL_holst (γ : ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (K μ : Fin 4) :
    tetradEL (holstCoeff γ) e om x K μ = (1 / 2) * tetradEL palatiniCoeff e om x K μ +
      (-(1 / 2) * ((1 / γ) * (1 / 2))) * tetradEL starCoeff e om x K μ := by
  unfold tetradEL; rw [holstCoeff_eq, frameVar_linear]

/-- `Ẑ` is linear in the coefficients. -/
lemma frameZhat_linear (a b : ℝ) (c c' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (y : Fin 4 → ℝ) (α β K L : Fin 4) :
    frameZhat (fun I J K L => a * c I J K L + b * c' I J K L) e y α β K L =
      a * frameZhat c e y α β K L + b * frameZhat c' e y α β K L := by
  unfold frameZhat frameZ
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

variable {e g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ}
  {om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}

/-- `connEL` is linear in the coefficients at a point where both `Ẑ` are differentiable. -/
lemma connEL_linear (a b : ℝ) (c c' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hZ : ∀ α β K L, DifferentiableAt ℝ (fun y => frameZhat c e y α β K L) x)
    (hZ' : ∀ α β K L, DifferentiableAt ℝ (fun y => frameZhat c' e y α β K L) x) (β P Q : Fin 4) :
    connEL (fun I J K L => a * c I J K L + b * c' I J K L) e om x β P Q =
      a * connEL c e om x β P Q + b * connEL c' e om x β P Q := by
  have hW : ∀ P Q, connW (fun I J K L => a * c I J K L + b * c' I J K L) e om x β P Q =
      a * connW c e om x β P Q + b * connW c' e om x β P Q := fun P Q => by
    unfold connW
    simp only [frameZhat_linear]
    have hpd : ∀ α, Lightlike.pd α (fun y => a * frameZhat c e y α β P Q + b * frameZhat c' e y α β P Q) x =
        a * Lightlike.pd α (fun y => frameZhat c e y α β P Q) x +
          b * Lightlike.pd α (fun y => frameZhat c' e y α β P Q) x := fun α => by
      rw [Lightlike.pd_add ((hZ α β P Q).const_mul a) ((hZ' α β P Q).const_mul b),
        Lightlike.pd_const_mul a (hZ α β P Q), Lightlike.pd_const_mul b (hZ' α β P Q)]
    rw [Finset.sum_congr rfl fun α _ => by rw [hpd α]]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Fin.sum_univ_four]
    ring
  unfold connEL
  rw [hW, hW]; ring

/-! ## `Ẑ` through the densitized bivector -/

/-- `Ẑ` of the Palatini coefficients: `η_KK η_LL X^{αβKL}`. -/
lemma frameZhat_pal (y : Fin 4 → ℝ) (α β K L : Fin 4) :
    frameZhat palatiniCoeff e y α β K L = etaI K K * etaI L L * tetradBivector e y α β K L := by
  have hZ : ∀ a b, frameZ palatiniCoeff e y a b K L = (e y).det * ((e y)⁻¹ a K * (e y)⁻¹ b L) := fun a b => by
    unfold frameZ palatiniCoeff
    congr 1
    rw [Finset.sum_eq_single K (fun I _ hI => by simp [hI]) (by simp)]
    rw [Finset.sum_eq_single L (fun J _ hJ => by simp [hJ]) (by simp)]
    simp
  unfold frameZhat tetradBivector
  rw [hZ, hZ]
  simp only [mul_etaI_apply]
  have hK := etaI_sq K; have hL := etaI_sq L
  linear_combination (-((e y).det * ((e y)⁻¹ α K * (e y)⁻¹ β L - (e y)⁻¹ α L * (e y)⁻¹ β K))) * hK +
    (-((e y).det * ((e y)⁻¹ α K * (e y)⁻¹ β L - (e y)⁻¹ α L * (e y)⁻¹ β K)) * (etaI K K * etaI K K)) * hL

/-- `Ẑ` of the dual coefficients: `Σ_IJ ε_IJKL X^{αβIJ}`. -/
lemma frameZhat_star (y : Fin 4 → ℝ) (α β K L : Fin 4) :
    frameZhat starCoeff e y α β K L = ∑ I, ∑ J, eps4 I J K L * tetradBivector e y α β I J := by
  unfold frameZhat frameZ starCoeff tetradBivector
  simp only [mul_etaI_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

/-! ## The connection equations through `connEq` -/

/-- The densitized bivector is antisymmetric in its internal indices. -/
lemma tetradBivector_antisymm (y : Fin 4 → ℝ) (α β I J : Fin 4) :
    tetradBivector e y α β I J = -tetradBivector e y α β J I := by
  unfold tetradBivector; ring

/-- **`connEq` is antisymmetric** in its internal indices. -/
lemma connEq_antisymm (β I J : Fin 4) : connEq e om x β I J = -connEq e om x β J I := by
  unfold connEq
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hf : (fun y => tetradBivector e y α β I J) = fun y => -tetradBivector e y α β J I :=
    funext fun y => tetradBivector_antisymm y α β I J
  rw [hf]
  have hpd : Lightlike.pd α (fun y => -tetradBivector e y α β J I) x =
      -Lightlike.pd α (fun y => tetradBivector e y α β J I) x := by
    simp [Lightlike.pd]
  rw [hpd, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [tetradBivector_antisymm x α β K J, tetradBivector_antisymm x α β I K]
  ring

/-- **`W` of the Palatini coefficients is `−η_PP connEq`**, for a connection that is Lorentz at `x`. -/
lemma connW_pal (hL : ∀ μ, IsLorentzMat (om x μ))
    (hX : ∀ α β I J, DifferentiableAt ℝ (fun y => tetradBivector e y α β I J) x) (β P Q : Fin 4) :
    connW palatiniCoeff e om x β P Q = -etaI P P * connEq e om x β P Q := by
  unfold connW connEq
  simp only [frameZhat_pal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Lightlike.pd_const_mul _ (hX α β P Q)]
  have hP := etaI_sq P; have hQ := etaI_sq Q
  have e1 : ∑ K, etaI K K * etaI Q Q * tetradBivector e x α β K Q * etaI Q Q * om x α K P =
      -etaI P P * ∑ K, om x α P K * tetradBivector e x α β K Q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hl := (isLorentzMat_iff _).1 (hL α) K P
    linear_combination (tetradBivector e x α β K Q * (etaI K K * om x α K P)) * hQ +
      tetradBivector e x α β K Q * hl
  have e2 : ∑ L, etaI P P * etaI L L * tetradBivector e x α β P L * etaI L L * om x α Q L =
      etaI P P * ∑ L, om x α Q L * tetradBivector e x α β P L := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hl := etaI_sq L
    linear_combination (etaI P P * tetradBivector e x α β P L * om x α Q L) * hl
  rw [e1, e2, Finset.sum_add_distrib]
  linear_combination (-(Lightlike.pd α (fun y => tetradBivector e y α β P Q) x) * etaI P P) * hQ

set_option maxHeartbeats 600000 in
/-- **The Lorentz invariance of `ε`**, in the form needed for the dual connection equations: for `X` antisymmetric and
`M ∈ so(1, 3)`, `Σ_K (Σ ε_IJKQ X^{IJ}) η_QQ M^K_P − Σ_L (Σ ε_IJPL X^{IJ}) η_LL M^Q_L =
−η_QQ Σ_IJ ε_IJPQ Σ_K (M^I_K X^{KJ} + M^J_K X^{IK})`. -/
lemma star_inv (X : Fin 4 → Fin 4 → ℝ) (hX : ∀ a b, X a b = -X b a) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : IsLorentzMat M) (P Q : Fin 4) :
    ∑ K, (∑ I, ∑ J, eps4 I J K Q * X I J) * etaI Q Q * M K P -
      ∑ L, (∑ I, ∑ J, eps4 I J P L * X I J) * etaI L L * M Q L =
    -etaI Q Q * ∑ I, ∑ J, eps4 I J P Q * ∑ K, (M I K * X K J + M J K * X I K) := by
  have hl := (isLorentzMat_iff M).1 hM
  have m00 := hM.diag 0; have m11 := hM.diag 1; have m22 := hM.diag 2; have m33 := hM.diag 3
  have m10 : M 1 0 = M 0 1 := by have := hl 0 1; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have m20 : M 2 0 = M 0 2 := by have := hl 0 2; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have m30 : M 3 0 = M 0 3 := by have := hl 0 3; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have m21 : M 2 1 = -M 1 2 := by have := hl 1 2; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have m31 : M 3 1 = -M 1 3 := by have := hl 1 3; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have m32 : M 3 2 = -M 2 3 := by have := hl 2 3; simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this; linarith
  have x00 : X 0 0 = 0 := by linarith [hX 0 0]
  have x11 : X 1 1 = 0 := by linarith [hX 1 1]
  have x22 : X 2 2 = 0 := by linarith [hX 2 2]
  have x33 : X 3 3 = 0 := by linarith [hX 3 3]
  have x10 := hX 1 0; have x20 := hX 2 0; have x30 := hX 3 0
  have x21 := hX 2 1; have x31 := hX 3 1; have x32 := hX 3 2
  fin_cases P <;> fin_cases Q <;>
    simp [Fin.sum_univ_four, eps4, etaI, Lightlike.eta, Lightlike.etaDiag, m00, m11, m22, m33, m10, m20, m30,
      m21, m31, m32, x00, x11, x22, x33, x10, x20, x30, x21, x31, x32] <;> ring

/-- `ε_IJPQ = ε_PQIJ`. -/
lemma eps4_pair (I J P Q : Fin 4) : eps4 I J P Q = eps4 P Q I J := by
  rw [eps4_swap23, eps4_swap12, eps4_swap34, eps4_swap23]; ring

/-- **`W` of the dual coefficients is `−η_QQ Σ ε_IJPQ connEq^{IJ}`**, for a connection that is Lorentz at `x`. -/
lemma connW_star (hL : ∀ μ, IsLorentzMat (om x μ))
    (hX : ∀ α β I J, DifferentiableAt ℝ (fun y => tetradBivector e y α β I J) x) (β P Q : Fin 4) :
    connW starCoeff e om x β P Q = -etaI Q Q * ∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J := by
  unfold connW
  simp only [frameZhat_star]
  have hpd : ∀ α, Lightlike.pd α (fun y => ∑ I, ∑ J, eps4 I J P Q * tetradBivector e y α β I J) x =
      ∑ I, ∑ J, eps4 I J P Q * Lightlike.pd α (fun y => tetradBivector e y α β I J) x := fun α => by
    rw [Lightlike.pd_sum (f := fun I y => ∑ J, eps4 I J P Q * tetradBivector e y α β I J) _
      (fun I _ => DifferentiableAt.fun_sum fun J _ => (hX α β I J).const_mul _)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Lightlike.pd_sum (f := fun J y => eps4 I J P Q * tetradBivector e y α β I J) _
      (fun J _ => (hX α β I J).const_mul _)]
    exact Finset.sum_congr rfl fun J _ => Lightlike.pd_const_mul _ (hX α β I J) α
  simp only [hpd]
  -- move the `α`-sum of `connEq` outside
  have hR : -etaI Q Q * ∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J =
      ∑ α, -etaI Q Q * ∑ I, ∑ J, eps4 I J P Q * (Lightlike.pd α (fun y => tetradBivector e y α β I J) x +
        ∑ K, (om x α I K * tetradBivector e x α β K J + om x α J K * tetradBivector e x α β I K)) := by
    unfold connEq
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hinv := star_inv (fun I J => tetradBivector e x α β I J) (fun a b => tetradBivector_antisymm x α β a b)
    (om x α) (hL α) P Q
  simp only [mul_add, Finset.sum_add_distrib] at hinv ⊢
  linear_combination hinv

/-- **The Palatini connection equations**: `connEL = −2 η_PP η_QQ connEq^{PQ}`. -/
lemma connEL_pal (hL : ∀ μ, IsLorentzMat (om x μ))
    (hX : ∀ α β I J, DifferentiableAt ℝ (fun y => tetradBivector e y α β I J) x) (β P Q : Fin 4) :
    connEL palatiniCoeff e om x β P Q = -2 * (etaI P P * etaI Q Q * connEq e om x β P Q) := by
  unfold connEL
  rw [connW_pal hL hX, connW_pal hL hX, connEq_antisymm (I := Q)]
  ring

/-- **The dual connection equations**: `connEL = −2 Σ ε_IJPQ connEq^{IJ}`. -/
lemma connEL_star (hL : ∀ μ, IsLorentzMat (om x μ))
    (hX : ∀ α β I J, DifferentiableAt ℝ (fun y => tetradBivector e y α β I J) x) (β P Q : Fin 4) :
    connEL starCoeff e om x β P Q = -2 * ∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J := by
  unfold connEL
  rw [connW_star hL hX, connW_star hL hX]
  have hP := etaI_sq P; have hQ := etaI_sq Q
  have hsw : ∑ I, ∑ J, eps4 I J Q P * connEq e om x β I J = -∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [eps4_swap34 I J Q P]; ring
  rw [hsw]
  linear_combination (-(∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J)) * hQ +
    (-(∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J)) * hP

section Main

variable (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
  (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U)

include he hdet hg in
/-- The densitized bivector is differentiable at points of `U`. -/
lemma differentiableAt_tetradBivector (hx : x ∈ U) (α β I J : Fin 4) :
    DifferentiableAt ℝ (fun y => tetradBivector e y α β I J) x := by
  have dF := differentiableAt_inv_entry he hdet hg hx
  have dE : ∀ i j, DifferentiableAt ℝ (fun y => e y i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (he i j) hg.isOpen hx
  have dD : DifferentiableAt ℝ (fun y => (e y).det) x := Lightlike.differentiableAt_det_of dE
  have dA : ∀ i j, DifferentiableAt ℝ (fun y => ((e y)⁻¹ * etaI) i j) x := fun i j => by
    simp only [mul_etaI_apply]; exact (dF i j).mul (differentiableAt_const _)
  unfold tetradBivector
  exact dD.mul (((dA α I).mul (dA β J)).sub ((dA α J).mul (dA β I)))

include he hdet hg in
/-- **The Holst connection equations are `(1 − (1/γ)⋆)` applied to the connection equation**: for a connection that
is Lorentz at `x`, `connEL (holstCoeff γ) = −(Y − (1/γ) ⋆Y)` with `Y_PQ = η_PP η_QQ connEq^{PQ}` (all indices of `Y`
lowered). This is Holst's form of the connection equations with `α = 1/γ`, up to the overall factor `−1`. -/
theorem connEL_holst_eq (γ : ℝ) (hx : x ∈ U) (hL : ∀ μ, IsLorentzMat (om x μ)) (β P Q : Fin 4) :
    connEL (holstCoeff γ) e om x β P Q =
      -(etaI P P * etaI Q Q * connEq e om x β P Q -
        (1 / γ) * istar (fun I J => etaI I I * etaI J J * connEq e om x β I J) P Q) := by
  have hX := differentiableAt_tetradBivector he hdet hg hx
  have hZ : ∀ c, ∀ α β K L, DifferentiableAt ℝ (fun y => frameZhat c e y α β K L) x := fun c α β K L =>
    Lightlike.differentiableAt_of_contDiffOn (contDiffOn_frameZhat c he hdet α β K L) hg.isOpen hx
  set Y : Fin 4 → Fin 4 → ℝ := fun I J => etaI I I * etaI J J * connEq e om x β I J with hY
  rw [holstCoeff_eq, connEL_linear _ _ _ _ (hZ _) (hZ _), connEL_pal hL hX, connEL_star hL hX]
  have hst : ∑ I, ∑ J, eps4 I J P Q * connEq e om x β I J = 2 * istar Y P Q := by
    unfold istar
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hY]
    rw [eps4_pair]
    have hI := etaI_sq I; have hJ := etaI_sq J
    linear_combination (-(eps4 P Q I J * connEq e om x β I J)) * (hI * etaI J J * etaI J J) +
      (-(eps4 P Q I J * connEq e om x β I J)) * hJ
  rw [hst]
  simp only [hY]
  ring

include he hdet hg in
/-- **The Holst connection equations hold at `x` iff `connEq = 0` there**, for every `γ`: they are
`−(Y − (1/γ) ⋆Y)` with `Y_PQ = η_PP η_QQ connEq^{PQ}` (`connEL_holst_eq`), and `1 − (1/γ)⋆` is invertible
(`eq_zero_of_sub_istar`). -/
theorem connEL_holst_eq_zero_iff (γ : ℝ) (hx : x ∈ U) (hL : ∀ μ, IsLorentzMat (om x μ)) (β : Fin 4) :
    (∀ P Q, connEL (holstCoeff γ) e om x β P Q = 0) ↔ ∀ I J, connEq e om x β I J = 0 := by
  set Y : Fin 4 → Fin 4 → ℝ := fun P Q => etaI P P * etaI Q Q * connEq e om x β P Q with hY
  have hYa : ∀ a b, Y a b = -Y b a := fun a b => by simp only [hY]; rw [connEq_antisymm (I := a)]; ring
  have hform : ∀ P Q, connEL (holstCoeff γ) e om x β P Q = -(Y P Q - (1 / γ) * istar Y P Q) :=
    fun P Q => connEL_holst_eq he hdet hg γ hx hL β P Q
  constructor
  · intro h I J
    have h0 := eq_zero_of_sub_istar (1 / γ) Y hYa fun P Q => by have := h P Q; rw [hform] at this; linarith
    have := h0 I J
    simp only [hY] at this
    have hI : etaI I I ≠ 0 := fun h0 => by simpa [h0] using etaI_sq I
    have hJ : etaI J J ≠ 0 := fun h0 => by simpa [h0] using etaI_sq J
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hI hJ)
  · intro h P Q
    have hY0 : ∀ a b, Y a b = 0 := fun a b => by simp [hY, h a b]
    have hs0 : istar Y P Q = 0 := by simp [istar, hY0]
    rw [hform, hY0, hs0]; ring

include he hdet hg in
/-- **The Palatini connection equations hold at `x` iff `connEq = 0` there.** -/
theorem connEL_pal_eq_zero_iff (hx : x ∈ U) (hL : ∀ μ, IsLorentzMat (om x μ)) (β : Fin 4) :
    (∀ P Q, connEL palatiniCoeff e om x β P Q = 0) ↔ ∀ I J, connEq e om x β I J = 0 := by
  have hX := differentiableAt_tetradBivector he hdet hg hx
  constructor
  · intro h I J
    have := h I J
    rw [connEL_pal hL hX] at this
    have hI : etaI I I ≠ 0 := fun h0 => by simpa [h0] using etaI_sq I
    have hJ : etaI J J ≠ 0 := fun h0 => by simpa [h0] using etaI_sq J
    have h2 : etaI I I * etaI J J * connEq e om x β I J = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hI hJ)
  · intro h P Q
    rw [connEL_pal hL hX, h P Q]; ring

end Main

/-! ## The tetrad equations on the tetrad connection -/

/-- Contraction with the Palatini coefficients: `Σ u_IJ δ_IK δ_JL v_KL = Σ u_IJ v_IJ`. -/
lemma pal_contr (u v : Fin 4 → Fin 4 → ℝ) :
    ∑ I, ∑ J, ∑ K, ∑ L, u I J * palatiniCoeff I J K L * v K L = ∑ I, ∑ J, u I J * v I J := by
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_eq_single I (fun K _ hK => Finset.sum_eq_zero fun L _ => by
    simp [palatiniCoeff, Ne.symm hK]) (by simp)]
  rw [Finset.sum_eq_single J (fun L _ hL => by simp [palatiniCoeff, Ne.symm hL]) (by simp)]
  simp [palatiniCoeff]

/-- Raising the first index of the lowered Riemann tensor. -/
lemma riemann_eq_raise (hg : Lightlike.IsCoordMetric g U) (hx : x ∈ U) (μ σ α β : Fin 4) :
    Lightlike.riemann g μ σ α β x = ∑ l, (g x)⁻¹ μ l * Lightlike.riemannLower g l σ α β x := by
  have h1 : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul _ (hg.isUnit_det x hx)
  simp only [Lightlike.riemannLower, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ m, ∑ l, (g x)⁻¹ μ l * (g x l m * Lightlike.riemann g m σ α β x) =
      ((g x)⁻¹ * g x) μ m * Lightlike.riemann g m σ α β x := fun m => by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  simp only [this, h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- `Σ_{βσ} R^μ_{σαβ} g^{σβ} = Σ_ν g^{μν} R_{να}`. -/
lemma ricci_contr1 (hg : Lightlike.IsCoordMetric g U) (hx : x ∈ U) (μ α : Fin 4) :
    ∑ β, ∑ σ, Lightlike.riemann g μ σ α β x * (g x)⁻¹ σ β = ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x := by
  have h1 : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul _ (hg.isUnit_det x hx)
  have hlow : ∀ l σ β, Lightlike.riemannLower g l σ α β x = Lightlike.riemannLower g σ l β α x := fun l σ β => by
    rw [hg.riemannLower_antisymm_first hx]
    simp only [Lightlike.riemannLower, Lightlike.riemann_antisymm_last g _ _ α β, mul_neg, Finset.sum_neg_distrib,
      neg_neg]
  -- `Σ_σ g^{σβ} R_{σlβα} = R^β_{lβα}`
  have hin : ∀ l β, ∑ σ, Lightlike.riemannLower g σ l β α x * (g x)⁻¹ σ β = Lightlike.riemann g β l β α x := by
    intro l β
    rw [riemann_eq_raise hg hx]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hg.inv_symm hx σ β]; ring
  calc ∑ β, ∑ σ, Lightlike.riemann g μ σ α β x * (g x)⁻¹ σ β
      = ∑ β, ∑ σ, ∑ l, (g x)⁻¹ μ l * (Lightlike.riemannLower g σ l β α x * (g x)⁻¹ σ β) := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [riemann_eq_raise hg hx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by rw [hlow]; ring
    _ = ∑ l, (g x)⁻¹ μ l * ∑ β, ∑ σ, Lightlike.riemannLower g σ l β α x * (g x)⁻¹ σ β := by
        simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        conv_rhs => rw [Finset.sum_comm]
    _ = ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hin, Lightlike.ricci]

/-- `Σ_{ασ} R^α_{σαβ} g^{σμ} = Σ_ν g^{μν} R_{νβ}`. -/
lemma ricci_contr2 (hg : Lightlike.IsCoordMetric g U) (hx : x ∈ U) (μ β : Fin 4) :
    ∑ α, ∑ σ, Lightlike.riemann g α σ α β x * (g x)⁻¹ σ μ = ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν β x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul, hg.inv_symm hx σ μ, mul_comm]
  rfl

section Main2

variable (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
  (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U)

include he hdet hg hT in
/-- **The Palatini tetrad equations on the tetrad connection**:
`tetradEL = det e · (e^μ_K R − 2 Σ_α e^α_K (g⁻¹ Ric)^μ_α)`. -/
theorem tetradEL_pal_tetradConn (hx : x ∈ U) (K μ : Fin 4) :
    tetradEL palatiniCoeff e (tetradConn e g) x K μ = (e x).det * ((e x)⁻¹ μ K * Lightlike.scalarCurvature g x -
      2 * ∑ α, (e x)⁻¹ α K * ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x) := by
  have hu : IsUnit (e x).det := isUnit_iff_ne_zero.2 (hdet x hx)
  have hfe : (e x)⁻¹ * e x = 1 := nonsing_inv_mul _ hu
  have hgi := inv_metric_of_tetrad hT hx (hdet x hx)
  set f := (e x)⁻¹ with hf
  set Rm : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun α β => Matrix.of fun ρ σ => Lightlike.riemann g ρ σ α β x
    with hRm
  have hF : ∀ α β, gaugeCurv (tetradConn e g) x α β * etaI = e x * Rm α β * (f * etaI) := fun α β => by
    rw [gaugeCurv_tetradConn hg.isOpen hx he hdet hg, ← riemMat_eq_gaugeCurv]
    simp only [hRm, hf, Matrix.mul_assoc]
  -- the contraction `Q_{αβ pq} = Σ_IJ f_pI f_qJ (F_αβ η)_IJ = (R_αβ g⁻¹)_{pq}`
  have hQ : ∀ α β p q, ∑ I, ∑ J, f p I * f q J * (gaugeCurv (tetradConn e g) x α β * etaI) I J =
      ∑ σ, Lightlike.riemann g p σ α β x * (g x)⁻¹ σ q := by
    intro α β p q
    have hcontr : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ), ∑ I, ∑ J, f p I * f q J * M I J = (f * M * fᵀ) p q := by
      intro M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring
    rw [hcontr, hF]
    have hM : f * (e x * Rm α β * (f * etaI)) * fᵀ = Rm α β * (g x)⁻¹ := by
      rw [← hgi]
      simp only [← Matrix.mul_assoc, hfe, Matrix.one_mul]
    rw [hM]
    simp [hRm, Matrix.mul_apply]
  -- the density part is the scalar curvature
  have hS : ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', f α I * f β J * palatiniCoeff I J K' L' *
      (gaugeCurv (tetradConn e g) x α β * etaI) K' L' = Lightlike.scalarCurvature g x := by
    have hP := palatini_tetradConn hg.isOpen hx he hdet hg hT
    unfold palatiniDensity at hP
    have h2 := (mul_right_inj' (hdet x hx)).1 hP
    rw [← h2]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    exact pal_contr (fun I J => f α I * f β J) (fun K' L' => (gaugeCurv (tetradConn e g) x α β * etaI) K' L')
  -- the variation part
  have hV : ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', (f α K * f μ I * f β J + f α I * f β K * f μ J) *
      palatiniCoeff I J K' L' * (gaugeCurv (tetradConn e g) x α β * etaI) K' L' =
      2 * ∑ α, f α K * ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x := by
    have hp : ∀ α β, ∑ I, ∑ J, ∑ K', ∑ L', (f α K * f μ I * f β J + f α I * f β K * f μ J) *
        palatiniCoeff I J K' L' * (gaugeCurv (tetradConn e g) x α β * etaI) K' L' =
        f α K * ∑ σ, Lightlike.riemann g μ σ α β x * (g x)⁻¹ σ β +
          f β K * ∑ σ, Lightlike.riemann g α σ α β x * (g x)⁻¹ σ μ := fun α β => by
      rw [pal_contr (fun I J => f α K * f μ I * f β J + f α I * f β K * f μ J)
        (fun K' L' => (gaugeCurv (tetradConn e g) x α β * etaI) K' L')]
      rw [← hQ α β μ β, ← hQ α β α μ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ => by ring
    simp only [hp, Finset.sum_add_distrib]
    have h1 : ∑ α, ∑ β, f α K * ∑ σ, Lightlike.riemann g μ σ α β x * (g x)⁻¹ σ β =
        ∑ α, f α K * ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, ricci_contr1 hg hx μ α]
    have h2 : ∑ α, ∑ β, f β K * ∑ σ, Lightlike.riemann g α σ α β x * (g x)⁻¹ σ μ =
        ∑ β, f β K * ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν β x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.mul_sum, ← ricci_contr2 hg hx μ β]
    rw [h1, h2]; ring
  rw [tetradEL_eq, hS, hV]

include he hdet hg hT in
/-- **The Palatini tetrad equations on the tetrad connection hold iff `Ric = 0`.** -/
theorem tetradEL_pal_tetradConn_eq_zero_iff (hx : x ∈ U) :
    (∀ K μ, tetradEL palatiniCoeff e (tetradConn e g) x K μ = 0) ↔ ∀ μ ν, Lightlike.ricci g μ ν x = 0 := by
  have hu : IsUnit (e x).det := isUnit_iff_ne_zero.2 (hdet x hx)
  have hfe : (e x)⁻¹ * e x = 1 := nonsing_inv_mul _ hu
  have hgu := hg.isUnit_det x hx
  set B : Fin 4 → Fin 4 → ℝ := fun μ α => ∑ ν, (g x)⁻¹ μ ν * Lightlike.ricci g ν α x with hB
  have hR : Lightlike.scalarCurvature g x = ∑ μ, B μ μ := by
    simp only [hB, Lightlike.scalarCurvature]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hg.inv_symm hx ν μ]
  constructor
  · intro h
    -- `e^μ_K R − 2 Σ_α e^α_K B^μ_α = 0`; contract with `e^K_ν`
    have h1 : ∀ K μ, (e x)⁻¹ μ K * Lightlike.scalarCurvature g x - 2 * ∑ α, (e x)⁻¹ α K * B μ α = 0 := by
      intro K μ
      have := h K μ
      rw [tetradEL_pal_tetradConn he hdet hg hT hx] at this
      exact (mul_eq_zero.1 this).resolve_left (hdet x hx)
    have h2 : ∀ μ ν, (if μ = ν then Lightlike.scalarCurvature g x else 0) - 2 * B μ ν = 0 := by
      intro μ ν
      have hs : ∑ K, e x K ν * ((e x)⁻¹ μ K * Lightlike.scalarCurvature g x - 2 * ∑ α, (e x)⁻¹ α K * B μ α) = 0 :=
        Finset.sum_eq_zero fun K _ => by rw [h1 K μ, mul_zero]
      have e1 : ∑ K, e x K ν * (e x)⁻¹ μ K = if μ = ν then 1 else 0 := by
        have := congrFun (congrFun hfe μ) ν
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]; exact Finset.sum_congr rfl fun K _ => by ring
      have e2 : ∀ α, ∑ K, e x K ν * (e x)⁻¹ α K = if α = ν then 1 else 0 := fun α => by
        have := congrFun (congrFun hfe α) ν
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]; exact Finset.sum_congr rfl fun K _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hs
      have e3 : ∑ K, e x K ν * ((e x)⁻¹ μ K * Lightlike.scalarCurvature g x) =
          (if μ = ν then 1 else 0) * Lightlike.scalarCurvature g x := by
        rw [← e1, Finset.sum_mul]; exact Finset.sum_congr rfl fun K _ => by ring
      have e4 : ∑ K, e x K ν * (2 * ∑ α, (e x)⁻¹ α K * B μ α) = 2 * B μ ν := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ α, ∑ K, e x K ν * (2 * ((e x)⁻¹ α K * B μ α)) = 2 * B μ α * (if α = ν then 1 else 0) := by
          intro α; rw [← e2 α, Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ => by ring
        simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs' : ∑ K, e x K ν * ((e x)⁻¹ μ K * Lightlike.scalarCurvature g x) -
          ∑ K, e x K ν * (2 * ∑ α, (e x)⁻¹ α K * B μ α) = 0 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun K _ => by rw [← mul_sub, h1 K μ, mul_zero]
      rw [e3, e4] at hs'
      split_ifs at hs' ⊢ <;> linarith
    -- trace: `R − 2R = 0`
    have hR0 : Lightlike.scalarCurvature g x = 0 := by
      have htr : ∑ μ, ((if μ = μ then Lightlike.scalarCurvature g x else 0) - 2 * B μ μ) = 0 :=
        Finset.sum_eq_zero fun μ _ => h2 μ μ
      simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, ← hR] at htr
      simp at htr
      linarith
    have hB0 : ∀ μ α, B μ α = 0 := fun μ α => by
      have := h2 μ α; rw [hR0] at this; split_ifs at this <;> linarith
    -- `Ric = g B = 0`
    intro μ ν
    have hgB : ∑ l, g x μ l * B l ν = Lightlike.ricci g μ ν x := by
      simp only [hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ m, ∑ l, g x μ l * ((g x)⁻¹ l m * Lightlike.ricci g m ν x) =
          (g x * (g x)⁻¹) μ m * Lightlike.ricci g m ν x := fun m => by
        rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      simp only [this, Matrix.mul_nonsing_inv _ hgu, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hgB]; simp [hB0]
  · intro h K μ
    have hR0 : Lightlike.scalarCurvature g x = 0 := by simp [Lightlike.scalarCurvature, h]
    rw [tetradEL_pal_tetradConn he hdet hg hT hx, hR0]
    simp [h]

end Main2

/-! ## The main theorem -/

/-- The tetrad Euler–Lagrange expression at `x` depends only on the connection near `x`. -/
lemma tetradEL_congr {om' : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ y ∈ U, ∀ μ, om y μ = om' y μ) (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (K μ : Fin 4) :
    tetradEL c e om x K μ = tetradEL c e om' x K μ := by
  have hpd : ∀ μ ν, pdMat μ (fun y => om y ν) x = pdMat μ (fun y => om' y ν) x := fun μ ν => by
    ext i j
    simp only [pdMat, Matrix.of_apply]
    refine Lightlike.pd_congr ?_ μ
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [h y hy ν]
  have hF : ∀ α β, gaugeCurv om x α β = gaugeCurv om' x α β := fun α β => by
    simp only [gaugeCurv, hpd, h x hx]
  unfold tetradEL frameVar
  simp only [covVar_zero, hF]

section Final

variable (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
  (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U)
  (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) (hL : IsLorentzConn om U)

include he hdet hg hT hom hL in
/-- **The Holst field equations are the vacuum Einstein equations, for every `γ`** (Holst, arXiv:gr-qc/9511026, eqs.
(1)-(4)): for a smooth tetrad `e` with nonzero determinant on the open `U ⊆ ℝ⁴`, `g = eᵀ η e` there, and a smooth
Lorentz connection `ω` on `U`, `(e, ω)` is a critical point of the Holst action with parameter `γ` on `U` iff
`ω = tetradConn e g` on `U` and `Ric g = 0` on `U`. At `γ = 0` Lean's `1/0 = 0` makes the Holst density half the
Palatini one. -/
theorem holst_critical_iff (γ : ℝ) :
    IsActionCritical (holstDensity γ) e om U ↔
      (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) ∧ ∀ x ∈ U, ∀ μ ν, Lightlike.ricci g μ ν x = 0 := by
  have hU := hg.isOpen
  rw [isActionCritical_holst_iff γ hU he hdet hom]
  have hconn : ∀ x ∈ U, (∀ β P Q, connEL (holstCoeff γ) e om x β P Q = 0) ↔
      ∀ μ, om x μ = tetradConn e g x μ := fun x hx => by
    rw [← connEq_eq_zero_iff he hdet hg hT hx om (hL x hx)]
    exact ⟨fun h β I J => (connEL_holst_eq_zero_iff he hdet hg γ hx (hL x hx) β).1 (h β) I J,
      fun h β => (connEL_holst_eq_zero_iff he hdet hg γ hx (hL x hx) β).2 (fun I J => h β I J)⟩
  have htet : (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) → ∀ x ∈ U,
      ((∀ K μ, tetradEL (holstCoeff γ) e om x K μ = 0) ↔ ∀ μ ν, Lightlike.ricci g μ ν x = 0) := fun hω x hx => by
    have hc : ∀ K μ, tetradEL (holstCoeff γ) e om x K μ =
        (1 / 2) * tetradEL palatiniCoeff e (tetradConn e g) x K μ := fun K μ => by
      rw [tetradEL_congr hU hx hω, tetradEL_holst, tetradEL_star_tetradConn hU hx he hdet hg hT]; ring
    rw [← tetradEL_pal_tetradConn_eq_zero_iff he hdet hg hT hx]
    simp only [hc]
    exact ⟨fun h K μ => by linarith [h K μ], fun h K μ => by rw [h K μ]; ring⟩
  constructor
  · intro h
    have hω : ∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ := fun x hx => (hconn x hx).1 (h x hx).2
    exact ⟨hω, fun x hx => (htet hω x hx).1 (h x hx).1⟩
  · rintro ⟨hω, hR⟩ x hx
    exact ⟨(htet hω x hx).2 (hR x hx), (hconn x hx).2 (hω x hx)⟩

include he hdet hg hT hom hL in
/-- **The Palatini field equations are the vacuum Einstein equations**: under the hypotheses of
`holst_critical_iff`, `(e, ω)` is a critical point of the Palatini action on `U` iff `ω = tetradConn e g` and
`Ric g = 0` on `U`. -/
theorem palatini_critical_iff :
    IsActionCritical palatiniDensity e om U ↔
      (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) ∧ ∀ x ∈ U, ∀ μ ν, Lightlike.ricci g μ ν x = 0 := by
  have hU := hg.isOpen
  rw [isActionCritical_palatini_iff hU he hdet hom]
  have hconn : ∀ x ∈ U, (∀ β P Q, connEL palatiniCoeff e om x β P Q = 0) ↔
      ∀ μ, om x μ = tetradConn e g x μ := fun x hx => by
    rw [← connEq_eq_zero_iff he hdet hg hT hx om (hL x hx)]
    exact ⟨fun h β I J => (connEL_pal_eq_zero_iff he hdet hg hx (hL x hx) β).1 (h β) I J,
      fun h β => (connEL_pal_eq_zero_iff he hdet hg hx (hL x hx) β).2 (fun I J => h β I J)⟩
  have htet : (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) → ∀ x ∈ U,
      ((∀ K μ, tetradEL palatiniCoeff e om x K μ = 0) ↔ ∀ μ ν, Lightlike.ricci g μ ν x = 0) := fun hω x hx => by
    simp only [tetradEL_congr hU hx hω]
    exact tetradEL_pal_tetradConn_eq_zero_iff he hdet hg hT hx
  constructor
  · intro h
    have hω : ∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ := fun x hx => (hconn x hx).1 (h x hx).2
    exact ⟨hω, fun x hx => (htet hω x hx).1 (h x hx).1⟩
  · rintro ⟨hω, hR⟩ x hx
    exact ⟨(htet hω x hx).2 (hR x hx), (hconn x hx).2 (hω x hx)⟩

include he hdet hg hT hom hL in
/-- **The Palatini and Holst field equations coincide** for every `γ`. -/
theorem palatini_critical_iff_holst_critical (γ : ℝ) :
    IsActionCritical palatiniDensity e om U ↔ IsActionCritical (holstDensity γ) e om U := by
  rw [palatini_critical_iff he hdet hg hT hom hL, holst_critical_iff he hdet hg hT hom hL γ]

include he hdet hg hT hom hL in
/-- **The Holst field equations are the vacuum Einstein equations** `G = 0` (`IsVacuumSolution 0 g U`), for every
`γ`: `holst_critical_iff` with `vacuum_iff_ricci_eq_zero` (dimension `4 ≠ 2`). -/
theorem holst_critical_iff_vacuum (γ : ℝ) :
    IsActionCritical (holstDensity γ) e om U ↔
      (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) ∧ Lightlike.IsVacuumSolution 0 g U := by
  rw [holst_critical_iff he hdet hg hT hom hL γ, Lightlike.vacuum_iff_ricci_eq_zero (by norm_num) hg]

include he hdet hg hT hom hL in
/-- **The Palatini field equations are the vacuum Einstein equations** `G = 0` (`IsVacuumSolution 0 g U`). -/
theorem palatini_critical_iff_vacuum :
    IsActionCritical palatiniDensity e om U ↔
      (∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ) ∧ Lightlike.IsVacuumSolution 0 g U := by
  rw [palatini_critical_iff he hdet hg hT hom hL, Lightlike.vacuum_iff_ricci_eq_zero (by norm_num) hg]

end Final

/-! ## Trust checks: the flat tetrad -/

/-- The Ricci tensor of the constant Minkowski metric `η` vanishes. -/
lemma ricci_flat (x : Fin 4 → ℝ) (μ ν : Fin 4) : Lightlike.ricci (fun _ => etaI) μ ν x = 0 := by
  have hc : ∀ (a b c : Fin 4), Lightlike.christoffel (fun _ => etaI) a b c = fun _ => 0 := fun a b c => by
    funext y; simp [Lightlike.christoffel, Lightlike.pd_const]
  apply Lightlike.ricci_eq_zero_of_riemann_eq_zero
  intro ρ σ a b
  simp [Lightlike.riemann, hc, Lightlike.pd_const]

/-- **Non-vacuity of `holst_critical_iff`**: the flat tetrad with the zero connection is a critical point of the
Holst action on `ℝ⁴`, for every `γ`. -/
theorem holst_critical_flat (γ : ℝ) :
    IsActionCritical (holstDensity γ) (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => 0) Set.univ := by
  have hL0 : IsLorentzConn (fun _ _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) Set.univ := fun _ _ _ => by
    simp [IsLorentzMat]
  refine (holst_critical_iff (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (g := fun _ => etaI)
    (om := fun _ _ => 0) (U := Set.univ) (fun _ _ => contDiffOn_const) (fun _ _ => by simp) isCoordMetric_flat
    isTetrad_flat (fun _ _ _ => contDiffOn_const) hL0 γ).2 ⟨fun x _ μ => ?_, fun x _ μ ν => ricci_flat x μ ν⟩
  rw [tetradConn_flat]

/-- **Wrong-input control for `holst_critical_iff`**: the flat tetrad with the constant rotation connection
`ω_μ = L₁₂` (Lorentz, smooth, but not the tetrad connection `0`) is not a critical point of the Holst action, for
any `γ`. -/
theorem not_holst_critical_flat_rot (γ : ℝ) :
    ¬ IsActionCritical (holstDensity γ) (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => rotL12) Set.univ := by
  intro h
  have hL : IsLorentzConn (fun _ _ => rotL12) Set.univ := fun _ _ _ => isLorentzMat_rotL12
  have h0 := ((holst_critical_iff (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (g := fun _ => etaI)
    (om := fun _ _ => rotL12) (U := Set.univ) (fun _ _ => contDiffOn_const) (fun _ _ => by simp) isCoordMetric_flat
    isTetrad_flat (fun _ _ _ => contDiffOn_const) hL γ).1 h).1 0 (Set.mem_univ _) 0
  rw [tetradConn_flat] at h0
  have h12 := congrFun (congrFun h0 1) 2
  simp [rotL12] at h12

/-- **Wrong-input control for `palatini_critical_iff`**: the same connection is not a critical point of the
Palatini action. -/
theorem not_palatini_critical_flat_rot :
    ¬ IsActionCritical palatiniDensity (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => rotL12) Set.univ := by
  have hL : IsLorentzConn (fun _ _ => rotL12) Set.univ := fun _ _ _ => isLorentzMat_rotL12
  rw [palatini_critical_iff_holst_critical (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (g := fun _ => etaI)
    (om := fun _ _ => rotL12) (U := Set.univ) (fun _ _ => contDiffOn_const) (fun _ _ => by simp) isCoordMetric_flat
    isTetrad_flat (fun _ _ _ => contDiffOn_const) hL 1]
  exact not_holst_critical_flat_rot 1

end Lightlike.Canonical
