import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.NoInvariantFormBoundary

/-!
# No positive invariant form on the `K`-finite vectors outside the complementary series

On the space of all smooth functions no positive definite form has `F = d/dx` skew
(`no_positive_form_opF_skew`), so the statements there do not distinguish parameters. Here the
derived action of the model `|cx+d|^{-τ-1}` is restricted to the `K`-finite vectors, the span of
`w_k(x) = (1+x²)^{-(τ+1)/2} q(x)^k`, `q(x) = (x - i)/(x + i)`, `k ∈ ℤ`. With `x/(1+x²) = (q⁻¹ - q)/(4i)`
and `1/(1+x²) = -(q⁻¹ - 2 + q)/4` the derived operators act by three-term ladder relations
(`opF_wK`, `opE_wK`, `opH_wK`), so the span is invariant. On it:

* `no_invariant_form_kFinite`: for `|τ| > 1`, no positive definite form with `E, F, H` skew
  (the Casimir eigenvalue `(τ²-1)/4` of `w_0` is positive);
* `no_invariant_form_kFinite_one`: the same at `τ = 1` (Casimir `0` forces `H w_0 = 0`, but
  `(H w_0)(0) = 2`);
* `no_invariant_form_kFinite_neg_one`: the same at `τ = -1`, where `w_0 = 1` is killed by `E, F, H`
  but `H w_1 + i (E + F) w_1 = 2 w_0`, so `B(w_0, w_0) = 0`.

The statements are about the derived action on `K`-finite vectors (skewness of `E, F, H`), not
about a group representation. The statements on all smooth functions, `no_invariant_form_smooth_boundary`
and the Casimir step `eq_zero_of_casimir_zero`, are in the imported file. Milestone HA3.
-/

open Complex Lightlike.Lorentz.SL2R
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- `x - i ≠ 0` for real `x`. -/
lemma ofReal_sub_I_ne (x : ℝ) : (x : ℂ) - I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

/-- `x + i ≠ 0` for real `x`. -/
lemma ofReal_add_I_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

/-- The phase `q(x) = (x - i)/(x + i)`, of modulus one. -/
def qPh (x : ℝ) : ℂ := ((x : ℂ) - I) / ((x : ℂ) + I)

/-- `q(x) ≠ 0`. -/
lemma qPh_ne_zero (x : ℝ) : qPh x ≠ 0 :=
  div_ne_zero (ofReal_sub_I_ne x) (ofReal_add_I_ne x)

/-- `(x - i)(x + i) = 1 + x²`. -/
lemma sub_I_mul_add_I (x : ℝ) : ((x : ℂ) - I) * ((x : ℂ) + I) = 1 + (x : ℂ) ^ 2 := by
  linear_combination -Complex.I_sq

/-- `1 + x² ≠ 0` in `ℂ` for real `x`. -/
lemma one_add_sq_ne_zero (x : ℝ) : (1 + (x : ℂ) ^ 2) ≠ 0 := by
  rw [← sub_I_mul_add_I]
  exact mul_ne_zero (ofReal_sub_I_ne x) (ofReal_add_I_ne x)

/-- `q⁻¹ - q = 4 i x/(1 + x²)`. -/
lemma qPh_inv_sub (x : ℝ) : (qPh x)⁻¹ - qPh x = 4 * I * x / (1 + (x : ℂ) ^ 2) := by
  have hm := ofReal_sub_I_ne x
  have hp := ofReal_add_I_ne x
  rw [qPh, inv_div, ← sub_I_mul_add_I, div_sub_div _ _ hm hp]
  congr 1; ring

/-- `q⁻¹ - 2 + q = -4/(1 + x²)`. -/
lemma qPh_inv_sub_two_add (x : ℝ) : (qPh x)⁻¹ - 2 + qPh x = -4 / (1 + (x : ℂ) ^ 2) := by
  have hm := ofReal_sub_I_ne x
  have hp := ofReal_add_I_ne x
  rw [qPh, inv_div, ← sub_I_mul_add_I, eq_div_iff (mul_ne_zero hm hp)]
  field_simp
  linear_combination (4 : ℂ) * Complex.I_sq

/-- `q' = 2i/(x + i)²`, so `q'/q = 2i/(1 + x²)`. -/
lemma hasDerivAt_qPh (x : ℝ) :
    HasDerivAt qPh (qPh x * (2 * I / (1 + (x : ℂ) ^ 2))) x := by
  have hp := ofReal_add_I_ne x
  have hm := ofReal_sub_I_ne x
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) - I) 1 x := Complex.ofRealCLM.hasDerivAt.sub_const I
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) + I) 1 x := Complex.ofRealCLM.hasDerivAt.add_const I
  have h := h1.div h2 hp
  have e : ((fun y : ℝ => (y : ℂ) - I) / fun y : ℝ => (y : ℂ) + I) = qPh := rfl
  rw [e] at h
  convert h using 1
  simp only [qPh]
  rw [← sub_I_mul_add_I]
  field_simp
  ring

/-- **The `K`-type vectors** `w_k = (1+x²)^{-(τ+1)/2} q^k` of the model `|cx+d|^{-τ-1}`. -/
def wK (τ : ℝ) (k : ℤ) (x : ℝ) : ℂ := sphericalVec τ x * qPh x ^ k

/-- `w_0` is the `K`-fixed vector `(1 + x²)^{-(τ+1)/2}`. -/
lemma wK_zero (τ : ℝ) : wK τ 0 = sphericalVec τ := by
  funext x; rw [wK, zpow_zero, mul_one]

/-- `w_{k-1} = w_k q⁻¹`. -/
lemma wK_sub_one (τ : ℝ) (k : ℤ) (x : ℝ) : wK τ (k - 1) x = wK τ k x * (qPh x)⁻¹ := by
  rw [wK, wK, zpow_sub_one₀ (qPh_ne_zero x), mul_assoc]

/-- `w_{k+1} = w_k q`. -/
lemma wK_add_one (τ : ℝ) (k : ℤ) (x : ℝ) : wK τ (k + 1) x = wK τ k x * qPh x := by
  rw [wK, wK, zpow_add_one₀ (qPh_ne_zero x), mul_assoc]

/-- `w_k` is smooth. -/
lemma contDiff_wK (τ : ℝ) (k : ℤ) : ContDiff ℝ ∞ (wK τ k) := by
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ) - I) := contDiff_ofReal_id.sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ) + I) := contDiff_ofReal_id.add contDiff_const
  have hq : ContDiff ℝ ∞ qPh := by
    have e : qPh = fun y : ℝ => ((y : ℂ) - I) * ((y : ℂ) + I)⁻¹ := by
      funext y; simp [qPh, div_eq_mul_inv]
    rw [e]
    exact h1.mul (h2.inv ofReal_add_I_ne)
  have hz : ContDiff ℝ ∞ fun x => qPh x ^ k := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa only [zpow_natCast] using hq.pow n
    · have h := (hq.pow n).inv fun x => pow_ne_zero n (qPh_ne_zero x)
      convert h using 1
      funext x
      simp [zpow_neg]
  exact (contDiff_sphericalVec τ).mul hz

/-- **The derivative of `w_k`**: `w_k' = w_k (-(τ+1) x + 2ik)/(1 + x²)`. -/
lemma hasDerivAt_wK (τ : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (wK τ k) (wK τ k x * ((-(τ + 1) * x + 2 * I * k) / (1 + (x : ℂ) ^ 2))) x := by
  have hs := hasDerivAt_sphericalVec τ x
  have hz := (hasDerivAt_zpow k (qPh x) (Or.inl (qPh_ne_zero x))).comp x (hasDerivAt_qPh x)
  have h := hs.mul hz
  have e : (sphericalVec τ * ((fun z : ℂ => z ^ k) ∘ qPh)) = wK τ k := rfl
  rw [e] at h
  convert h using 1
  have hq := qPh_ne_zero x
  have hd := one_add_sq_ne_zero x
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hp : (1 + x ^ 2 : ℝ) ^ (-(τ + 1) / 2 - 1) = (1 + x ^ 2) ^ (-(τ + 1) / 2) / (1 + x ^ 2) := by
    rw [Real.rpow_sub_one hpos.ne']
  simp only [wK, sphericalVec, Function.comp_apply]
  rw [hp, zpow_sub_one₀ hq]
  push_cast
  field_simp

/-- The derivative of `w_k` (`hasDerivAt_wK`). -/
lemma deriv_wK (τ : ℝ) (k : ℤ) (x : ℝ) :
    deriv (wK τ k) x = wK τ k x * ((-(τ + 1) * x + 2 * I * k) / (1 + (x : ℂ) ^ 2)) :=
  (hasDerivAt_wK τ k x).deriv

/-- `w_k` as a smooth function. -/
def wKS (τ : ℝ) (k : ℤ) : smoothFns := ⟨wK τ k, mem_smoothFns.2 (contDiff_wK τ k)⟩

/-- **`F` on `w_k`**: `F w_k = i(τ+1)/4 (w_{k-1} - w_{k+1}) - ik/2 (w_{k-1} - 2w_k + w_{k+1})`. -/
lemma opF_wK (τ : ℝ) (k : ℤ) :
    opF (wKS τ k) = (I * (τ + 1) / 4) • (wKS τ (k - 1) - wKS τ (k + 1)) -
      (I * k / 2) • (wKS τ (k - 1) - (2 : ℂ) • wKS τ k + wKS τ (k + 1)) := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [opF, smoothOp_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wKS]
  rw [deriv_wK, wK_sub_one, wK_add_one]
  have h1 := qPh_inv_sub x
  have h2 := qPh_inv_sub_two_add x
  have hd := one_add_sq_ne_zero x
  have key : (-(↑τ + 1) * ↑x + 2 * I * ↑k) / (1 + (x : ℂ) ^ 2) =
      I * (τ + 1) / 4 * ((qPh x)⁻¹ - qPh x) - I * k / 2 * ((qPh x)⁻¹ - 2 + qPh x) := by
    rw [h1, h2]
    field_simp
    linear_combination (-2 * (τ : ℂ) * x - 2 * x) * Complex.I_sq
  rw [key]
  ring

/-- **`E` on `w_k`**: `E w_k = i(τ+1)/4 (w_{k-1} - w_{k+1}) - ik w_k - ik/2 (w_{k-1} + w_{k+1})`. -/
lemma opE_wK (τ : ℝ) (k : ℤ) :
    opE τ (wKS τ k) = (I * (τ + 1) / 4) • (wKS τ (k - 1) - wKS τ (k + 1)) -
      (I * k) • wKS τ k - (I * k / 2) • (wKS τ (k - 1) + wKS τ (k + 1)) := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [opE, smoothOp_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wKS]
  rw [deriv_wK, wK_sub_one, wK_add_one]
  have h1 := qPh_inv_sub x
  have h2 := qPh_inv_sub_two_add x
  have hd := one_add_sq_ne_zero x
  have key : (I * (I * τ) - 1) * x - (x : ℂ) ^ 2 * ((-(↑τ + 1) * ↑x + 2 * I * ↑k) / (1 + (x : ℂ) ^ 2)) =
      I * (τ + 1) / 4 * ((qPh x)⁻¹ - qPh x) - I * k - I * k / 2 * ((qPh x)⁻¹ + qPh x) := by
    have h3 : (qPh x)⁻¹ + qPh x = -4 / (1 + (x : ℂ) ^ 2) + 2 := by rw [← h2]; ring
    rw [h1, h3]
    field_simp
    linear_combination ((τ : ℂ) * x + x + (τ : ℂ) * x * x ^ 2 + x * x ^ 2 +
      (-3 * x - x * τ - x ^ 3 + x ^ 3 * τ)) * Complex.I_sq
  calc _ = wK τ k x * ((I * (I * τ) - 1) * x - (x : ℂ) ^ 2 *
        ((-(↑τ + 1) * ↑x + 2 * I * ↑k) / (1 + (x : ℂ) ^ 2))) := by ring
    _ = _ := by rw [key]; ring

/-- **`H` on `w_k`**: `H w_k = -(1+τ)/2 (w_{k-1} + w_{k+1}) + k (w_{k-1} - w_{k+1})`. -/
lemma opH_wK (τ : ℝ) (k : ℤ) :
    opH τ (wKS τ k) = (-(1 + τ) / 2 : ℂ) • (wKS τ (k - 1) + wKS τ (k + 1)) +
      (k : ℂ) • (wKS τ (k - 1) - wKS τ (k + 1)) := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [opH, smoothOp_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wKS]
  rw [deriv_wK, wK_sub_one, wK_add_one]
  have h1 := qPh_inv_sub x
  have h2 := qPh_inv_sub_two_add x
  have hd := one_add_sq_ne_zero x
  have key : (1 - I * (I * τ)) + 2 * (x : ℂ) * ((-(↑τ + 1) * ↑x + 2 * I * ↑k) / (1 + (x : ℂ) ^ 2)) =
      -(1 + τ) / 2 * ((qPh x)⁻¹ + qPh x) + k * ((qPh x)⁻¹ - qPh x) := by
    have h3 : (qPh x)⁻¹ + qPh x = -4 / (1 + (x : ℂ) ^ 2) + 2 := by rw [← h2]; ring
    rw [h1, h3]
    field_simp
    linear_combination ((τ : ℂ) + (τ : ℂ) * x ^ 2 + 1 + x ^ 2 +
      (-1 - 3 * τ - 3 * τ * x ^ 2 - x ^ 2)) * Complex.I_sq
  calc _ = wK τ k x * ((1 - I * (I * τ)) + 2 * (x : ℂ) *
        ((-(↑τ + 1) * ↑x + 2 * I * ↑k) / (1 + (x : ℂ) ^ 2))) := by ring
    _ = _ := by rw [key]; ring

/-- **The `K`-finite vectors**: the span of the `w_k` in the smooth functions. -/
def kFin (τ : ℝ) : Submodule ℂ smoothFns := Submodule.span ℂ (Set.range (wKS τ))

/-- Each `w_k` is a `K`-finite vector. -/
lemma wKS_mem (τ : ℝ) (k : ℤ) : wKS τ k ∈ kFin τ := Submodule.subset_span ⟨k, rfl⟩

/-- A linear map of the smooth functions that sends every `w_k` into the span preserves it. -/
lemma mapsTo_kFin (τ : ℝ) (T : smoothFns →ₗ[ℂ] smoothFns) (hT : ∀ k, T (wKS τ k) ∈ kFin τ) :
    ∀ f ∈ kFin τ, T f ∈ kFin τ := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hT k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- `E` on the `K`-finite vectors. -/
def kE (τ : ℝ) : kFin τ →ₗ[ℂ] kFin τ :=
  (opE τ).restrict (mapsTo_kFin τ (opE τ) fun k => by
    rw [opE_wK]
    have := wKS_mem τ; exact sub_mem (sub_mem (Submodule.smul_mem _ _ (sub_mem (this _) (this _)))
      (Submodule.smul_mem _ _ (this _))) (Submodule.smul_mem _ _ (add_mem (this _) (this _))))

/-- `F` on the `K`-finite vectors. -/
def kF (τ : ℝ) : kFin τ →ₗ[ℂ] kFin τ :=
  opF.restrict (mapsTo_kFin τ opF fun k => by
    rw [opF_wK]
    have := wKS_mem τ; exact sub_mem (Submodule.smul_mem _ _ (sub_mem (this _) (this _)))
      (Submodule.smul_mem _ _ (add_mem (sub_mem (this _) (Submodule.smul_mem _ _ (this _))) (this _))))

/-- `H` on the `K`-finite vectors. -/
def kH (τ : ℝ) : kFin τ →ₗ[ℂ] kFin τ :=
  (opH τ).restrict (mapsTo_kFin τ (opH τ) fun k => by
    rw [opH_wK]
    have := wKS_mem τ; exact add_mem (Submodule.smul_mem _ _ (add_mem (this _) (this _)))
      (Submodule.smul_mem _ _ (sub_mem (this _) (this _))))

/-- `w_k` as a `K`-finite vector. -/
def wKF (τ : ℝ) (k : ℤ) : kFin τ := ⟨wKS τ k, wKS_mem τ k⟩

/-- The function underlying `wKF τ k` is `w_k`. -/
lemma coe_wKF (τ : ℝ) (k : ℤ) : ((wKF τ k : smoothFns) : ℝ → ℂ) = wK τ k := rfl

/-- `w_k ≠ 0`. -/
lemma wKF_ne_zero (τ : ℝ) (k : ℤ) : wKF τ k ≠ 0 := by
  intro h
  have := congrFun (congrArg (fun f : kFin τ => ((f : smoothFns) : ℝ → ℂ)) h) 0
  simp [coe_wKF, wK, sphericalVec, qPh] at this
  exact zpow_ne_zero k (by norm_num) this

/-- `E w_0 = F w_0` (`w_0` is `K`-fixed). -/
lemma kE_wKF_zero (τ : ℝ) : kE τ (wKF τ 0) = kF τ (wKF τ 0) := by
  refine Subtype.ext ?_
  change opE τ (wKS τ 0) = opF (wKS τ 0)
  rw [opE_wK, opF_wK]
  simp

/-- **The Casimir of the `K`-finite model on `w_0`** is `(τ² - 1)/4`. -/
lemma casimir_wKF_zero (τ : ℝ) :
    (1 / 4 : ℂ) • kH τ (kH τ (wKF τ 0)) + (1 / 2 : ℂ) • (kE τ (kF τ (wKF τ 0)) + kF τ (kE τ (wKF τ 0))) =
      ((((τ ^ 2 - 1) / 4 : ℝ)) : ℂ) • wKF τ 0 := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  set v : smoothFns := wKS τ 0
  have hv : (v : ℝ → ℂ) = sphericalVec τ := wK_zero τ
  have h1 : Differentiable ℝ (v : ℝ → ℂ) := (contDiff_infty_iff_deriv.1 v.2).1
  have h2 : Differentiable ℝ (deriv (v : ℝ → ℂ)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 v.2).2).1
  have hc := casimir_principal (ε := 0) (ν := I * (τ : ℂ)) h1 h2 x
  have e1 : ((((1 / 4 : ℂ) • opH τ (opH τ v) + (1 / 2 : ℂ) • (opE τ (opF v) + opF (opE τ v)) :
      smoothFns)) : ℝ → ℂ) x = casimir (act 0 (I * (τ : ℂ))) (v : ℝ → ℂ) x := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [opH_eq 0 τ (opH τ v), opH_eq 0 τ v, opE_eq 0 τ (opF v), opF_eq 0 τ v, opF_eq 0 τ (opE τ v),
      opE_eq 0 τ v, casimir]
    ring
  change ((((1 / 4 : ℂ) • opH τ (opH τ v) + (1 / 2 : ℂ) • (opE τ (opF v) + opF (opE τ v)) :
      smoothFns)) : ℝ → ℂ) x = _
  rw [e1, hc]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ = _ * (v : ℝ → ℂ) x
  push_cast
  linear_combination (-(τ : ℂ) ^ 2 / 4 * (v : ℝ → ℂ) x) * Complex.I_sq

/-- **No positive invariant form on the `K`-finite vectors for `|τ| > 1`**: for the derived action of
the model `|cx+d|^{-τ-1}` on the span of the `K`-type vectors `w_k`, no positive definite sesquilinear
form has `E, F, H` skew. -/
theorem no_invariant_form_kFinite (τ : ℝ) (hτ : 1 < |τ|)
    (B : kFin τ →ₛₗ[starRingEnd ℂ] kFin τ →ₗ[ℂ] ℂ)
    (hBE : ∀ u w, B (kE τ u) w + B u (kE τ w) = 0) (hBF : ∀ u w, B (kF τ u) w + B u (kF τ w) = 0)
    (hBH : ∀ u w, B (kH τ u) w + B u (kH τ w) = 0) :
    ¬ ∀ u, u ≠ 0 → 0 < (B u u).re := by
  have hτ2 : 1 < τ ^ 2 := by
    have := sq_abs τ
    nlinarith [abs_nonneg τ]
  exact not_posDef_of_casimir_pos B (kE τ) (kF τ) (kH τ) hBE hBF hBH (wKF τ 0) (wKF_ne_zero τ 0)
    (kE_wKF_zero τ) ((τ ^ 2 - 1) / 4) (by linarith) (casimir_wKF_zero τ)

/-- The abstract form of the boundary argument: if the Casimir vanishes on a vector `v` with
`E v = F v` and `H v ≠ 0`, no positive definite form has `E, F, H` skew. -/
theorem not_posDef_of_casimir_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (E F H : V →ₗ[ℂ] V)
    (hE : ∀ u w, B (E u) w + B u (E w) = 0) (hF : ∀ u w, B (F u) w + B u (F w) = 0)
    (hH : ∀ u w, B (H u) w + B u (H w) = 0) (v : V) (hEF : E v = F v)
    (c : ℂ) (hc : c = 0)
    (hΩ : (1 / 4 : ℂ) • H (H v) + (1 / 2 : ℂ) • (E (F v) + F (E v)) = c • v) (hHv : H v ≠ 0) :
    ¬ ∀ u, u ≠ 0 → 0 < (B u u).re := fun hpos =>
  hHv (eq_zero_of_casimir_zero B E F H hE hF hH hpos v hEF (by rw [hΩ, hc, zero_smul]))

/-- `(H w_0)(0) = 1 + τ`. -/
lemma opH_wKS_zero_apply_zero (τ : ℝ) : (opH τ (wKS τ 0) : ℝ → ℂ) 0 = 1 + τ := by
  rw [opH_wK]
  have hq0 : qPh 0 = -1 := by
    simp only [qPh, Complex.ofReal_zero, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
  have hs0 : sphericalVec τ 0 = 1 := by simp [sphericalVec]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wKS, wK, hq0, hs0]
  norm_num

/-- **No positive invariant form on the `K`-finite vectors at `τ = 1`**: the Casimir of `w_0` is `0`,
which forces `H w_0 = 0` for a positive definite skew form, but `(H w_0)(0) = 1 + τ = 2`. -/
theorem no_invariant_form_kFinite_one {τ : ℝ} (hτ : τ = 1)
    (B : kFin τ →ₛₗ[starRingEnd ℂ] kFin τ →ₗ[ℂ] ℂ)
    (hBE : ∀ u w, B (kE τ u) w + B u (kE τ w) = 0) (hBF : ∀ u w, B (kF τ u) w + B u (kF τ w) = 0)
    (hBH : ∀ u w, B (kH τ u) w + B u (kH τ w) = 0) :
    ¬ ∀ u, u ≠ 0 → 0 < (B u u).re := by
  have hc : ((((τ ^ 2 - 1) / 4 : ℝ)) : ℂ) = 0 := by rw [hτ]; norm_num
  have hHv : kH τ (wKF τ 0) ≠ 0 := by
    intro h
    have h2 : ((kH τ (wKF τ 0) : smoothFns) : ℝ → ℂ) 0 = 0 := by
      rw [h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
    have h3 : ((kH τ (wKF τ 0) : smoothFns) : ℝ → ℂ) 0 = 1 + τ := opH_wKS_zero_apply_zero τ
    rw [h3, hτ] at h2
    norm_num at h2
  refine not_posDef_of_casimir_zero B (kE τ) (kF τ) (kH τ) hBE hBF hBH (wKF τ 0) (kE_wKF_zero τ) _ hc ?_ hHv
  exact casimir_wKF_zero τ

/-- At `τ = -1` the derived operators kill `w_0 = 1`. -/
lemma kE_kF_kH_wKF_zero_neg_one :
    kE (-1) (wKF (-1) 0) = 0 ∧ kF (-1) (wKF (-1) 0) = 0 ∧ kH (-1) (wKF (-1) 0) = 0 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change opE (-1) (wKS (-1) 0) = 0
    rw [opE_wK]; norm_num
  · change opF (wKS (-1) 0) = 0
    rw [opF_wK]; norm_num
  · change opH (-1) (wKS (-1) 0) = 0
    rw [opH_wK]; norm_num

/-- At `τ = -1`, `H w_1 + i (E + F) w_1 = 2 w_0`. -/
lemma lower_wKF_one_neg_one :
    kH (-1) (wKF (-1) 1) + I • (kE (-1) (wKF (-1) 1) + kF (-1) (wKF (-1) 1)) =
      (2 : ℂ) • wKF (-1) 0 := by
  refine Subtype.ext ?_
  change opH (-1) (wKS (-1) 1) + I • (opE (-1) (wKS (-1) 1) + opF (wKS (-1) 1)) = (2 : ℂ) • wKS (-1) 0
  rw [opH_wK, opE_wK, opF_wK]
  simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num]
  refine Subtype.ext (funext fun x => ?_)
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(wKS (-1) 0 : ℝ → ℂ) x - (wKS (-1) 2 : ℝ → ℂ) x) * Complex.I_sq

/-- **No positive invariant form on the `K`-finite vectors at `τ = -1`**: `E, F, H` kill `w_0 = 1`
and `H w_1 + i(E + F) w_1 = 2 w_0`, so skewness gives `2 B(w_0, w_0) = 0`. -/
theorem no_invariant_form_kFinite_neg_one
    (B : kFin (-1) →ₛₗ[starRingEnd ℂ] kFin (-1) →ₗ[ℂ] ℂ)
    (hBE : ∀ u w, B (kE (-1) u) w + B u (kE (-1) w) = 0)
    (hBF : ∀ u w, B (kF (-1) u) w + B u (kF (-1) w) = 0)
    (hBH : ∀ u w, B (kH (-1) u) w + B u (kH (-1) w) = 0) :
    ¬ ∀ u, u ≠ 0 → 0 < (B u u).re := by
  intro hpos
  obtain ⟨hE0, hF0, hH0⟩ := kE_kF_kH_wKF_zero_neg_one
  set w0 := wKF (-1) 0
  set w1 := wKF (-1) 1
  have hl := congrArg (fun u => B u w0) lower_wKF_one_neg_one
  simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply] at hl
  have a := hBH w1 w0
  have b := hBE w1 w0
  have c := hBF w1 w0
  rw [hH0, map_zero, add_zero] at a
  rw [hE0, map_zero, add_zero] at b
  rw [hF0, map_zero, add_zero] at c
  rw [a, b, c] at hl
  simp at hl
  have := hpos w0 (wKF_ne_zero (-1) 0)
  rw [hl] at this
  simp at this

end Lightlike.Lorentz.SL2RPlancherel
