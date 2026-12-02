import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelAction
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelActionDisc

/-!
# The left and right regular actions of `SL(2,ℝ)` on the target of the Plancherel transform

On `planH = ((even, odd), (D⁺, D⁻))`, `g ∈ SL(2,ℝ)` acts on the left (`planU`) and on the right (`planUR`) component by
component: on the principal parts by the matrices of `π_{-2ρ}(g)` (`princEquiv`, `princREquiv`) and on the discrete parts
by those of `D_n^±(g)` (`discEquiv`, `discREquiv`). Both are unitary representations of `SL(2,ℝ)` on `planH`
(`planU_mul`, `planU_one`, `planUR_mul`, `planUR_one`), with the component formulas of the left action
`Σ_c ⟨ê_a, π(g) ê_c⟩ C_{(c,b)}` (`planU_even`, `planU_odd`, `planU_discP`, `planU_discM`) and of the right action
`Σ_c C_{(a,c)} ⟨ê_c, π(g⁻¹) ê_b⟩` (`planUR_even`, `planUR_odd`, `planUR_discP`, `planUR_discM`).
-/

open MeasureTheory Set Complex Lightlike.Lorentz.SL2R
open scoped InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The left action of `SL(2,ℝ)` on the target of the Plancherel transform.** -/
def planU (g : SL2R) : planH ≃ₗᵢ[ℂ] planH :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.withLpProdCongr 2 (princEquiv 0 g) (princEquiv 1 g))
    (LinearIsometryEquiv.withLpProdCongr 2 (discEquiv discreteSeries discreteSeries_norm g)
      (discEquiv discreteSeriesMinus discreteSeriesMinus_norm' g))

/-- **The right action of `SL(2,ℝ)` on the target of the Plancherel transform.** -/
def planUR (g : SL2R) : planH ≃ₗᵢ[ℂ] planH :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.withLpProdCongr 2 (princREquiv 0 g) (princREquiv 1 g))
    (LinearIsometryEquiv.withLpProdCongr 2 (discREquiv discreteSeries discreteSeries_norm g)
      (discREquiv discreteSeriesMinus discreteSeriesMinus_norm' g))

lemma planU_fst_fst (g : SL2R) (C : planH) : (planU g C).fst.fst = princEquiv 0 g C.fst.fst := rfl
lemma planU_fst_snd (g : SL2R) (C : planH) : (planU g C).fst.snd = princEquiv 1 g C.fst.snd := rfl
lemma planU_snd_fst (g : SL2R) (C : planH) :
    (planU g C).snd.fst = discEquiv discreteSeries discreteSeries_norm g C.snd.fst := rfl
lemma planU_snd_snd (g : SL2R) (C : planH) :
    (planU g C).snd.snd = discEquiv discreteSeriesMinus discreteSeriesMinus_norm' g C.snd.snd := rfl
lemma planUR_fst_fst (g : SL2R) (C : planH) : (planUR g C).fst.fst = princREquiv 0 g C.fst.fst := rfl
lemma planUR_fst_snd (g : SL2R) (C : planH) : (planUR g C).fst.snd = princREquiv 1 g C.fst.snd := rfl
lemma planUR_snd_fst (g : SL2R) (C : planH) :
    (planUR g C).snd.fst = discREquiv discreteSeries discreteSeries_norm g C.snd.fst := rfl
lemma planUR_snd_snd (g : SL2R) (C : planH) :
    (planUR g C).snd.snd = discREquiv discreteSeriesMinus discreteSeriesMinus_norm' g C.snd.snd := rfl

lemma planH_ext {C D : planH} (h1 : C.fst.fst = D.fst.fst) (h2 : C.fst.snd = D.fst.snd)
    (h3 : C.snd.fst = D.snd.fst) (h4 : C.snd.snd = D.snd.snd) : C = D := by
  have e1 : C.fst = D.fst := by apply WithLp.ofLp_injective; exact Prod.ext h1 h2
  have e2 : C.snd = D.snd := by apply WithLp.ofLp_injective; exact Prod.ext h3 h4
  apply WithLp.ofLp_injective
  exact Prod.ext e1 e2

/-- The left action is a representation. -/
theorem planU_mul (g h : SL2R) (C : planH) : planU (g * h) C = planU g (planU h C) :=
  planH_ext (princOp_mul 0 g h _) (princOp_mul 1 g h _) (discEquiv_mul discreteSeries discreteSeries_norm g h _)
    (discEquiv_mul discreteSeriesMinus discreteSeriesMinus_norm' g h _)

theorem planU_one (C : planH) : planU 1 C = C :=
  planH_ext (princOp_one 0 _) (princOp_one 1 _) (discEquiv_one discreteSeries discreteSeries_norm _) (discEquiv_one discreteSeriesMinus discreteSeriesMinus_norm' _)

/-- The right action is a representation. -/
theorem planUR_mul (g h : SL2R) (C : planH) : planUR (g * h) C = planUR g (planUR h C) :=
  planH_ext (princREquiv_mul 0 g h _) (princREquiv_mul 1 g h _) (discREquiv_mul discreteSeries discreteSeries_norm g h _)
    (discREquiv_mul discreteSeriesMinus discreteSeriesMinus_norm' g h _)

theorem planUR_one (C : planH) : planUR 1 C = C :=
  planH_ext (princREquiv_one 0 _) (princREquiv_one 1 _) (discREquiv_one discreteSeries discreteSeries_norm _)
    (discREquiv_one discreteSeriesMinus discreteSeriesMinus_norm' _)

lemma princCoef_zero_eq (g : SL2R) (ρ : ℝ) (a c : ℤ) :
    princCoef 0 g ρ a c = ⟪eHat (-(2 * ρ)) a, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) c)⟫_ℂ := by
  rw [princCoef, eHat_eq_hatVec, eHat_eq_hatVec]

lemma princCoef_one_eq (g : SL2R) (ρ : ℝ) (a c : ℤ) :
    princCoef 1 g ρ a c = ⟪oHat (-(2 * ρ)) a, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) c)⟫_ℂ := rfl

/-- **The left action on the even principal part.** -/
theorem planU_even (g : SL2R) (C : planH) (p : ℤ × ℤ) :
    (((planU g C).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, ⟪eHat (-(2 * ρ)) p.1, principalSeries 0 (-(2 * ρ)) g (eHat (-(2 * ρ)) c)⟫_ℂ *
        (((C.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) (c, p.2)) : ℝ → ℂ) ρ := by
  rw [planU_fst_fst, princEquiv_apply, princOp]
  filter_upwards [fieldOp_apply_ae (isUnitaryField_princCoef 0 g) C.fst.fst p] with ρ hρ
  rw [hρ]
  simp only [princCoef_zero_eq]

/-- **The left action on the odd principal part.** -/
theorem planU_odd (g : SL2R) (C : planH) (p : ℤ × ℤ) :
    (((planU g C).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, ⟪oHat (-(2 * ρ)) p.1, principalSeries 1 (-(2 * ρ)) g (oHat (-(2 * ρ)) c)⟫_ℂ *
        (((C.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) (c, p.2)) : ℝ → ℂ) ρ := by
  rw [planU_fst_snd, princEquiv_apply, princOp]
  exact fieldOp_apply_ae (isUnitaryField_princCoef 1 g) C.fst.snd p

/-- **The right action on the even principal part.** -/
theorem planUR_even (g : SL2R) (C : planH) (p : ℤ × ℤ) :
    (((planUR g C).fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, (((C.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) (p.1, c)) : ℝ → ℂ) ρ *
        ⟪eHat (-(2 * ρ)) c, principalSeries 0 (-(2 * ρ)) g⁻¹ (eHat (-(2 * ρ)) p.2)⟫_ℂ := by
  rw [planUR_fst_fst]
  filter_upwards [princREquiv_apply_ae 0 g C.fst.fst p] with ρ hρ
  rw [hρ]
  simp only [princCoef_zero_eq]

/-- **The right action on the odd principal part.** -/
theorem planUR_odd (g : SL2R) (C : planH) (p : ℤ × ℤ) :
    (((planUR g C).fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, (((C.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) (p.1, c)) : ℝ → ℂ) ρ *
        ⟪oHat (-(2 * ρ)) c, principalSeries 1 (-(2 * ρ)) g⁻¹ (oHat (-(2 * ρ)) p.2)⟫_ℂ := by
  rw [planUR_fst_snd]
  exact princREquiv_apply_ae 1 g C.fst.snd p

/-- **The left action on the holomorphic discrete part.** -/
theorem planU_discP (g : SL2R) (C : planH) (q : ℕ × ℕ × ℕ) :
    ((planU g C).snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = ∑' k, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1,
      discreteSeries (q.1 + 2) g (kUnit (show 2 ≤ q.1 + 2 by omega) k)⟫_ℂ *
        (C.snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) (q.1, k, q.2.2) := by
  rw [planU_snd_fst, discEquiv_apply]

/-- **The left action on the antiholomorphic discrete part.** -/
theorem planU_discM (g : SL2R) (C : planH) (q : ℕ × ℕ × ℕ) :
    ((planU g C).snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = ∑' k, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1,
      discreteSeriesMinus (q.1 + 2) g (kUnit (show 2 ≤ q.1 + 2 by omega) k)⟫_ℂ *
        (C.snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) (q.1, k, q.2.2) := by
  rw [planU_snd_snd, discEquiv_apply]

/-- **The right action on the holomorphic discrete part.** -/
theorem planUR_discP (g : SL2R) (C : planH) (q : ℕ × ℕ × ℕ) :
    ((planUR g C).snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = ∑' k, (C.snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) (q.1, q.2.1, k) *
      ⟪kUnit (show 2 ≤ q.1 + 2 by omega) k, discreteSeries (q.1 + 2) g⁻¹ (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ := by
  rw [planUR_snd_fst, discREquiv_apply]

/-- **The right action on the antiholomorphic discrete part.** -/
theorem planUR_discM (g : SL2R) (C : planH) (q : ℕ × ℕ × ℕ) :
    ((planUR g C).snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = ∑' k, (C.snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) (q.1, q.2.1, k) *
      ⟪kUnit (show 2 ≤ q.1 + 2 by omega) k,
        discreteSeriesMinus (q.1 + 2) g⁻¹ (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ := by
  rw [planUR_snd_snd, discREquiv_apply]

end Lightlike.Lorentz.SL2ROddPlancherel
