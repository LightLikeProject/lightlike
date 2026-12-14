import Lightlike.Gauge.BRST.BRSTSquare
import Lightlike.Gauge.BRST.KoszulResolution

/-!
# The BRST cohomology in degree 0 for `U(1)` acting on `ℝ²`

`U(1)` acts on `ℝ² = T*ℝ` (coordinates `(x, y)`, Poisson bracket `{f, g} = ∂_x f ∂_y g - ∂_y f ∂_x g`) by rotations, with
moment map `μ(x, y) = (x² + y²)/2 - c`, `c > 0`; `0` is a regular value and `μ⁻¹(0)` is the circle of radius `√(2c)`.

* `C2` is the algebra of smooth functions `ℝ × ℝ → ℝ`, `poissonR2` the Poisson bracket, `U1` the Lie algebra of `U(1)`
  (`ℝ` with the zero bracket, basis `u1Basis = {1}`), `momentU1 c` the moment map `t ↦ t μ`.
* `brstU1 c` is the BRST differential `D = (-1)^c δ_K + δ_1` of `Lightlike/Gauge/BRST/BRSTComplex.lean` for these data,
  on `K = Λ𝔤* ⊗ Λ𝔤 ⊗ C2`; a cochain has total degree `k` (`brstDegree k`) if its components `ω_{T,S}` with
  `#T - #S ≠ k` vanish.

`brst_u1_degree_zero`: the map `ω ↦ ω_{∅,∅}|_{μ⁻¹(0)}` sends the cocycles of degree `0` onto the constant functions on the
circle, and its kernel on the cocycles is the coboundaries `D η` of degree `-1`, on which it vanishes. So
`H⁰_BRST ≅ ℝ`, the constants, which are the `U(1)`-invariant functions on the circle.

Source: the milestone's trust check; a consequence of J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to
symplectic reduction* (1991), Theorem 3.18, p. 17, with the reduced space a point.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset

/-- The smooth functions on `ℝ²`. -/
def smoothFns : Subalgebra ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  mul_mem' {f _} hf hg := (show ContDiff ℝ (⊤ : ℕ∞) f from hf).mul hg
  add_mem' {f _} hf hg := (show ContDiff ℝ (⊤ : ℕ∞) f from hf).add hg
  algebraMap_mem' r := (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => r)

/-- `C^∞(ℝ²)`. -/
abbrev C2 : Type := smoothFns

theorem C2.smooth (f : C2) : ContDiff ℝ (⊤ : ℕ∞) (f : ℝ × ℝ → ℝ) := f.2

/-- `∂f/∂x`. -/
def pdX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- `∂f/∂y`. -/
def pdY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

theorem contDiff_pdX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (pdX f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem contDiff_pdY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (pdY f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The Poisson bracket of `C^∞(ℝ²)` as a function. -/
def poissonFn (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := pdX f p * pdY g p - pdY f p * pdX g p

/-- **The Poisson bracket** `{f, g} = ∂_x f ∂_y g - ∂_y f ∂_x g` on `C^∞(ℝ²)`. -/
def poissonR2 : C2 →ₗ[ℝ] C2 →ₗ[ℝ] C2 :=
  LinearMap.mk₂ ℝ (fun f g => ⟨poissonFn f g, by
      show ContDiff ℝ (⊤ : ℕ∞) _
      exact ((contDiff_pdX (C2.smooth f)).mul (contDiff_pdY (C2.smooth g))).sub ((contDiff_pdY (C2.smooth f)).mul (contDiff_pdX (C2.smooth g)))⟩)
    (fun f₁ f₂ g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_add, Pi.add_apply]
      rw [fderiv_add ((C2.smooth f₁).differentiable (by simp)).differentiableAt
        ((C2.smooth f₂).differentiable (by simp)).differentiableAt]
      simp only [add_apply]; ring)
    (fun r f g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_const_smul ((C2.smooth f).differentiable (by simp)).differentiableAt]
      simp only [smul_apply, smul_eq_mul]; ring)
    (fun f g₁ g₂ => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_add, Pi.add_apply]
      rw [fderiv_add ((C2.smooth g₁).differentiable (by simp)).differentiableAt
        ((C2.smooth g₂).differentiable (by simp)).differentiableAt]
      simp only [add_apply]; ring)
    (fun r f g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_const_smul ((C2.smooth g).differentiable (by simp)).differentiableAt]
      simp only [smul_apply, smul_eq_mul]; ring)

/-- The Lie algebra of `U(1)`: `ℝ` with the zero bracket. -/
def U1 : Type := ℝ

instance : LieRing U1 where
  toAddCommGroup := inferInstanceAs (AddCommGroup ℝ)
  bracket _ _ := (0 : ℝ)
  add_lie _ _ _ := (add_zero (0 : ℝ)).symm
  lie_add _ _ _ := (add_zero (0 : ℝ)).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero (0 : ℝ)).symm

instance : LieAlgebra ℝ U1 where
  toModule := inferInstanceAs (Module ℝ ℝ)
  lie_smul t _ _ := (mul_zero t).symm

/-- The basis `{1}` of `U1`. -/
def u1Basis : Module.Basis (Fin 1) ℝ U1 := Module.Basis.singleton (Fin 1) ℝ

/-- `μ(x, y) = (x² + y²)/2 - c`. -/
def momentFn (c : ℝ) : C2 := ⟨fun p => (p.1 ^ 2 + p.2 ^ 2) / 2 - c, by show ContDiff ℝ (⊤ : ℕ∞) _; fun_prop⟩

/-- **The moment map** of the rotation action, `t ↦ t μ`. -/
def momentU1 (c : ℝ) : U1 →ₗ[ℝ] C2 := LinearMap.toSpanSingleton ℝ C2 (momentFn c)

/-- The BRST differential of `U(1)` acting on `ℝ²` with moment map `μ`. -/
def brstU1 (c : ℝ) (ω : Finset (Fin 1) → Finset (Fin 1) → C2) : Finset (Fin 1) → Finset (Fin 1) → C2 :=
  brstD u1Basis poissonR2 (momentU1 c) ω

/-- A cochain has total degree `k` (ghost number minus antighost number). -/
def brstDegree {n : ℕ} {A : Type*} [Zero A] (k : ℤ) (ω : Finset (Fin n) → Finset (Fin n) → A) : Prop :=
  ∀ T S, (T.card : ℤ) - S.card ≠ k → ω T S = 0

/-- **`H⁰_BRST` is the constants** for `U(1)` acting on `ℝ²` with `μ = |x|²/2 - c`, `c > 0`: on the cocycles of degree `0`,
`ω ↦ ω_{∅,∅}|_{μ⁻¹(0)}` takes exactly the constant values, its kernel is the coboundaries of degree `-1`, and it vanishes
on these. -/
theorem brst_u1_degree_zero {c : ℝ} (hc : 0 < c) :
    (∀ ω, brstDegree 0 ω → brstU1 c ω = 0 →
      ∃ a : ℝ, ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (ω ∅ ∅ : ℝ × ℝ → ℝ) p = a) ∧
    (∀ a : ℝ, ∃ ω, brstDegree 0 ω ∧ brstU1 c ω = 0 ∧ ∀ p, (ω ∅ ∅ : ℝ × ℝ → ℝ) p = a) ∧
    (∀ ω, brstDegree 0 ω → brstU1 c ω = 0 →
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (ω ∅ ∅ : ℝ × ℝ → ℝ) p = 0) →
      ∃ η, brstDegree (-1) η ∧ brstU1 c η = ω) ∧
    (∀ η, brstDegree (-1) η →
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (brstU1 c η ∅ ∅ : ℝ × ℝ → ℝ) p = 0) := by
  sorry

end Lightlike.Gauge.BRST

end
