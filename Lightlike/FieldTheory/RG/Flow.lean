import Lightlike.FieldTheory.RG.OneLoop
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Basic

/-!
# The renormalization-group flow, its fixed points and critical exponents

The renormalization-group flow of finitely many couplings `g ∈ ℝⁿ` is the autonomous ODE `dg/dl = β(g)` for a vector
field `β : ℝⁿ → ℝⁿ` (`IsRGTrajectory`). Its fixed points are the zeros of `β`, the constant trajectories
(`isFixedPoint_iff_const`). The linearized flow at a fixed point `g★` is the matrix of the derivative `Dβ(g★)`
(`linearization`), its eigenvalues are the critical exponents (`criticalExponents`, the complex spectrum, the roots of
the characteristic polynomial: `mem_criticalExponents_iff`), the relevant ones are those with positive real part
(`relevantExponents`), and `ν` is the inverse of the largest positive eigenvalue (`nuExponent`). No stability notion is
defined here.

For the one-loop φ⁴ flow transported to `ℝ²` (`oneLoopFlowFin`) the critical exponents at the Wilson–Fisher point are
`{λ₊, −ε}` and at the Gaussian point `{2, ε}`, and `nuExponent` is the `ν` of `OneLoop.lean`
(`nuExponent_wilsonFisher`, `nuExponent_gaussian`).

## References

* B. Delamotte, arXiv:cond-mat/0702365, §2.5.3: `ν` "is the inverse of the positive eigenvalue of the flow at the
  fixed point".
* P. C. Hohenberg, A. P. Krekhov, arXiv:1410.7285, §V.E, eqs. (5.54)–(5.58).
-/

namespace Lightlike.FieldTheory.RG

open Filter Topology Polynomial

variable {n : ℕ}

/-- **An RG trajectory**: a solution of the autonomous ODE `dg/dl = β(g)`. -/
def IsRGTrajectory (β : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → Fin n → ℝ) : Prop :=
  ∀ l, HasDerivAt g (β (g l)) l

/-- **A fixed point** of the flow: a zero of `β`. -/
def IsFixedPoint (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) : Prop := β g₀ = 0

/-- The fixed points are exactly the constant RG trajectories. -/
theorem isFixedPoint_iff_const (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) :
    IsFixedPoint β g₀ ↔ IsRGTrajectory β (fun _ => g₀) := by
  constructor
  · intro h l
    rw [h]; exact hasDerivAt_const l g₀
  · intro h
    exact (h 0).unique (hasDerivAt_const 0 g₀)

/-- **The linearized flow** at `g₀`: the matrix of the derivative `Dβ(g₀)`. -/
noncomputable def linearization (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ β g₀ : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)

/-- The linearization is the derivative: `β(g₀ + δ) = β(g₀) + L δ + o(δ)`. -/
theorem hasFDerivAt_linearization {β : (Fin n → ℝ) → Fin n → ℝ} {g₀ : Fin n → ℝ} (hβ : DifferentiableAt ℝ β g₀) :
    HasFDerivAt β (LinearMap.toContinuousLinearMap (Matrix.toLin' (linearization β g₀))) g₀ := by
  convert hβ.hasFDerivAt using 1
  ext v
  simp [linearization]

/-- **The critical exponents** at `g₀`: the complex eigenvalues of the linearized flow. -/
noncomputable def criticalExponents (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) : Set ℂ :=
  spectrum ℂ ((linearization β g₀).map (algebraMap ℝ ℂ))

/-- The critical exponents are the roots of the characteristic polynomial; there are finitely many. -/
theorem mem_criticalExponents_iff (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) (y : ℂ) :
    y ∈ criticalExponents β g₀ ↔ ((linearization β g₀).map (algebraMap ℝ ℂ)).charpoly.IsRoot y :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

theorem criticalExponents_finite (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) :
    (criticalExponents β g₀).Finite :=
  Matrix.finite_spectrum _

/-- **The relevant exponents**: the critical exponents with positive real part (the relevant directions). -/
def relevantExponents (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) : Set ℂ :=
  {y | y ∈ criticalExponents β g₀ ∧ 0 < y.re}

/-- **The correlation-length exponent** `ν`: the inverse of the largest positive (real) eigenvalue of the linearized
flow. With no positive real eigenvalue this is the junk value `0` (`sSup ∅ = 0`, `0⁻¹ = 0`); statements about `ν`
assume one exists. -/
noncomputable def nuExponent (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) : ℝ :=
  (sSup {μ : ℝ | (μ : ℂ) ∈ criticalExponents β g₀ ∧ 0 < μ})⁻¹

/-! ## The one-loop flow -/

/-- The coordinates `ℝ² ≃ ℝ × ℝ`. -/
noncomputable abbrev e2 : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- **The one-loop flow on `ℝ²`**: `oneLoopFlow` in the coordinates `(g 0, g 1) = (a, b)`. -/
noncomputable def oneLoopFlowFin (N : ℕ) (ε : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  e2.symm ∘ oneLoopFlow N ε ∘ e2

/-- The linearization of a transported triangular map is the triangular matrix. -/
theorem linearization_oneLoopFlowFin (N : ℕ) (ε : ℝ) (x : ℝ × ℝ) :
    linearization (oneLoopFlowFin N ε) (e2.symm x) =
      !![2 - ((N : ℝ) + 2) * x.2, ((N : ℝ) + 2) * (1 - x.1); 0, ε - 2 * ((N : ℝ) + 8) * x.2] := by
  have h : HasFDerivAt (oneLoopFlowFin N ε)
      ((e2.symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ).comp ((jac N ε x).comp (e2 : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ))) (e2.symm x) := by
    have h1 := hasFDerivAt_oneLoopFlow N ε x
    rw [← e2.apply_symm_apply x] at h1
    exact (e2.symm.hasFDerivAt).comp _ (h1.comp _ e2.hasFDerivAt)
  unfold linearization
  rw [h.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, jac]

/-- The spectrum of an upper triangular `2 × 2` matrix is its diagonal. -/
theorem spectrum_triangular (p q r : ℝ) :
    spectrum ℂ ((!![p, q; 0, r] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) = {(p : ℂ), (r : ℂ)} := by
  ext y
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    map_zero, mul_zero, sub_zero, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    Set.mem_insert_iff, Set.mem_singleton_iff, Complex.coe_algebraMap, Complex.ofReal_zero]
  have : y ^ 2 - ((p : ℂ) + r) * y + (p : ℂ) * r = (y - p) * (y - r) := by ring
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The critical exponents at the Wilson–Fisher point** are `λ₊` and `−ε`. -/
theorem criticalExponents_wilsonFisher (N : ℕ) (ε : ℝ) :
    criticalExponents (oneLoopFlowFin N ε) (e2.symm (wilsonFisher N ε)) = {(lamWF N ε : ℂ), ((-ε : ℝ) : ℂ)} := by
  unfold criticalExponents
  rw [linearization_oneLoopFlowFin]
  have h1 : 2 - ((N : ℝ) + 2) * (wilsonFisher N ε).2 = lamWF N ε := by
    simp only [wilsonFisher, wfCoupling, lamWF]; ring
  have h2 : ε - 2 * ((N : ℝ) + 8) * (wilsonFisher N ε).2 = -ε := by
    have h8 := (N8_pos N).ne'
    simp only [wilsonFisher, wfCoupling]; field_simp; ring
  rw [h1, h2, spectrum_triangular]

/-- **`ν` from the linearization at the Wilson–Fisher point** is `nuWF`, for `0 < ε < 2(N+8)/(N+2)`. -/
theorem nuExponent_wilsonFisher {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hsmall : ((N : ℝ) + 2) * ε < 2 * ((N : ℝ) + 8)) :
    nuExponent (oneLoopFlowFin N ε) (e2.symm (wilsonFisher N ε)) = nuWF N ε := by
  have hlam := (wilsonFisher_hyperbolic hε hsmall).1
  have hset : {μ : ℝ | (μ : ℂ) ∈ criticalExponents (oneLoopFlowFin N ε) (e2.symm (wilsonFisher N ε)) ∧ 0 < μ} =
      {lamWF N ε} := by
    ext μ
    rw [criticalExponents_wilsonFisher]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · linarith
    · rintro rfl; exact ⟨Or.inl rfl, hlam⟩
  rw [nuExponent, hset, csSup_singleton, nuWF, one_div]

/-- **The critical exponents at the Gaussian point** are `2` and `ε`. -/
theorem criticalExponents_gaussian (N : ℕ) (ε : ℝ) :
    criticalExponents (oneLoopFlowFin N ε) 0 = {((2 : ℝ) : ℂ), (ε : ℂ)} := by
  have h0 : (0 : Fin 2 → ℝ) = e2.symm 0 := (map_zero e2.symm).symm
  unfold criticalExponents
  rw [h0, linearization_oneLoopFlowFin]
  simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero, mul_one]
  exact spectrum_triangular _ _ _

/-- **`ν` from the linearization at the Gaussian point is `1/2`**, for every `ε < 2` (for `ε ≤ 0` the only positive
exponent is `2`). -/
theorem nuExponent_gaussian (N : ℕ) {ε : ℝ} (hε2 : ε < 2) :
    nuExponent (oneLoopFlowFin N ε) 0 = 1 / 2 := by
  have hmem : ∀ μ : ℝ, (μ : ℂ) ∈ criticalExponents (oneLoopFlowFin N ε) 0 ↔ μ = 2 ∨ μ = ε := by
    intro μ
    rw [criticalExponents_gaussian]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
  have hG : IsGreatest {μ : ℝ | (μ : ℂ) ∈ criticalExponents (oneLoopFlowFin N ε) 0 ∧ 0 < μ} 2 := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      exact ⟨(hmem 2).2 (Or.inl rfl), two_pos⟩
    · intro μ hμ
      simp only [Set.mem_setOf_eq] at hμ
      rcases (hmem μ).1 hμ.1 with rfl | rfl
      · exact le_rfl
      · exact hε2.le
  rw [nuExponent, hG.csSup_eq, one_div]

end Lightlike.FieldTheory.RG
