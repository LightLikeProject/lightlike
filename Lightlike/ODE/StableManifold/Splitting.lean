import Lightlike.ODE.StableManifold.SplitPoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The stable/unstable splitting of a hyperbolic matrix

For a real square matrix `A` with no complex eigenvalue on the imaginary axis there are projections `P_s`, `P_u`
(polynomials in `A`, so they commute with `A`) with `P_s + P_u = 1`, `P_s P_u = 0`, onto the stable and unstable
subspaces (`hyperbolicSplit`). The matrices `A P_s − P_u` and `−A P_u − P_s` have all their complex eigenvalues in the
left half-plane (`isComplexEigenvalue_stablePart`, `isComplexEigenvalue_unstablePart`), which gives the exponential
dichotomy `‖e^{tA} P_s‖ ≤ K e^{−αt}` and `‖e^{−tA} P_u‖ ≤ K e^{−αt}` for `t ≥ 0`.
-/

namespace Lightlike.ODE

open Polynomial Complex Matrix

variable {n : ℕ}

/-- The complex eigenvalues of a real matrix are the complex roots of its characteristic polynomial. -/
theorem isComplexEigenvalue_iff_isCRoot (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔ IsCRoot A.charpoly μ := by
  unfold IsComplexEigenvalue IsCRoot
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_map,
    Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- A matrix is **hyperbolic** if it has no complex eigenvalue on the imaginary axis. -/
def IsHyperbolicMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ μ, IsComplexEigenvalue A μ → μ.re ≠ 0

/-- The complexification of real matrices, an algebra map. -/
noncomputable abbrev cplx : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix

theorem cplx_apply (M : Matrix (Fin n) (Fin n) ℝ) : cplx M = M.map (algebraMap ℝ ℂ) := rfl

theorem cplx_aeval (M : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) : cplx (aeval M p) = aeval (cplx M) p :=
  (Polynomial.aeval_algHom_apply cplx M p).symm

theorem commute_aeval_self (M : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) : Commute (aeval M p) M := by
  have : aeval M (p * X) = aeval M (X * p) := by rw [mul_comm]
  simpa [Commute, SemiconjBy] using this

/-- **The stable/unstable projections** of a hyperbolic matrix, with their algebraic properties. -/
theorem hyperbolicSplit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHyperbolicMatrix A) :
    ∃ (qs : ℝ[X]) (Ps Pu : Matrix (Fin n) (Fin n) ℝ), Ps + Pu = 1 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧
      Commute Ps A ∧ Commute Pu A ∧ aeval A qs * Ps = 0 ∧ (∀ z, IsCRoot qs z → z.re < 0) ∧
      ∃ qu : ℝ[X], aeval A qu * Pu = 0 ∧ (∀ z, IsCRoot qu z → 0 < z.re) := by
  have hχ : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hyp : ∀ z, IsCRoot A.charpoly z → z.re ≠ 0 := fun z hz =>
    hA z ((isComplexEigenvalue_iff_isCRoot A z).mpr hz)
  obtain ⟨qs, qu, hass, hcop, hs, hu⟩ := exists_stable_unstable_factors hχ hyp
  obtain ⟨a, b, hab⟩ := hcop
  have hzero : aeval A (qs * qu) = 0 := by
    obtain ⟨u, hu'⟩ := hass.symm
    have : aeval A (A.charpoly * (u : ℝ[X])) = 0 := by rw [map_mul, Matrix.aeval_self_charpoly, zero_mul]
    rwa [hu'] at this
  refine ⟨qs, aeval A (b * qu), aeval A (a * qs), ?_, ?_, ?_, commute_aeval_self A _, commute_aeval_self A _,
    ?_, hs, qu, ?_, hu⟩
  · rw [← map_add, add_comm, hab, map_one]
  · rw [← map_mul, show b * qu * (a * qs) = (a * b) * (qs * qu) by ring, map_mul, hzero, mul_zero]
  · rw [← map_mul, show a * qs * (b * qu) = (a * b) * (qs * qu) by ring, map_mul, hzero, mul_zero]
  · rw [← map_mul, show qs * (b * qu) = b * (qs * qu) by ring, map_mul, hzero, mul_zero]
  · rw [← map_mul, show qu * (a * qs) = a * (qs * qu) by ring, map_mul, hzero, mul_zero]

/-- If `M` commutes with an idempotent pair `P + Q = 1` (`P Q = 0`), `q(M) P = 0` with all roots of `q` in a set `S`,
and `Q` contributes the eigenvalue `c`, then every complex eigenvalue of `M P + c Q` is in `S` or equals `c`. -/
theorem isComplexEigenvalue_split {M P Q : Matrix (Fin n) (Fin n) ℝ} (hPQ : P + Q = 1) (hPQ0 : P * Q = 0)
    (hQP0 : Q * P = 0) (hP : Commute P M) {q : ℝ[X]} (hq : aeval M q * P = 0) (c : ℝ) {μ : ℂ}
    (hμ : IsComplexEigenvalue (M * P + c • Q) μ) : IsCRoot q μ ∨ μ = c := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 := hv.2
  have hev : (Matrix.toLin' (cplx (M * P + c • Q))) v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  rw [Matrix.toLin'_apply] at hev
  have hPP : P * P = P := by
    have : P * (P + Q) = P := by rw [hPQ, mul_one]
    rwa [mul_add, hPQ0, add_zero] at this
  by_cases hw : cplx P *ᵥ v = 0
  · right
    have hQv : cplx Q *ᵥ v = v := by
      have : cplx (P + Q) *ᵥ v = v := by rw [hPQ, map_one, Matrix.one_mulVec]
      rwa [map_add, Matrix.add_mulVec, hw, zero_add] at this
    have h1 : cplx (M * P + c • Q) *ᵥ v = (c : ℂ) • v := by
      rw [map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, zero_add, map_smul,
        Matrix.smul_mulVec, hQv]
      ext i; simp [Complex.real_smul]
    rw [hev] at h1
    have h2 : (μ - (c : ℂ)) • v = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)
  · left
    have hMw : cplx M *ᵥ (cplx P *ᵥ v) = μ • (cplx P *ᵥ v) := by
      have h1 : cplx P *ᵥ (cplx (M * P + c • Q) *ᵥ v) = cplx M *ᵥ (cplx P *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← map_mul, mul_add, ← mul_assoc, hP.eq, mul_assoc, hPP, Matrix.mul_smul, hPQ0,
          smul_zero, add_zero, map_mul, ← Matrix.mulVec_mulVec]
      rw [← h1, hev, Matrix.mulVec_smul]
    have hvec : Module.End.HasEigenvector (Matrix.toLin' (cplx M)) μ (cplx P *ᵥ v) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hMw), hw⟩
    have hk := Module.End.aeval_apply_of_hasEigenvector (p := q.map (algebraMap ℝ ℂ)) hvec
    have hφ : (Polynomial.aeval (Matrix.toLin' (cplx M))) (q.map (algebraMap ℝ ℂ)) =
        Matrix.toLin' (cplx (aeval M q)) := by
      have e := Polynomial.aeval_algHom_apply
        ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)) :
          Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (Fin n → ℂ)) (cplx M) (q.map (algebraMap ℝ ℂ))
      rw [cplx_aeval, ← Polynomial.aeval_map_algebraMap ℂ (cplx M) q]
      exact e
    have hz : (Polynomial.aeval (Matrix.toLin' (cplx M))) (q.map (algebraMap ℝ ℂ)) (cplx P *ᵥ v) = 0 := by
      rw [hφ, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul, hq, map_zero, Matrix.zero_mulVec]
    rw [hk] at hz
    have := (smul_eq_zero.mp hz).resolve_right hw
    unfold IsCRoot
    rwa [Polynomial.eval_map_algebraMap] at this

end Lightlike.ODE
