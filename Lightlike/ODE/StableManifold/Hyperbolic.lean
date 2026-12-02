import Lightlike.ODE.StableManifold.LocalStable

/-!
# The local stable and unstable manifolds of a hyperbolic fixed point

For a hyperbolic real matrix `A` the stable/unstable projections give an exponential dichotomy of `x ↦ A x`
(`exists_expDichotomy_of_hyperbolic`), and a real eigenvector of `A` lies in the unstable subspace if and only if its
eigenvalue is positive, in the stable subspace if and only if it is negative (`eigenvector_mem_iff`). For
`ẋ = A x + N(x)` with `N` `C¹`, `N(0) = 0`, `DN(0) = 0`, the local unstable and stable manifolds are Lipschitz graphs
over these subspaces, tangent to them at `0` (`hyperbolic_local_manifolds`): near the fixed point the flow is governed by
its linearization, and the directions that leave it, the relevant ones, are spanned at `0` by the unstable subspace,
which contains every eigenvector with a positive eigenvalue and none with a negative one.

## References

* `teschl-2012`: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 9.4 and Theorem 9.5. The
  graph maps here are Lipschitz and differentiable at `0` with derivative `0`, not `Cᵏ` as there.
-/

namespace Lightlike.ODE

open Polynomial Matrix NormedSpace

variable {n : ℕ}

/-- A projection with `q(A) P = 0`, commuting with `A`, kills every real eigenvector of `A` whose eigenvalue is not a
root of `q`. -/
theorem mulVec_eq_zero_of_eigenvector {A P : Matrix (Fin n) (Fin n) ℝ} (hc : Commute P A) {q : ℝ[X]}
    (hq : aeval A q * P = 0) {v : Fin n → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) (hμ : ¬ IsCRoot q (μ : ℂ)) :
    P *ᵥ v = 0 := by
  by_contra hw
  have hAw : A *ᵥ (P *ᵥ v) = μ • (P *ᵥ v) := by
    calc A *ᵥ (P *ᵥ v) = (A * P) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (P * A) *ᵥ v := by rw [hc.eq]
      _ = P *ᵥ (A *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = μ • (P *ᵥ v) := by rw [hv, Matrix.mulVec_smul]
  have hev : Module.End.HasEigenvector (Matrix.toLin' A) μ (P *ᵥ v) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hAw), hw⟩
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := q) hev
  have e : aeval (Matrix.toLin' A) q = Matrix.toLin' (aeval A q) :=
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] _).toAlgHom A q
  have h2 : aeval (Matrix.toLin' A) q (P *ᵥ v) = 0 := by
    rw [e, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hq, Matrix.zero_mulVec]
  rw [h1] at h2
  have hz : eval μ q = 0 := (smul_eq_zero.mp h2).resolve_right hw
  apply hμ
  show aeval (algebraMap ℝ ℂ μ) q = 0
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hz, map_zero]

/-- **The relevant directions.** For a split `P_s + P_u = 1` of `A` by polynomials with roots in the left and the right
half-plane, a real eigenvector lies in the unstable subspace iff its eigenvalue is positive, and in the stable subspace
iff its eigenvalue is negative. -/
theorem eigenvector_mem_iff {A Ps Pu : Matrix (Fin n) (Fin n) ℝ} (hsum : Ps + Pu = 1) (hcs : Commute Ps A)
    (hcu : Commute Pu A) {qs qu : ℝ[X]} (hqs : aeval A qs * Ps = 0) (hrs : ∀ z, IsCRoot qs z → z.re < 0)
    (hqu : aeval A qu * Pu = 0) (hru : ∀ z, IsCRoot qu z → 0 < z.re) {v : Fin n → ℝ} {μ : ℝ}
    (hv : A *ᵥ v = μ • v) (hv0 : v ≠ 0) : (Pu *ᵥ v = v ↔ 0 < μ) ∧ (Ps *ᵥ v = v ↔ μ < 0) := by
  have hsplit : Ps *ᵥ v + Pu *ᵥ v = v := by rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have hs0 : 0 ≤ μ → Ps *ᵥ v = 0 := fun h =>
    mulVec_eq_zero_of_eigenvector hcs hqs hv fun hr => by have := hrs _ hr; simp at this; linarith
  have hu0 : μ ≤ 0 → Pu *ᵥ v = 0 := fun h =>
    mulVec_eq_zero_of_eigenvector hcu hqu hv fun hr => by have := hru _ hr; simp at this; linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hμ
    exact hv0 (h.symm.trans (hu0 (not_lt.mp hμ)))
  · rw [hs0 h.le, zero_add] at hsplit; exact hsplit
  · by_contra hμ
    exact hv0 (h.symm.trans (hs0 (not_lt.mp hμ)))
  · rw [hu0 h.le, add_zero] at hsplit; exact hsplit

theorem matCLM_zero : matCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext v i; simp [matCLM]

/-- **The exponential dichotomy of a hyperbolic matrix**, as a dichotomy of `x ↦ A x`, with the relevant directions:
a real eigenvector lies in the unstable subspace iff its eigenvalue is positive, in the stable one iff negative. -/
theorem exists_expDichotomy_of_hyperbolic {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHyperbolicMatrix A) :
    ∃ D : ExpDichotomy (matCLM A), ∀ (v : Fin n → ℝ) (μ : ℝ), A *ᵥ v = μ • v → v ≠ 0 →
      (D.Pu v = v ↔ 0 < μ) ∧ (D.Ps v = v ↔ μ < 0) := by
  obtain ⟨Ps, Pu, hsum, h1, h2, hcs, hcu, ⟨qs, qu, hqs, hrs, hqu, hru⟩, K, hK, α, hα, hb⟩ := exists_dichotomy hA
  refine ⟨{ Ps := matCLM Ps, Pu := matCLM Pu
            sum := by rw [← matCLM_add, hsum, matCLM_one]
            su := by rw [← matCLM_mul, h1, matCLM_zero]
            us := by rw [← matCLM_mul, h2, matCLM_zero]
            cs := (commute_matCLM hcs).symm
            cu := (commute_matCLM hcu).symm
            K := K, α := α, hK := hK, hα := hα
            bs := fun t ht => (hb t ht).1
            bu := fun t ht => (hb t ht).2 }, fun v μ hv hv0 => ?_⟩
  exact eigenvector_mem_iff hsum hcs hcu hqs hrs hqu hru hv hv0

/-- **Near a hyperbolic fixed point the flow is governed by its linearization.** For `ẋ = A x + N(x)` with `A`
hyperbolic and `N` `C¹`, `N(0) = 0`, `DN(0) = 0`, there is an exponential dichotomy of `A` whose unstable subspace
contains exactly the real eigenvectors with positive eigenvalues (and the stable one those with negative eigenvalues),
such that near `0` the points with a backward orbit in a small ball form a Lipschitz graph over the unstable subspace
tangent to it at `0` (the local unstable manifold), and the points with a forward orbit in a small ball form a Lipschitz
graph over the stable subspace tangent to it at `0` (the local stable manifold). -/
theorem hyperbolic_local_manifolds {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHyperbolicMatrix A)
    {N : (Fin n → ℝ) → Fin n → ℝ} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0) (hD : fderiv ℝ N 0 = 0) :
    ∃ D : ExpDichotomy (matCLM A),
      (∀ (v : Fin n → ℝ) (μ : ℝ), A *ᵥ v = μ • v → v ≠ 0 → (D.Pu v = v ↔ 0 < μ) ∧ (D.Ps v = v ↔ μ < 0)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
        (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Pu (h ξ) = 0) ∧ (∀ ξ, h (D.Pu ξ) = h ξ) ∧
        ∀ x, ‖D.Pu x‖ < ρ →
          ((∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsBackwardOrbitIn (matCLM A) N r γ) ↔ x = D.Pu x + h (D.Pu x))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
        (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Ps (h ξ) = 0) ∧ (∀ ξ, h (D.Ps ξ) = h ξ) ∧
        ∀ x, ‖D.Ps x‖ < ρ →
          ((∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsForwardOrbitIn (matCLM A) N r γ) ↔ x = D.Ps x + h (D.Ps x))) := by
  obtain ⟨D, hD'⟩ := exists_expDichotomy_of_hyperbolic hA
  exact ⟨D, hD', exists_local_unstable_graph D hN hN0 hD, exists_local_stable_graph D hN hN0 hD⟩

end Lightlike.ODE
