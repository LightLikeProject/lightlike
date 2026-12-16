import Lightlike.FieldTheory.RG.Flow
import Lightlike.ODE.StableManifold.Hyperbolic

/-!
# The flow near a hyperbolic fixed point

At a fixed point `g₀` of a `C¹` RG flow `dg/dl = β(g)` whose linearization `A` is hyperbolic, the flow is governed by
its linearization (`flow_near_hyperbolic_fixedPoint`):

* the trajectories that stay near `g₀` in the past start on a Lipschitz graph over the unstable subspace `E_u` of `A`,
  tangent to it at `g₀` (the local unstable manifold), and those that stay near `g₀` in the future on a Lipschitz
  graph over the stable subspace, tangent to it (the local stable manifold);
* the relevant directions are the eigenvectors with positive eigenvalues: a real eigenvector of `A` lies in `E_u` iff
  its eigenvalue is positive, and in the stable subspace iff it is negative;
* `ν` (`nuExponent`) is the inverse of the largest eigenvalue of an eigenvector in `E_u`
  (`nuExponent_eq_inv_sSup_unstable`), equivalently of the largest positive eigenvalue.

The deviation `x = g − g₀` solves `ẋ = A x + N(x)` with `N(x) = β(g₀ + x) − A x`, which is `C¹` with `N(0) = 0` and
`DN(0) = 0`; the statements are those of `hyperbolic_local_manifolds` for this equation.
The orbits that stay near the fixed point decay exponentially, at every rate below that of the exponential
dichotomy (Teschl's estimate (9.21)): hyperbolic_local_manifolds_decay, in Lightlike/ODE/StableManifold/Decay.lean.

## References

* `teschl-2012`: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 9.4 and Theorem 9.5. The
  graph maps here are Lipschitz and differentiable at `0` with derivative `0`, not `Cᵏ` as there.
* B. Delamotte, arXiv:cond-mat/0702365, §2.5.3: `ν` "is the inverse of the positive eigenvalue of the flow at the
  fixed point".
-/

namespace Lightlike.FieldTheory.RG

open Set Matrix Lightlike.ODE

variable {n : ℕ}

/-- `g` solves the flow on `(−∞, 0]` and stays within `r` of `g₀` there. -/
def IsBackwardTrajectoryNear (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) (r : ℝ) (g : ℝ → Fin n → ℝ) : Prop :=
  (∀ l, l ≤ 0 → ‖g l - g₀‖ ≤ r) ∧ ∀ l, l ≤ 0 → HasDerivWithinAt g (β (g l)) (Iic 0) l

/-- `g` solves the flow on `[0, ∞)` and stays within `r` of `g₀` there. -/
def IsForwardTrajectoryNear (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) (r : ℝ) (g : ℝ → Fin n → ℝ) : Prop :=
  (∀ l, 0 ≤ l → ‖g l - g₀‖ ≤ r) ∧ ∀ l, 0 ≤ l → HasDerivWithinAt g (β (g l)) (Ici 0) l

/-- The nonlinear part of the flow at `g₀`: `N(x) = β(g₀ + x) − A x`. -/
noncomputable def flowRemainder (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  β (g₀ + x) - matCLM (linearization β g₀) x

theorem matCLM_linearization {β : (Fin n → ℝ) → Fin n → ℝ} {g₀ : Fin n → ℝ} (hβ : DifferentiableAt ℝ β g₀) :
    matCLM (linearization β g₀) = fderiv ℝ β g₀ :=
  (hasFDerivAt_linearization hβ).unique hβ.hasFDerivAt

theorem flowRemainder_props {β : (Fin n → ℝ) → Fin n → ℝ} (hβ : ContDiff ℝ 1 β) {g₀ : Fin n → ℝ}
    (hfix : IsFixedPoint β g₀) :
    ContDiff ℝ 1 (flowRemainder β g₀) ∧ flowRemainder β g₀ 0 = 0 ∧ fderiv ℝ (flowRemainder β g₀) 0 = 0 := by
  have hd : DifferentiableAt ℝ β g₀ := (hβ.differentiable one_ne_zero) g₀
  refine ⟨(hβ.comp (contDiff_const.add contDiff_id)).sub (matCLM (linearization β g₀)).contDiff, ?_, ?_⟩
  · simp [flowRemainder, show β g₀ = 0 from hfix]
  · have h1 : HasFDerivAt (fun x => β (g₀ + x)) (fderiv ℝ β g₀) 0 := by
      have h0 : HasFDerivAt β (fderiv ℝ β g₀) (g₀ + 0) := by simpa using hd.hasFDerivAt
      have := h0.comp (0 : Fin n → ℝ) ((hasFDerivAt_id (0 : Fin n → ℝ)).const_add g₀)
      simpa using this
    have h2 : HasFDerivAt (fun x => β (g₀ + x) - matCLM (linearization β g₀) x)
        (fderiv ℝ β g₀ - matCLM (linearization β g₀)) 0 := h1.sub (matCLM (linearization β g₀)).hasFDerivAt
    rw [show flowRemainder β g₀ = fun x => β (g₀ + x) - matCLM (linearization β g₀) x from rfl, h2.fderiv,
      matCLM_linearization hd, sub_self]

/-- The flow written for the deviation from `g₀`: `S x + N(x) = β(g₀ + x)`. -/
theorem flow_deviation (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ x : Fin n → ℝ) :
    matCLM (linearization β g₀) x + flowRemainder β g₀ x = β (g₀ + x) := by
  simp [flowRemainder]

theorem isBackwardOrbitIn_iff {β : (Fin n → ℝ) → Fin n → ℝ} {g₀ : Fin n → ℝ} {r : ℝ} {γ : ℝ → Fin n → ℝ} :
    IsBackwardOrbitIn (matCLM (linearization β g₀)) (flowRemainder β g₀) r γ ↔
      IsBackwardTrajectoryNear β g₀ r (fun l => g₀ + γ l) := by
  simp only [IsBackwardOrbitIn, IsBackwardTrajectoryNear, flow_deviation, add_sub_cancel_left]
  refine and_congr_right fun _ => forall₂_congr fun l _ => ⟨fun h => h.const_add g₀, fun h => ?_⟩
  simpa using h.const_add (-g₀)

theorem isForwardOrbitIn_iff' {β : (Fin n → ℝ) → Fin n → ℝ} {g₀ : Fin n → ℝ} {r : ℝ} {γ : ℝ → Fin n → ℝ} :
    IsForwardOrbitIn (matCLM (linearization β g₀)) (flowRemainder β g₀) r γ ↔
      IsForwardTrajectoryNear β g₀ r (fun l => g₀ + γ l) := by
  simp only [IsForwardOrbitIn, IsForwardTrajectoryNear, flow_deviation, add_sub_cancel_left]
  refine and_congr_right fun _ => forall₂_congr fun l _ => ⟨fun h => h.const_add g₀, fun h => ?_⟩
  simpa using h.const_add (-g₀)

/-- A real number is a critical exponent iff it is the eigenvalue of a real eigenvector of the linearization. -/
theorem ofReal_mem_criticalExponents_iff (β : (Fin n → ℝ) → Fin n → ℝ) (g₀ : Fin n → ℝ) (μ : ℝ) :
    (μ : ℂ) ∈ criticalExponents β g₀ ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ linearization β g₀ *ᵥ v = μ • v := by
  rw [mem_criticalExponents_iff, Matrix.charpoly_map,
    show (μ : ℂ) = algebraMap ℝ ℂ μ from rfl, Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective,
    ← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    rw [← Matrix.toLin'_apply]; exact Module.End.mem_eigenspace_iff.mp hv.1
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hv), hv0⟩

/-- **`ν` is the inverse of the largest eigenvalue of an eigenvector in the unstable subspace.** For a dichotomy
whose unstable subspace contains exactly the real eigenvectors with positive eigenvalues, the positive real critical
exponents are the eigenvalues of the eigenvectors in `E_u`. -/
theorem nuExponent_eq_inv_sSup_unstable {β : (Fin n → ℝ) → Fin n → ℝ} {g₀ : Fin n → ℝ}
    (D : ExpDichotomy (matCLM (linearization β g₀)))
    (hD : ∀ (v : Fin n → ℝ) (μ : ℝ), linearization β g₀ *ᵥ v = μ • v → v ≠ 0 → (D.Pu v = v ↔ 0 < μ)) :
    nuExponent β g₀ =
      (sSup {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ linearization β g₀ *ᵥ v = μ • v ∧ D.Pu v = v})⁻¹ := by
  unfold nuExponent
  congr 2
  ext μ
  simp only [Set.mem_ofPred_eq, ofReal_mem_criticalExponents_iff]
  constructor
  · rintro ⟨⟨v, hv0, hv⟩, hμ⟩
    exact ⟨v, hv0, hv, (hD v μ hv hv0).mpr hμ⟩
  · rintro ⟨v, hv0, hv, hu⟩
    exact ⟨⟨v, hv0, hv⟩, (hD v μ hv hv0).mp hu⟩

/-- **Near a hyperbolic fixed point the flow is governed by its linearization.** At a fixed point `g₀` of a `C¹` flow
whose linearization `A` is hyperbolic there is an exponential dichotomy of `A` such that
* the relevant directions are the eigenvectors with positive eigenvalues: a real eigenvector lies in the unstable
  subspace iff its eigenvalue is positive, and in the stable subspace iff it is negative;
* the trajectories that stay near `g₀` in the past start exactly on a Lipschitz graph `g₀ + u + h(u)` over the unstable
  subspace with `h(0) = 0`, `Dh(0) = 0` (the local unstable manifold, tangent to the unstable subspace);
* the trajectories that stay near `g₀` in the future start exactly on such a graph over the stable subspace (the local
  stable manifold);
* `ν` is the inverse of the largest eigenvalue of an eigenvector in the unstable subspace. -/
theorem flow_near_hyperbolic_fixedPoint {β : (Fin n → ℝ) → Fin n → ℝ} (hβ : ContDiff ℝ 1 β) {g₀ : Fin n → ℝ}
    (hfix : IsFixedPoint β g₀) (hyp : IsHyperbolicMatrix (linearization β g₀)) :
    ∃ D : ExpDichotomy (matCLM (linearization β g₀)),
      (∀ (v : Fin n → ℝ) (μ : ℝ), linearization β g₀ *ᵥ v = μ • v → v ≠ 0 →
        (D.Pu v = v ↔ 0 < μ) ∧ (D.Ps v = v ↔ μ < 0)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
        (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Pu (h ξ) = 0) ∧ (∀ ξ, h (D.Pu ξ) = h ξ) ∧
        ∀ x, ‖D.Pu x‖ < ρ →
          ((∃ g : ℝ → Fin n → ℝ, g 0 = g₀ + x ∧ IsBackwardTrajectoryNear β g₀ r g) ↔ x = D.Pu x + h (D.Pu x))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
        (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Ps (h ξ) = 0) ∧ (∀ ξ, h (D.Ps ξ) = h ξ) ∧
        ∀ x, ‖D.Ps x‖ < ρ →
          ((∃ g : ℝ → Fin n → ℝ, g 0 = g₀ + x ∧ IsForwardTrajectoryNear β g₀ r g) ↔ x = D.Ps x + h (D.Ps x))) ∧
      nuExponent β g₀ =
        (sSup {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ linearization β g₀ *ᵥ v = μ • v ∧ D.Pu v = v})⁻¹ := by
  obtain ⟨hN, hN0, hDN⟩ := flowRemainder_props hβ hfix
  obtain ⟨D, hrel, ⟨r, hr, ρ, hρ, h, h0, hd, hL, hv, hdep, hiff⟩, ⟨r', hr', ρ', hρ', h', h0', hd', hL', hv', hdep',
    hiff'⟩⟩ := hyperbolic_local_manifolds hyp hN hN0 hDN
  -- a trajectory near `g₀` is `g₀` plus an orbit of the deviation equation
  have tr : ∀ {P : (ℝ → Fin n → ℝ) → Prop} {Q : (ℝ → Fin n → ℝ) → Prop} {x : Fin n → ℝ},
      (∀ γ, P γ ↔ Q (fun l => g₀ + γ l)) →
      ((∃ g : ℝ → Fin n → ℝ, g 0 = g₀ + x ∧ Q g) ↔ ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ P γ) := by
    intro P Q x hPQ
    constructor
    · rintro ⟨g, hg0, hg⟩
      refine ⟨fun l => g l - g₀, by show g 0 - g₀ = x; rw [hg0]; abel, (hPQ _).mpr ?_⟩
      simpa using hg
    · rintro ⟨γ, hγ0, hγ⟩
      exact ⟨fun l => g₀ + γ l, by show g₀ + γ 0 = g₀ + x; rw [hγ0], (hPQ γ).mp hγ⟩
  refine ⟨D, hrel, ⟨r, hr, ρ, hρ, h, h0, hd, hL, hv, hdep, fun x hx => ?_⟩,
    ⟨r', hr', ρ', hρ', h', h0', hd', hL', hv', hdep', fun x hx => ?_⟩,
    nuExponent_eq_inv_sSup_unstable D fun v μ hvμ hv0 => (hrel v μ hvμ hv0).1⟩
  · rw [tr fun γ => isBackwardOrbitIn_iff]; exact hiff x hx
  · rw [tr fun γ => isForwardOrbitIn_iff']; exact hiff' x hx

end Lightlike.FieldTheory.RG
