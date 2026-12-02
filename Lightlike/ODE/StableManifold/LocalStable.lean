import Lightlike.ODE.StableManifold.LocalUnstable

/-!
# The local stable manifold, by time reversal

Reversing time turns `ẋ = S x + N(x)` into `ẋ = −S x − N(x)` and exchanges the two halves of an exponential dichotomy
(`ExpDichotomy.reverse`); forward orbits become backward orbits (`isForwardOrbitIn_iff`). The local unstable manifold
of the reversed equation is therefore the local stable manifold of the original one
(`exists_local_stable_graph`): a Lipschitz graph over the stable subspace, tangent to it at `0`.
-/

namespace Lightlike.ODE

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

/-- `γ` solves `ẋ = S x + N(x)` on `[0, ∞)` and stays in the closed ball of radius `r` there. -/
def IsForwardOrbitIn (S : E →L[ℝ] E) (N : E → E) (r : ℝ) (γ : ℝ → E) : Prop :=
  (∀ t, 0 ≤ t → ‖γ t‖ ≤ r) ∧ ∀ t, 0 ≤ t → HasDerivWithinAt γ (S (γ t) + N (γ t)) (Ici 0) t

omit [CompleteSpace E] in
theorem hasDerivWithinAt_reflect {γ : ℝ → E} {f' : E} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ f' s (-t)) :
    HasDerivWithinAt (fun u => γ (-u)) (-f') (Neg.neg ⁻¹' s) t := by
  have := h.scomp t (hasDerivAt_neg t).hasDerivWithinAt (mapsTo_preimage Neg.neg s)
  rw [neg_one_smul] at this
  exact this

omit [CompleteSpace E] in
/-- **Time reversal.** `γ` is a forward orbit of `ẋ = S x + N(x)` in the ball iff `t ↦ γ(−t)` is a backward orbit of
`ẋ = −S x − N(x)` in the ball. -/
theorem isForwardOrbitIn_iff {N : E → E} {r : ℝ} {γ : ℝ → E} :
    IsForwardOrbitIn S N r γ ↔ IsBackwardOrbitIn (-S) (fun x => -N x) r (fun t => γ (-t)) := by
  have hI : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext; simp
  have hJ : (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici 0 := by ext; simp
  constructor
  · rintro ⟨hb, hd⟩
    refine ⟨fun t ht => hb (-t) (by linarith), fun t ht => ?_⟩
    have := hasDerivWithinAt_reflect (hd (-t) (by linarith))
    rw [hI] at this
    convert this using 1
    simp [add_comm]
  · rintro ⟨hb, hd⟩
    refine ⟨fun t ht => by simpa using hb (-t) (by linarith), fun t ht => ?_⟩
    have := hasDerivWithinAt_reflect (hd (-t) (by linarith))
    rw [hJ] at this
    simp only [neg_neg] at this
    convert this using 1
    simp [add_comm]

namespace ExpDichotomy

/-- The exponential dichotomy of `−S`: the stable and unstable halves exchanged. -/
noncomputable def reverse (D : ExpDichotomy S) : ExpDichotomy (-S) where
  Ps := D.Pu
  Pu := D.Ps
  sum := by rw [add_comm]; exact D.sum
  su := D.us
  us := D.su
  cs := D.cu.neg_left
  cu := D.cs.neg_left
  K := D.K
  α := D.α
  hK := D.hK
  hα := D.hα
  bs := fun t ht => by rw [smul_neg, ← neg_smul]; exact D.bu t ht
  bu := fun t ht => by rw [smul_neg, neg_smul, neg_neg]; exact D.bs t ht

end ExpDichotomy

/-- **The local stable manifold is a Lipschitz graph tangent to the stable subspace.** For `ẋ = S x + N(x)`, with an
exponential dichotomy of `S` and `N` `C¹` with `N(0) = 0`, `DN(0) = 0`, there are radii `r, ρ > 0` and a map `h` with
`h(0) = 0`, `Dh(0) = 0`, Lipschitz, with values in the unstable subspace and depending only on the stable part, such
that a point `x` with `‖P_s x‖ < ρ` has a forward orbit staying in the ball of radius `r` if and only if
`x = P_s x + h(P_s x)`. -/
theorem exists_local_stable_graph (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) :
    ∃ r > 0, ∃ ρ > 0, ∃ h : E → E, h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] E) 0 ∧
      (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Ps (h ξ) = 0) ∧ (∀ ξ, h (D.Ps ξ) = h ξ) ∧
      ∀ x, ‖D.Ps x‖ < ρ → ((∃ γ : ℝ → E, γ 0 = x ∧ IsForwardOrbitIn S N r γ) ↔ x = D.Ps x + h (D.Ps x)) := by
  have hN' : ContDiff ℝ 1 fun x => -N x := hN.neg
  have hD' : fderiv ℝ (fun x => -N x) 0 = 0 := by
    rw [show (fun x => -N x) = -N from rfl, fderiv_neg, hD, neg_zero]
  obtain ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff⟩ :=
    exists_local_unstable_graph D.reverse hN' (by simp [hN0]) hD'
  refine ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, fun x hx => ?_⟩
  change _ ↔ x = D.reverse.Pu x + h (D.reverse.Pu x)
  rw [← hiff x hx]
  constructor
  · rintro ⟨γ, hγ0, hγ⟩
    exact ⟨fun t => γ (-t), by simpa using hγ0, isForwardOrbitIn_iff.mp hγ⟩
  · rintro ⟨γ, hγ0, hγ⟩
    refine ⟨fun t => γ (-t), by simpa using hγ0, isForwardOrbitIn_iff.mpr ?_⟩
    simpa using hγ

end Lightlike.ODE
