import Lightlike.Lorentz.SL2RPlancherel.NoInvariantFormKType
import Lightlike.OperatorAlgebras.Spectral.Stone.Basic

/-!
# No unitary representation has these `K`-finite vectors, for `|τ| ≥ 1`

For the model `|cx+d|^{-τ-1}` of `SL(2,ℝ)` the derived operators `E, F, H` act on the `K`-finite
span `kFin τ` (`NoInvariantFormKType.lean`). A *unitary realization* of this `(𝔤, K)`-module is a
complex Hilbert space `𝓗` with three one-parameter unitary groups (for `E`, `F`, `H`) and an
injective linear map `ι : kFin τ → 𝓗` into the domains of their Stone generators `A_E, A_F, A_H`
with `ι (X u) = i A_X (ι u)`. This is what a unitary representation of `SL(2,ℝ)` on `𝓗` whose
`K`-finite vectors contain `ι (kFin τ)` provides, with `U_X(t) = U(exp tX)` (Harish-Chandra).

**Theorem (`no_unitaryRealization`).** For `|τ| ≥ 1` there is no unitary realization.

Proof. The Stone generators are symmetric (`isSymmetric_generator`), so `B(u, w) = ⟨ι u, ι w⟩` is
a positive definite form on `kFin τ` with `E, F, H` skew:
`B(X u, w) + B(u, X w) = -i⟨A ι u, ι w⟩ + i⟨ι u, A ι w⟩ = 0`. This contradicts
`no_invariant_form_kFinite` (`|τ| > 1`), `no_invariant_form_kFinite_one` (`τ = 1`) and
`no_invariant_form_kFinite_neg_one` (`τ = -1`).

Only the three one-parameter groups are assumed, not a representation of the whole group, and
no continuity; so the statement covers every unitary representation of `SL(2,ℝ)`. Milestone HA3.
-/

open Complex
open scoped InnerProductSpace
open Lightlike.OperatorAlgebras.Spectral.Stone Lightlike.OperatorAlgebras.Spectral Lightlike.Lorentz.SL2R

namespace Lightlike.Lorentz.SL2RPlancherel

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **A unitary realization of the `K`-finite vectors**: one-parameter unitary groups `U_E, U_F, U_H`
on a complex Hilbert space and an injective linear map `ι : kFin τ → 𝓗` into the domains of their
Stone generators with `ι (X u) = i A_X (ι u)` for `X = E, F, H`. -/
structure UnitaryRealization (τ : ℝ) (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] where
  /-- The one-parameter group of `E`. -/
  UE : ℝ → (𝓗 ≃ₗᵢ[ℂ] 𝓗)
  /-- The one-parameter group of `F`. -/
  UF : ℝ → (𝓗 ≃ₗᵢ[ℂ] 𝓗)
  /-- The one-parameter group of `H`. -/
  UH : ℝ → (𝓗 ≃ₗᵢ[ℂ] 𝓗)
  /-- `U_E` is a one-parameter unitary group. -/
  hE : IsOneParameterUnitaryGroup UE
  /-- `U_F` is a one-parameter unitary group. -/
  hF : IsOneParameterUnitaryGroup UF
  /-- `U_H` is a one-parameter unitary group. -/
  hH : IsOneParameterUnitaryGroup UH
  /-- The embedding of the `K`-finite vectors. -/
  ι : kFin τ →ₗ[ℂ] 𝓗
  /-- The embedding is injective. -/
  inj : Function.Injective ι
  /-- The image lies in the domain of the generator of `U_E`. -/
  memE : ∀ u, ι u ∈ (generator UE).domain
  /-- The image lies in the domain of the generator of `U_F`. -/
  memF : ∀ u, ι u ∈ (generator UF).domain
  /-- The image lies in the domain of the generator of `U_H`. -/
  memH : ∀ u, ι u ∈ (generator UH).domain
  /-- `ι (E u) = i A_E (ι u)`. -/
  apply_E : ∀ u, ι (kE τ u) = I • generator UE ⟨ι u, memE u⟩
  /-- `ι (F u) = i A_F (ι u)`. -/
  apply_F : ∀ u, ι (kF τ u) = I • generator UF ⟨ι u, memF u⟩
  /-- `ι (H u) = i A_H (ι u)`. -/
  apply_H : ∀ u, ι (kH τ u) = I • generator UH ⟨ι u, memH u⟩

namespace UnitaryRealization

variable {τ : ℝ} (R : UnitaryRealization τ 𝓗)

/-- The form `B(u, w) = ⟨ι u, ι w⟩` on the `K`-finite vectors. -/
noncomputable def form : kFin τ →ₛₗ[starRingEnd ℂ] kFin τ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u w => ⟪R.ι u, R.ι w⟫_ℂ)
    (fun u u' w => by simp) (fun c u w => by simp [mul_comm])
    (fun u w w' => by simp) (fun c u w => by simp)

lemma form_apply (u w : kFin τ) : R.form u w = ⟪R.ι u, R.ι w⟫_ℂ := rfl

/-- If `ι (X u) = i A (ι u)` with `A` the generator of a one-parameter unitary group, `X` is skew
for the form. -/
lemma skew_of_generator {U : ℝ → (𝓗 ≃ₗᵢ[ℂ] 𝓗)} (hU : IsOneParameterUnitaryGroup U)
    (X : kFin τ →ₗ[ℂ] kFin τ) (mem : ∀ u, R.ι u ∈ (generator U).domain)
    (hX : ∀ u, R.ι (X u) = I • generator U ⟨R.ι u, mem u⟩) (u w : kFin τ) :
    R.form (X u) w + R.form u (X w) = 0 := by
  rw [form_apply, form_apply, hX, hX, inner_smul_left, inner_smul_right,
    isSymmetric_generator hU ⟨R.ι u, mem u⟩ ⟨R.ι w, mem w⟩]
  simp

/-- `E` is skew for the form. -/
lemma skew_E (u w : kFin τ) : R.form (kE τ u) w + R.form u (kE τ w) = 0 :=
  R.skew_of_generator R.hE _ R.memE R.apply_E u w

/-- `F` is skew for the form. -/
lemma skew_F (u w : kFin τ) : R.form (kF τ u) w + R.form u (kF τ w) = 0 :=
  R.skew_of_generator R.hF _ R.memF R.apply_F u w

/-- `H` is skew for the form. -/
lemma skew_H (u w : kFin τ) : R.form (kH τ u) w + R.form u (kH τ w) = 0 :=
  R.skew_of_generator R.hH _ R.memH R.apply_H u w

/-- The form is positive definite. -/
lemma form_pos (u : kFin τ) (hu : u ≠ 0) : 0 < (R.form u u).re := by
  have h : R.ι u ≠ 0 := fun h => hu (R.inj (h.trans (map_zero R.ι).symm))
  have hn : 0 < ‖R.ι u‖ := norm_pos_iff.2 h
  have h2 : RCLike.re ⟪R.ι u, R.ι u⟫_ℂ = ‖R.ι u‖ ^ 2 := inner_self_eq_norm_sq (R.ι u)
  rw [form_apply, ← RCLike.re_to_complex, h2]
  exact pow_pos hn 2

end UnitaryRealization

/-- **No unitary realization for `|τ| > 1`**: the `K`-finite vectors of the model `|cx+d|^{-τ-1}`
do not embed, compatibly with `E, F, H`, into the generator domains of unitary one-parameter
groups. -/
theorem no_unitaryRealization_of_one_lt (τ : ℝ) (hτ : 1 < |τ|) (R : UnitaryRealization τ 𝓗) :
    False :=
  no_invariant_form_kFinite τ hτ R.form R.skew_E R.skew_F R.skew_H R.form_pos

/-- **No unitary realization for `τ = 1`.** -/
theorem no_unitaryRealization_one (R : UnitaryRealization 1 𝓗) : False :=
  no_invariant_form_kFinite_one rfl R.form R.skew_E R.skew_F R.skew_H R.form_pos

/-- **No unitary realization for `τ = -1`.** -/
theorem no_unitaryRealization_neg_one (R : UnitaryRealization (-1) 𝓗) : False :=
  no_invariant_form_kFinite_neg_one R.form R.skew_E R.skew_F R.skew_H R.form_pos

/-- **No unitary realization for `|τ| ≥ 1`**: for every real `τ` with `|τ| ≥ 1` the `K`-finite
vectors of the model `|cx+d|^{-τ-1}` are not the `K`-finite vectors of a unitary representation
(no injective map into the generator domains of unitary one-parameter groups intertwining
`E, F, H` with `i A_E, i A_F, i A_H`). -/
theorem no_unitaryRealization (τ : ℝ) (hτ : 1 ≤ |τ|) (R : UnitaryRealization τ 𝓗) : False := by
  rcases hτ.lt_or_eq with h | h
  · exact no_unitaryRealization_of_one_lt τ h R
  · rcases abs_eq (zero_le_one) |>.1 h.symm with h1 | h1
    · subst h1; exact no_unitaryRealization_one R
    · subst h1; exact no_unitaryRealization_neg_one R

/-! ## The operators are the derivatives of the model action -/

/-- **`E` is the derivative of the model action** along `upper t = [[1, t], [0, 1]]`: for every smooth
`f` and `x`, `t ↦ (act ε (iτ) (upper t) f)(x)` has derivative `(E f)(x)` at `0`. -/
theorem hasDerivAt_act_upper_opE (ε : ℤ) (τ : ℝ) (f : smoothFns) (x : ℝ) :
    HasDerivAt (fun t => act ε (I * τ) (upper t) (f : ℝ → ℂ) x) ((opE τ f : ℝ → ℂ) x) 0 := by
  have hd := ((contDiff_infty_iff_deriv.1 f.2).1) x
  have h := hasDerivAt_act_curve ε (I * τ) upper hd (by rw [den_upper]; ring) (by rw [mob_upper]; simp)
    (hasDerivAt_den_upper x) (hasDerivAt_mob_upper x)
  rw [opE_eq ε τ f, derivAlong, h.deriv]
  exact h

/-- **`F` is the derivative of the model action** along `lower t = [[1, 0], [t, 1]]`. -/
theorem hasDerivAt_act_lower_opF (ε : ℤ) (τ : ℝ) (f : smoothFns) (x : ℝ) :
    HasDerivAt (fun t => act ε (I * τ) (lower t) (f : ℝ → ℂ) x) ((opF f : ℝ → ℂ) x) 0 := by
  have hd := ((contDiff_infty_iff_deriv.1 f.2).1) x
  have h := hasDerivAt_act_curve ε (I * τ) lower hd (den_lower 0 x) (by rw [mob_lower, add_zero])
    (hasDerivAt_den_lower x) (hasDerivAt_mob_lower x)
  rw [opF_eq ε τ f, derivAlong, h.deriv]
  exact h

/-- **`H` is the derivative of the model action** along `expH t = diag(e^t, e^{-t})`. -/
theorem hasDerivAt_act_expH_opH (ε : ℤ) (τ : ℝ) (f : smoothFns) (x : ℝ) :
    HasDerivAt (fun t => act ε (I * τ) (expH t) (f : ℝ → ℂ) x) ((opH τ f : ℝ → ℂ) x) 0 := by
  have hd := ((contDiff_infty_iff_deriv.1 f.2).1) x
  have h := hasDerivAt_act_curve ε (I * τ) expH hd (by rw [den_expH]; simp) (by rw [mob_expH]; simp)
    (hasDerivAt_den_expH x) (hasDerivAt_mob_expH x)
  rw [opH_eq ε τ f, derivAlong, h.deriv]
  exact h

end Lightlike.Lorentz.SL2RPlancherel
