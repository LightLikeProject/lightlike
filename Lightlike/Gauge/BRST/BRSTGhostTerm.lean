import Lightlike.Gauge.BRST.BRSTSquare

/-!
# The ghost term of the BRST differential is needed

`su(2)` is `ℝ³` with the cross product (`SU2`), with the basis `e_1, e_2, e_3` and `[e_i, e_j] = ε_{ijk} e_k`
(`su2Basis`; in Lean the indices are `0, 1, 2`).

`D'` (`brstDNoGhost`) is the BRST differential `D = (-1)^c δ_K + δ_1` without the ghost term
`-Σ_i Σ_{j<k} f_{jk}^i c^j c^k ι_i` of `δ_1`, the term that gives `δ_1 c^i = -½ f_{jk}^i c^j c^k` (FO-K (3.8)):
`D' = (-1)^c δ_K + Σ_i c^i ρ'_i`. For the antighost `e_1 ∈ K^{0,1}` (`antighostOne 0`), the coefficient of
`c^1 c^2 ⊗ e_2` in `D'²(e_1)` is `1`, for every Poisson algebra `A` and every `μ` (`brst_ghost_term_needed`): the Koszul
terms cancel or vanish in this component, and what is left is `Σ c^j c^i ad(e_j) ad(e_i) e_1 = ½ Σ c^j c^i ad([e_j, e_i]) e_1`,
which is not zero since `su(2)` is not abelian. This includes the action of `su(2)` on `ℝ³` with its Lie–Poisson bracket
and `μ(e_i) = x_i`. On the model `A = ℝ`, `{·,·} = 0`, `μ = 0`, which satisfies the hypotheses of `brstD_brstD`,
`D² = 0` and `D'² ≠ 0` (`brst_ghost_term_needed_model`).

Source: J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (1991), p. 15 (D² = 0
"is possible only in the case of a group action"; `δ_1² ≠ 0` in general) and (3.8), (3.10).
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset

/-- `su(2) ≅ so(3)`: `ℝ³` with the cross product. -/
def SU2 : Type := Fin 3 → ℝ

instance : AddCommGroup SU2 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

instance : Module ℝ SU2 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

instance : LieRing SU2 := Cross.lieRing

instance : LieAlgebra ℝ SU2 :=
  { (inferInstance : Module ℝ SU2) with lie_smul := fun t x y => (crossProduct (R := ℝ) x).map_smul t y }

/-- The basis `e_1, e_2, e_3` of `su(2)`, `[e_i, e_j] = ε_{ijk} e_k`. -/
def su2Basis : Module.Basis (Fin 3) ℝ SU2 := Pi.basisFun ℝ (Fin 3)

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {A : Type*} [CommRing A] [Algebra R A]

/-- **The BRST differential without the ghost term**: `D' = (-1)^c δ_K + Σ_i c^i ρ'_i`, i.e. `D` without
`-Σ_i Σ_{j<k} f_{jk}^i c^j c^k ι_i`. -/
def brstDNoGhost (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)
    (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n)) : Finset (Fin n) → A :=
  (-1 : ℤ) ^ T.card • brstKoszul b μ ω T + ∑ i, ghostWedge i (fun S => brstAction b br μ i (ω S)) T

/-- The antighost `e_i ∈ K^{0,1}`. -/
def antighostOne (i : Fin n) : Finset (Fin n) → Finset (Fin n) → A := fun T S => if T = ∅ ∧ S = {i} then 1 else 0

/-- **Dropping the ghost term breaks `D² = 0`**: for `su(2)`, every Poisson algebra `A` (only the Leibniz rule is used)
and every `μ`, the coefficient of `c^1 c^2 ⊗ e_2` in `D'²(e_1)` is `1`. -/
theorem brst_ghost_term_needed {A : Type*} [CommRing A] [Algebra ℝ A] (br : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (μ : SU2 →ₗ[ℝ] A) :
    brstDNoGhost su2Basis br μ (brstDNoGhost su2Basis br μ (antighostOne 0)) {0, 1} {1} = 1 := by
  sorry

/-- **The model**: for `su(2)` with `A = ℝ`, `{·,·} = 0`, `μ = 0` (the hypotheses of `brstD_brstD` hold), `D² = 0`
and `D'² ≠ 0`. -/
theorem brst_ghost_term_needed_model :
    (∀ ω : Finset (Fin 3) → Finset (Fin 3) → ℝ,
      brstD su2Basis (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 0 (brstD su2Basis 0 0 ω) = 0) ∧
    brstDNoGhost su2Basis (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 0 (brstDNoGhost su2Basis 0 0 (antighostOne 0)) ≠ 0 := by
  sorry

end Lightlike.Gauge.BRST

end
