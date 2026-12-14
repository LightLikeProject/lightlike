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

instance : LieRing SU2 := Cross.lieRing

instance : LieAlgebra ℝ SU2 where
  toModule := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
  lie_smul t x y := (crossProduct (R := ℝ) x).map_smul t y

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

theorem ghostSign_empty (i : Fin n) : ghostSign ∅ i = 1 := by simp [ghostSign]

/-- `ρ'_i ν` on a single antighost: `(ρ'_i ν)_{k} = Σ_j f_{ij}^k ν_{j} + {φ_i, ν_{k}}`. -/
theorem brstAction_single (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A) (i k : Fin n)
    (ν : Finset (Fin n) → A) :
    brstAction b br μ i ν {k} = ∑ j, structConst b i j k • ν {j} + br (μ (b i)) (ν {k}) := by
  simp only [brstAction, antiWedge, antiIota, ghostWedge, ghostIota, mem_singleton]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [smul_ite, ghostSign_empty]

theorem antighostOne_of_ne (i : Fin n) {T : Finset (Fin n)} (hT : T ≠ ∅) :
    (antighostOne i T : Finset (Fin n) → A) = 0 := by
  funext S; simp [antighostOne, hT]

theorem brstAction_zero (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A) (i : Fin n) :
    brstAction b br μ i 0 = 0 := by
  funext S; simp [brstAction, antiWedge, antiIota, ghostWedge, ghostIota]

theorem structConst_su2 (i j k : Fin 3) :
    structConst su2Basis i j k = crossProduct (Pi.single i (1 : ℝ)) (Pi.single j 1) k := by
  unfold structConst su2Basis
  erw [Pi.basisFun_repr, Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

/-- **Dropping the ghost term breaks `D² = 0`**: for `su(2)`, every Poisson algebra `A` (only the Leibniz rule is used)
and every `μ`, the coefficient of `c^1 c^2 ⊗ e_2` in `D'²(e_1)` is `1`. -/
theorem brst_ghost_term_needed {A : Type*} [CommRing A] [Algebra ℝ A] (br : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (μ : SU2 →ₗ[ℝ] A) :
    brstDNoGhost su2Basis br μ (brstDNoGhost su2Basis br μ (antighostOne 0)) {0, 1} {1} = 1 := by
  have hone : ∀ f : A, br f 1 = 0 := fun f => by
    have h := hleib f 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.1 h |>.symm ▸ rfl
  set ψ := brstDNoGhost su2Basis br μ (antighostOne 0)
  have hψ1 : ∀ j k : Fin 3, ψ {j} {k} = structConst su2Basis j 0 k • (1 : A) := by
    intro j k
    have hK : brstKoszul su2Basis μ (antighostOne 0) {j} = 0 := by
      funext S; simp [brstKoszul, antighostOne]
    simp only [ψ, brstDNoGhost, hK, smul_zero, Pi.add_apply, Pi.zero_apply, zero_add]
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [ghostWedge, hi]) (by simp)]
    simp only [ghostWedge, mem_singleton, ↓reduceIte, erase_singleton, ghostSign_empty, one_smul]
    rw [brstAction_single]
    have h0 : ∀ j' : Fin 3, (antighostOne 0 ∅ {j'} : A) = if j' = 0 then 1 else 0 := by
      intro j'; simp [antighostOne]
    simp only [h0, smul_ite, smul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    split_ifs <;> simp [hone]
  have hψ2 : ψ {0, 1} = 0 := by
    funext S
    have hK : brstKoszul su2Basis μ (antighostOne 0) {0, 1} = 0 := by
      funext S; simp [brstKoszul, antighostOne]
    simp only [ψ, brstDNoGhost, hK, smul_zero, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ghostWedge]
    split_ifs with hi
    · rw [antighostOne_of_ne 0 (by fin_cases i <;> decide), brstAction_zero]; simp
    · rfl
  have hK2 : brstKoszul su2Basis μ ψ {0, 1} {1} = 0 := by simp [brstKoszul, hψ2]
  simp only [brstDNoGhost, Pi.add_apply, Fin.sum_univ_three]
  simp only [ghostWedge, show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide,
    show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide, show (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) by decide,
    ↓reduceIte, show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, Pi.smul_apply]
  rw [brstAction_single, brstAction_single]
  simp only [hψ1, map_smul, hone, smul_zero, add_zero, Fin.sum_univ_three, smul_smul, ← add_smul]
  simp [ghostSign, structConst_su2, cross_apply]
  exact hK2

/-- **The model**: for `su(2)` with `A = ℝ`, `{·,·} = 0`, `μ = 0` (the hypotheses of `brstD_brstD` hold), `D² = 0`
and `D'² ≠ 0`. -/
theorem brst_ghost_term_needed_model :
    (∀ ω : Finset (Fin 3) → Finset (Fin 3) → ℝ,
      brstD su2Basis (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 0 (brstD su2Basis 0 0 ω) = 0) ∧
    brstDNoGhost su2Basis (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 0 (brstDNoGhost su2Basis 0 0 (antighostOne 0)) ≠ 0 := by
  refine ⟨fun ω => brstD_brstD su2Basis 0 (by simp) (by simp) 0 (by simp) ω, fun h => ?_⟩
  have h1 := brst_ghost_term_needed (A := ℝ) 0 (by simp) 0
  rw [h] at h1
  simp at h1

end Lightlike.Gauge.BRST

end
