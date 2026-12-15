import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms
import Lightlike.Asymptotics.EPRL.EprlHighLeg

open Matrix Finset
open scoped Matrix Kronecker

namespace Lightlike.Asymptotics.EPRL

open Lightlike.Spin4 Lightlike.SU2 Lightlike.SpinFoam Lightlike.Recoupling

/-- The spin matrices commute with entrywise complex conjugation (the embedding `emb` is real). -/
theorem spinMat_map_star (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMat n (g.map star) = (spinMat n g).map star := by
  ext i j
  simp only [spinMat, mul_apply, conjTranspose_apply, map_apply, kron_apply, star_sum, star_mul',
    star_prod, star_star, emb_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    split_ifs <;> simp [star_nrm]
  · split_ifs <;> simp [star_nrm]

/-- The complex conjugate of a coherent state is the coherent state of the conjugate matrix. -/
theorem star_cohState (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    star (cohState n g) = cohState n (g.map star) := by
  funext a
  simp only [cohState, Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', spinMat_map_star,
    map_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0 <;> simp [hb]

/-- A spin matrix sends a coherent state to the coherent state of the product. -/
theorem spinMat_mulVec_cohState (n : ℕ) (a g : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMat n a *ᵥ cohState n g = cohState n (a * g) := by
  rw [cohState, cohState, mulVec_mulVec, spinMat_mul]

/-- A Spin(4) matrix sends a Spin(4) coherent state to the coherent state of the products, as a
function of the two matrices. -/
theorem spin4Mat_mulVec_cohState4 (n m : ℕ) (a b : Matrix (Fin 2) (Fin 2) ℂ) (h : Spin4) :
    (spinMat n a ⊗ₖ spinMat m b) *ᵥ cohState4 n m h =
      fun p => cohState n (a * h.1) p.1 * cohState m (b * h.2) p.2 := by
  have : cohState4 n m h = fun p => cohState n h.1 p.1 * cohState m h.2 p.2 := rfl
  rw [this, kronecker_mulVec_prod, spinMat_mulVec_cohState, spinMat_mulVec_cohState]

/-- **The incoming side of an edge through a coherent state is a leg amplitude**:
`⟨h| G Y |k, g⟩ = (⟨n, G₊ᴴ h₊| ⊗ ⟨m, G₋ᴴ h₋|) Y |k, g⟩`. -/
theorem star_cohState4_dot_in (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    star (cohState4 n m h) ⬝ᵥ (spin4Mat n m G *ᵥ (eprlMapLow n m *ᵥ cohState (n - m) g)) =
      legAmp n m ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1) ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2) g := by
  have key : star (cohState4 n m h) ᵥ* spin4Mat n m G =
      star ((spin4Mat n m G)ᴴ *ᵥ cohState4 n m h) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_mulVec, key, spin4Mat, conjTranspose_kronecker, spinMat_conjTranspose,
    spinMat_conjTranspose, spin4Mat_mulVec_cohState4]
  simp only [legAmp, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]

/-- **The outgoing side of an edge through a coherent state is a leg amplitude of conjugate matrices**:
the bilinear pairing of the outgoing leg vector with `|h⟩` is the leg amplitude at the entrywise
conjugates of `wᴴ G₊ᴴ h₊` and `wᴴ G₋ᴴ h₋`. -/
theorem dot_cohState4_out (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (((eprlMapLow n m *ᵥ cohState (n - m) g) ᵥ* ((Wm n)ᴴ ⊗ₖ (Wm m)ᴴ)) ᵥ* (spin4Mat n m G)ᴴ) ⬝ᵥ
        cohState4 n m h =
      legAmp n m ((wMᴴ * ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1)).map star)
        ((wMᴴ * ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2)).map star) g := by
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, spin4Mat, conjTranspose_kronecker,
    spinMat_conjTranspose, spinMat_conjTranspose, spin4Mat_mulVec_cohState4, Wm, Wm,
    spinMat_conjTranspose, spinMat_conjTranspose, kronecker_mulVec_prod, spinMat_mulVec_cohState,
    spinMat_mulVec_cohState]
  simp only [legAmp, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← star_cohState, ← star_cohState]
  simp only [Pi.star_apply, star_star]
  ring

end Lightlike.Asymptotics.EPRL
