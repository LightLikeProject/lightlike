import Lightlike.Gauge.KernelSpan
import Lightlike.Gauge.ConstraintsAPI

/-!
# Constraint counting at a point: the reduced phase space has dimension `2n − 2m + r`

On Physlib's finite-dimensional flat phase space `X × X` (`dim X = n`), take `m` constraints `φ_b` whose gradients
are linearly independent at a point, and let `r` be the rank there of the matrix `C_{ab} = {φ_a, φ_b}` of their
Poisson brackets (the number of second-class constraints). At the point:

* the tangent space `T` of the constraint surface (the common kernel of the `dφ_b`, `tangentSub`) has dimension
  `2n − m` (`finrank_tangentSub`);
* the radical of the symplectic form on `T`, `T ∩ T^Ω`, is `T ∩ K` with `K` the span of the Hamiltonian fields
  (`tangentSub_orthogonal`), and has dimension `m − r` (`finrank_radical`): it is the image of the kernel of `C`;
* hence the **reduced tangent space** `T ⧸ (T ∩ T^Ω)`, the tangent space of the reduced phase space, has dimension
  `2n − 2m + r` (`finrank_reducedTangentSpace`), which is `reducedDim n m r` (`finrank_reducedTangentSpace_eq_reducedDim`).

Each first-class constraint (`m − r` of them) removes two dimensions and each second-class one (`r`) removes one.
Pointwise linear algebra; the reduced phase space as a manifold is not built here.
-/

open InnerProductSpace Module Matrix
open ClassicalMechanics

namespace Lightlike.Gauge

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  {m : ℕ}

/-- **The radical of the form on the tangent space of the constraint surface**, as a subspace of it:
the vectors of `T` that are `Ω`-orthogonal to all of `T`. -/
noncomputable def tangentRadical (φ : Fin m → X → X → ℝ) (p q : X) : Submodule ℝ (tangentSub φ p q) :=
  ((gradForm : LinearMap.BilinForm ℝ (X × X)).orthogonal (tangentSub φ p q)).comap (tangentSub φ p q).subtype

/-- **The tangent space of the reduced phase space** at a point: `T ⧸ (T ∩ T^Ω)`. -/
abbrev ReducedTangentSpace (φ : Fin m → X → X → ℝ) (p q : X) :=
  (tangentSub φ p q) ⧸ tangentRadical φ p q

/-- The quarter turn `(a, b) ↦ (-b, a)`, which sends the gradient of an observable to its Hamiltonian field. -/
noncomputable def quarterTurn : (X × X) →ₗ[ℝ] (X × X) :=
  (-(LinearMap.snd ℝ X X)).prod (LinearMap.fst ℝ X X)

lemma hamField_eq_quarterTurn (g : X → X → ℝ) (p q : X) : hamField g p q = quarterTurn (phaseGrad g p q) := rfl

lemma quarterTurn_injective : Function.Injective (quarterTurn : (X × X) →ₗ[ℝ] (X × X)) := by
  intro u v h
  have h1 : -u.2 = -v.2 := congrArg Prod.fst h
  have h2 : u.1 = v.1 := congrArg Prod.snd h
  exact Prod.ext h2 (neg_inj.mp h1)

variable (φ : Fin m → X → X → ℝ) (p q : X)

/-- Independent gradients give independent Hamiltonian fields. -/
lemma linearIndependent_hamField (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q) :
    LinearIndependent ℝ fun a => hamField (φ a) p q := by
  simp only [hamField_eq_quarterTurn]
  exact hind.map' _ (LinearMap.ker_eq_bot.mpr quarterTurn_injective)

/-- The span of the Hamiltonian fields has dimension `m`. -/
lemma finrank_hamSpan (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q) :
    finrank ℝ (hamSpan φ p q) = m := by
  rw [hamSpan, finrank_span_eq_card (linearIndependent_hamField φ p q hind), Fintype.card_fin]

/-- **The tangent space of the constraint surface has dimension `2n − m`.** -/
theorem finrank_tangentSub (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q) :
    finrank ℝ (tangentSub φ p q) + m = 2 * finrank ℝ X := by
  have hσ := isSymplecticForm_gradForm (X := X)
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal (B := (gradForm : LinearMap.BilinForm ℝ (X × X))) hσ.alt.isRefl (hamSpan φ p q)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hσ.nondeg, inf_bot_eq, finrank_bot, add_zero,
    finrank_hamSpan φ p q hind, Module.finrank_prod, ← two_mul] at h
  rw [tangentSub]
  omega

/-- The `Ω`-orthogonal of the tangent space is the span `K` of the Hamiltonian fields. -/
theorem tangentSub_orthogonal : (gradForm : LinearMap.BilinForm ℝ (X × X)).orthogonal (tangentSub φ p q) = hamSpan φ p q := by
  have hσ := isSymplecticForm_gradForm (X := X)
  exact LinearMap.BilinForm.orthogonal_orthogonal hσ.nondeg hσ.alt.isRefl _

/-- The combination `c ↦ Σ_a c_a X_{φ_a}` of the Hamiltonian fields. -/
noncomputable def hamComb : (Fin m → ℝ) →ₗ[ℝ] (X × X) :=
  Fintype.linearCombination ℝ fun a => hamField (φ a) p q

/-- **A combination of the Hamiltonian fields is tangent iff its coefficients are in the kernel of `C`.** -/
lemma hamComb_mem_tangentSub_iff (c : Fin m → ℝ) :
    hamComb φ p q c ∈ tangentSub φ p q ↔ bracketMatrix φ p q *ᵥ c = 0 := by
  rw [mem_tangentSub_iff]
  constructor
  · intro h
    funext b
    have hb := h b
    simp only [hamComb, Fintype.linearCombination_apply, pairing, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, inner_sum, inner_smul_right, ← Finset.sum_add_distrib, ← mul_add] at hb
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, bracketMatrix]
    rw [← hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairing_hamField, mul_comm]
    rfl
  · intro h b
    have hb := congrFun h b
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, bracketMatrix] at hb
    simp only [hamComb, Fintype.linearCombination_apply, pairing, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, inner_sum, inner_smul_right, ← Finset.sum_add_distrib, ← mul_add]
    rw [← hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairing_hamField, mul_comm]
    rfl

/-- `T ∩ K` is the image of the kernel of `C` under the combination of the Hamiltonian fields. -/
lemma tangentSub_inf_hamSpan :
    tangentSub φ p q ⊓ hamSpan φ p q = (LinearMap.ker (bracketMatrix φ p q).mulVecLin).map (hamComb φ p q) := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨hT, hK⟩
    have hK' : v ∈ LinearMap.range (hamComb φ p q) := by
      rw [hamComb, Fintype.range_linearCombination]; exact hK
    obtain ⟨c, rfl⟩ := hK'
    exact ⟨c, (hamComb_mem_tangentSub_iff φ p q c).mp hT, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(hamComb_mem_tangentSub_iff φ p q c).mpr hc, ?_⟩
    rw [hamSpan, ← Fintype.range_linearCombination]
    exact ⟨c, rfl⟩

/-- **The radical has dimension `m − r`**, `r` the rank of the bracket matrix. -/
theorem finrank_radical (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q) :
    finrank ℝ (tangentRadical φ p q) + (bracketMatrix φ p q).rank = m := by
  have h1 : finrank ℝ (tangentRadical φ p q) =
      finrank ℝ (tangentSub φ p q ⊓ hamSpan φ p q : Submodule ℝ (X × X)) := by
    rw [← Submodule.finrank_map_subtype_eq, tangentRadical, Submodule.map_comap_subtype,
      tangentSub_orthogonal]
  have hinj : Function.Injective (hamComb φ p q) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp (linearIndependent_hamField φ p q hind)
  have h2 : finrank ℝ ((LinearMap.ker (bracketMatrix φ p q).mulVecLin).map (hamComb φ p q)) =
      finrank ℝ (LinearMap.ker (bracketMatrix φ p q).mulVecLin) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm
  have h3 := LinearMap.finrank_range_add_finrank_ker (bracketMatrix φ p q).mulVecLin
  rw [Module.finrank_fin_fun] at h3
  rw [h1, tangentSub_inf_hamSpan, h2, Matrix.rank]
  omega

/-- **Constraint counting**: with `m` independent constraints whose bracket matrix has rank `r` at the point, the
tangent space of the reduced phase space has dimension `2n − 2m + r`, `n = dim X`. -/
theorem finrank_reducedTangentSpace (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q) :
    (finrank ℝ (ReducedTangentSpace φ p q) : ℤ) =
      2 * finrank ℝ X - 2 * m + (bracketMatrix φ p q).rank := by
  show (finrank ℝ (tangentSub φ p q ⧸ tangentRadical φ p q) : ℤ) = _
  have hq := Submodule.finrank_quotient_add_finrank (tangentRadical φ p q)
  have hT := finrank_tangentSub φ p q hind
  have hR := finrank_radical φ p q hind
  omega

/-- The count in the natural numbers, `reducedDim n m r = 2n − 2m + r`, when `m ≤ n`. -/
theorem finrank_reducedTangentSpace_eq_reducedDim (hind : LinearIndependent ℝ fun a => phaseGrad (φ a) p q)
    (hm : m ≤ finrank ℝ X) :
    finrank ℝ (ReducedTangentSpace φ p q) = reducedDim (finrank ℝ X) m (bracketMatrix φ p q).rank := by
  have h := finrank_reducedTangentSpace φ p q hind
  unfold reducedDim
  omega

end Lightlike.Gauge
