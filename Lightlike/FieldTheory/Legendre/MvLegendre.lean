import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The formal Legendre transform in several variables

For a formal power series `W(J)` in commuting indeterminates `J_1, …, J_n` and a **source map** `J(φ)`, a family of
series without constant term with `(∂_i W)(J(φ)) = φ_i` for every `i` (the compositional inverse of the gradient map
`J ↦ ∇W(J)`), the formal Legendre transform is `Γ(φ) = Σ_i J_i(φ) φ_i − W(J(φ))` (`mvLegendre`).

* `MvPowerSeries.pderiv_subst`: **the chain rule** `∂_k (f ∘ a) = Σ_j (∂_j f ∘ a) ∂_k a_j` for substitution of power
  series. It is first checked on polynomials, then extended by continuity in the product topology, where polynomials
  are dense.
* `pderiv_mvLegendre`: **`∂_k Γ = J_k`**, the Legendre duality.
* `hessian_mvLegendre`: **`Hess W(0) · Hess Γ(0) = 1`**: the 1PI two-point function is the inverse propagator.
* **Trust checks** in two variables: for `W = J₀² + J₀J₁ + J₁² = ½ JᵀAJ` with the non-diagonal `A = !![2, 1; 1, 2]`,
  `J = A⁻¹φ` is a source map (`isSourceMap_quadJ`) and `Γ = ½ φᵀA⁻¹φ` (`mvLegendre_quadW`); `J = φ` is not a source
  map, and for it `∂₀Γ ≠ J₀` (`not_isSourceMap_X`).

The existence and uniqueness of the source map (a formal inverse function theorem in several variables, for `W` without
linear term and with an invertible Hessian at `0`) are not proved here; the one-variable case is `legendreSource` in
`FormalLegendre.lean`.

## References

* B. Jackson, A. Kempf, A. Morales, *A robust test for quantum fields*, J. Phys. A 50 (2017) (the formal Legendre
  transform, Theorem 1).
-/

open MvPowerSeries

namespace MvPowerSeries

open WithPiTopology

variable {σ τ R : Type*} [CommRing R]

/-- **The chain rule for substitution**: `∂_k (f ∘ a) = Σ_j (∂_j f ∘ a) · ∂_k a_j`. -/
theorem pderiv_subst [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) (k : τ) :
    pderiv k (subst a f) = ∑ j, subst a (pderiv j f) * pderiv k (a j) := by
  classical
  let : UniformSpace R := ⊥
  -- the chain rule for polynomials
  have hpoly : ∀ p : MvPolynomial σ R, pderiv k (subst a (p : MvPowerSeries σ R)) =
      ∑ j, subst a (pderiv j (p : MvPowerSeries σ R)) * pderiv k (a j) := by
    intro p
    have h0 : subst a (0 : MvPowerSeries σ R) = 0 := by rw [← coe_substAlgHom ha, map_zero]
    induction p using MvPolynomial.induction_on with
    | C r => simp [pderiv_C, h0]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add ha, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : ∀ j, pderiv j (X i : MvPowerSeries σ R) = if i = j then 1 else 0 := fun j => by
        rw [pderiv_X, Pi.single_apply]
      have hs : ∀ j, subst a (pderiv j ((p : MvPowerSeries σ R) * X i)) =
          (if i = j then subst a (p : MvPowerSeries σ R) else 0) +
            a i * subst a (pderiv j (p : MvPowerSeries σ R)) := by
        intro j
        by_cases h : i = j <;>
          simp [h, Derivation.leibniz, hX, subst_add ha, subst_mul ha, subst_X ha]
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hp]
      simp only [hs, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, smul_eq_mul, Finset.mul_sum, mul_assoc]
  -- both sides are continuous in `f`, and polynomials are dense
  have hdσ : ∀ j : σ, Continuous (fun g : MvPowerSeries σ R => pderiv j g) := fun j =>
    continuous_pi fun n => by
      show Continuous fun g => coeff n (pderiv j g)
      simp only [coeff_pderiv]
      exact (continuous_of_discreteTopology (f := fun r : R => r * ((n j : R) + 1))).comp
        (continuous_coeff R _)
  have hdτ : Continuous (fun g : MvPowerSeries τ R => pderiv k g) :=
    continuous_pi fun n => by
      show Continuous fun g => coeff n (pderiv k g)
      simp only [coeff_pderiv]
      exact (continuous_of_discreteTopology (f := fun r : R => r * ((n k : R) + 1))).comp
        (continuous_coeff R _)
  have hL : Continuous (fun g : MvPowerSeries σ R => pderiv k (subst a g)) :=
    hdτ.comp (continuous_subst ha)
  have hR : Continuous (fun g : MvPowerSeries σ R => ∑ j, subst a (pderiv j g) * pderiv k (a j)) :=
    continuous_finsetSum _ fun j _ => ((continuous_subst ha).comp (hdσ j)).mul continuous_const
  exact congrFun ((denseRange_toMvPowerSeries).equalizer hL hR (funext hpoly)) f

end MvPowerSeries

namespace Lightlike.FieldTheory

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A **source map** for `W`: series `J_i(φ)` without constant term with `(∂_i W)(J(φ)) = φ_i`. -/
structure IsSourceMap (W : MvPowerSeries (Fin n) R) (J : Fin n → MvPowerSeries (Fin n) R) : Prop where
  constantCoeff : ∀ i, constantCoeff (J i) = 0
  spec : ∀ i, subst J (pderiv i W) = X i

/-- **The formal Legendre transform** `Γ(φ) = Σ_i J_i(φ) φ_i − W(J(φ))` for a source map `J`. -/
noncomputable def mvLegendre (W : MvPowerSeries (Fin n) R) (J : Fin n → MvPowerSeries (Fin n) R) :
    MvPowerSeries (Fin n) R :=
  ∑ i, J i * X i - subst J W

/-- **The Legendre duality** `∂_k Γ = J_k`. -/
theorem pderiv_mvLegendre {W : MvPowerSeries (Fin n) R} {J : Fin n → MvPowerSeries (Fin n) R}
    (hJ : IsSourceMap W J) (k : Fin n) : pderiv k (mvLegendre W J) = J k := by
  classical
  have ha : HasSubst J := hasSubst_of_constantCoeff_zero hJ.constantCoeff
  simp only [mvLegendre, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_subst ha, hJ.spec,
    pderiv_X, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one]
  rw [add_sub_assoc, sub_eq_zero.mpr, add_zero]
  rfl

/-- **The inverse propagator**: the Hessians at `0` satisfy `Hess W(0) · Hess Γ(0) = 1`, with
`Hess F(0)_{ij} = [∂_i ∂_j F](0)`. -/
theorem hessian_mvLegendre {W : MvPowerSeries (Fin n) R} {J : Fin n → MvPowerSeries (Fin n) R}
    (hJ : IsSourceMap W J) :
    (Matrix.of fun i j => constantCoeff (pderiv j (pderiv i W))) *
        (Matrix.of fun i j => constantCoeff (pderiv j (pderiv i (mvLegendre W J)))) = 1 := by
  classical
  have ha : HasSubst J := hasSubst_of_constantCoeff_zero hJ.constantCoeff
  -- substitution of series without constant term keeps the constant coefficient
  have hc : ∀ f : MvPowerSeries (Fin n) R, constantCoeff (subst J f) = constantCoeff f := by
    intro f
    have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
    conv_lhs => rw [e]
    rw [subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hJ.constantCoeff (by simp)]
    simp
  ext i k
  have key := congrArg (fun F => constantCoeff (pderiv k F)) (hJ.spec i)
  simp only [pderiv_subst ha, map_sum, map_mul, hc, pderiv_X] at key
  simp only [Matrix.mul_apply, Matrix.of_apply, pderiv_mvLegendre hJ, Matrix.one_apply]
  rw [key]
  by_cases h : i = k <;> simp [h]

/-! ### Trust checks in two variables -/

section Checks

/-- The quadratic `W = J₀² + J₀J₁ + J₁²` (`W = ½ JᵀAJ` with the non-diagonal `A = !![2, 1; 1, 2]`). -/
noncomputable def quadW : MvPowerSeries (Fin 2) ℚ := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2

/-- Its source map `J = A⁻¹ φ`, with `A⁻¹ = ⅓ !![2, -1; -1, 2]`. -/
noncomputable def quadJ : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
  ![C (1 / 3) * (2 * X 0 - X 1), C (1 / 3) * (2 * X 1 - X 0)]

lemma pderiv_quadW (i : Fin 2) : pderiv i quadW = X i + X i + X (1 - i) := by
  fin_cases i <;> simp [quadW, Derivation.leibniz, Derivation.leibniz_pow] <;> ring

lemma three_mul_C_third : (3 : MvPowerSeries (Fin 2) ℚ) * C (1 / 3) = 1 := by
  rw [← map_ofNat C 3, ← map_mul]; norm_num

lemma hasSubst_quadJ : HasSubst quadJ :=
  hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> simp [quadJ]

theorem isSourceMap_quadJ : IsSourceMap quadW quadJ where
  constantCoeff i := by fin_cases i <;> simp [quadJ]
  spec i := by
    have ha := hasSubst_quadJ
    have e : ∀ j, subst quadJ (pderiv j quadW) = quadJ j + quadJ j + quadJ (1 - j) := fun j => by
      rw [pderiv_quadW, subst_add ha, subst_add ha, subst_X ha, subst_X ha]
    have e0 : subst quadJ (pderiv 0 quadW) = X 0 := by
      rw [e]
      simp only [sub_zero, quadJ, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination X 0 * three_mul_C_third
    have e1 : subst quadJ (pderiv 1 quadW) = X 1 := by
      rw [e]
      simp only [sub_self, quadJ, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination X 1 * three_mul_C_third
    fin_cases i
    exacts [e0, e1]

/-- **Trust check**: the transform of `½ JᵀAJ` is `½ φᵀA⁻¹φ = ⅓ (φ₀² − φ₀φ₁ + φ₁²)`. -/
theorem mvLegendre_quadW :
    mvLegendre quadW quadJ = C (1 / 3) * (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2) := by
  have ha := hasSubst_quadJ
  simp only [mvLegendre, quadW, subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, Fin.sum_univ_two]
  simp only [quadJ, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-(C (1 / 3) * (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2))) * three_mul_C_third

/-- **Wrong-input control**: `J = φ` is not a source map of `quadW`, and for it `∂₀Γ ≠ J₀`: the hypothesis of
`pderiv_mvLegendre` is needed. -/
theorem not_isSourceMap_X : ¬ IsSourceMap quadW X ∧ pderiv 0 (mvLegendre quadW X) ≠ X 0 := by
  have hΓ : mvLegendre quadW X = -(X 0 * X 1) := by
    simp only [mvLegendre, subst_self, id, quadW, Fin.sum_univ_two]
    ring
  have hne : -(X 1 : MvPowerSeries (Fin 2) ℚ) ≠ X 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single 1 1)) h
    simp [coeff_X, Finsupp.single_eq_single_iff] at this
  have hd : pderiv 0 (-(X 0 * X 1) : MvPowerSeries (Fin 2) ℚ) = -X 1 := by
    simp [Derivation.leibniz]
  refine ⟨fun h => hne ?_, by rw [hΓ, hd]; exact hne⟩
  have h1 := h.spec 0
  rw [subst_self, id, pderiv_quadW] at h1
  simp only [sub_zero] at h1
  linear_combination -h1

end Checks

end Lightlike.FieldTheory
