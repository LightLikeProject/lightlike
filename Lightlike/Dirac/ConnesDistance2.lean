import Mathlib
import Lightlike.Dirac.ConnesDistance

/-!
# Connes' distance formula on flat `ℝⁿ`

Milestone NC2 (needs GE5).  With the flat Dirac operator `D = ∑ γᵢ ∂ᵢ` the commutator `[D, f]` is
Clifford multiplication by `∇f` (`dirac_smul`), whose operator norm is `‖∇f‖` (`opNorm_cliff`).
Hence the unit ball of the commutator norm is the set `Lip1 ρ` of `C¹` functions with
`‖cliff(∇f)‖ ≤ 1`, and Connes' distance
`d(p, q) = sup { |f p - f q| : ‖[D, f]‖ ≤ 1 }` is the Euclidean distance (`connesDist_eq_norm`).

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators* (1992), source key
  `bgv-1992`, for the Dirac operator; the distance formula itself is Connes' (definition only, no
  equation number claimed).
-/

open CliffordAlgebra InnerProductSpace

namespace Lightlike.Dirac

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Scalar functions with `‖[D, f]‖ ≤ 1`: `C¹` and `‖cliff(∇f x)‖ ≤ 1` everywhere. -/
def Lip1 (ρ : CliffordRep n V) (f : E n → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x, ‖cliff ρ (gradient f x)‖ ≤ 1

/-- Connes' distance on `ℝⁿ` attached to the Dirac operator of the module `ρ`. -/
noncomputable def connesDist (ρ : CliffordRep n V) (p q : E n) : ℝ :=
  sSup {r | ∃ f, Lip1 ρ f ∧ r = |f p - f q|}

lemma norm_fderiv_eq_gradient (f : E n → ℝ) (x : E n) : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  simp [gradient]

lemma Lip1.norm_gradient_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] {f : E n → ℝ}
    (hf : Lip1 ρ f) (x : E n) : ‖gradient f x‖ ≤ 1 := by
  rw [← opNorm_cliff hρ]; exact hf.2 x

/-- Mean value inequality: functions in `Lip1` are `1`-Lipschitz. -/
lemma Lip1.abs_sub_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] {f : E n → ℝ}
    (hf : Lip1 ρ f) (p q : E n) : |f p - f q| ≤ ‖p - q‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := 1)
    (fun x _ => (hf.1.differentiable one_ne_zero).differentiableAt)
    (fun x _ => by rw [norm_fderiv_eq_gradient]; exact hf.norm_gradient_le hρ x)
    (Set.mem_univ q) (Set.mem_univ p)
  simpa [Real.norm_eq_abs] using h

lemma lip1_zero (ρ : CliffordRep n V) : Lip1 ρ (fun _ => 0) := by
  refine ⟨contDiff_const, fun x => ?_⟩
  simp [cliff_zero]

/-- The linear function `x ↦ ⟪u, x⟫` with `‖u‖ ≤ 1` lies in `Lip1`. -/
lemma lip1_inner {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (u : E n) (hu : ‖u‖ ≤ 1) :
    Lip1 ρ (fun x => inner ℝ u x) := by
  have hgrad : ∀ x, gradient (fun x : E n => inner ℝ u x) x = u := by
    intro x
    have h : HasGradientAt (fun x : E n => inner ℝ u x) u x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ u).hasFDerivAt (x := x)
    exact h.gradient
  refine ⟨(innerSL ℝ u).contDiff, fun x => ?_⟩
  rw [hgrad, opNorm_cliff hρ]
  exact hu

/-- The set defining the Connes distance is bounded by the Euclidean distance. -/
lemma connesDist_bdd {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    BddAbove {r | ∃ f, Lip1 ρ f ∧ r = |f p - f q|} :=
  ⟨‖p - q‖, by rintro r ⟨f, hf, rfl⟩; exact hf.abs_sub_le hρ p q⟩

/-- `d(p, q) ≤ ‖p - q‖`. -/
lemma connesDist_le {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    connesDist ρ p q ≤ ‖p - q‖ :=
  csSup_le ⟨_, 0, lip1_zero ρ, rfl⟩ (by rintro r ⟨f, hf, rfl⟩; exact hf.abs_sub_le hρ p q)

/-- `‖p - q‖ ≤ d(p, q)`: test with the linear function in the direction `p - q`. -/
lemma le_connesDist {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    ‖p - q‖ ≤ connesDist ρ p q := by
  by_cases hpq : p = q
  · subst hpq
    simp only [sub_self, norm_zero]
    exact le_csSup (connesDist_bdd hρ p p) ⟨_, lip1_zero ρ, by simp⟩
  · have hn : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    set u : E n := ‖p - q‖⁻¹ • (p - q) with hu
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hval : |inner ℝ u p - inner ℝ u q| = ‖p - q‖ := by
      rw [← inner_sub_right, hu, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, abs_mul, abs_inv, abs_norm]
      rw [abs_of_nonneg (by positivity)]
      field_simp
    exact hval.symm.le.trans (le_csSup (connesDist_bdd hρ p q) ⟨_, lip1_inner hρ u hu1, rfl⟩)

/-- **Connes' distance formula on `ℝⁿ`**: the spectral distance of the flat Dirac operator is the
Euclidean distance. -/
theorem connesDist_eq_norm {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] (p q : E n) :
    connesDist ρ p q = ‖p - q‖ :=
  le_antisymm (connesDist_le hρ p q) (le_connesDist hρ p q)

/-! ## The spectral distance with the commutator norm on `L²(ℝⁿ, V)`

Martinetti (arXiv:1604.00499, eqs. (2.7)-(2.11)): the spectral distance is the supremum of `|f(p) - f(q)|` over
the `f` of the algebra `C₀^∞` (smooth, vanishing at infinity) with `‖[D, f]‖ ≤ 1` in the operator norm on the
Hilbert space of square integrable spinors. Here the Hilbert space is `L²(ℝⁿ, V)` (`spinL2`), `D` is the flat
Dirac operator `dirac ρ` on its dense domain of smooth compactly supported spinors (`SpinDom`), and
`‖[D, f]‖ ≤ 1` is the operator bound `‖[D, f] ψ‖ ≤ ‖ψ‖` on that domain (`CommLe1`), which is the bound for the
closure. It holds exactly when `‖∇f‖ ≤ 1` everywhere (`commLe1_iff`), and the spectral distance is the Euclidean
distance (`specDist_eq_norm`). The functions are real: by Martinetti's Lemma 2.2 the supremum in (2.7) can be
searched on the selfadjoint elements of the algebra.
-/

open scoped ContDiff

/-- The `L²` norm of a spinor field. -/
noncomputable def spinL2 (ψ : E n → V) : ℝ := √(∫ x, ‖ψ x‖ ^ 2)

/-- The dense domain of `D`: smooth compactly supported spinors. -/
def SpinDom (ψ : E n → V) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- The commutator `[D, f] ψ = D (f ψ) - f D ψ`. -/
noncomputable def diracComm (ρ : CliffordRep n V) (f : E n → ℝ) (ψ : E n → V) : E n → V :=
  fun x => dirac ρ (fun y => f y • ψ y) x - f x • dirac ρ ψ x

/-- `‖[D, f]‖ ≤ 1` in the operator norm on `L²(ℝⁿ, V)`. -/
def CommLe1 (ρ : CliffordRep n V) (f : E n → ℝ) : Prop :=
  ∀ ψ, SpinDom ψ → spinL2 (diracComm ρ f ψ) ≤ spinL2 ψ

/-- The algebra `C₀^∞(ℝⁿ)` of smooth real functions vanishing at infinity. -/
def SmoothC0 (f : E n → ℝ) : Prop := ContDiff ℝ ∞ f ∧ Filter.Tendsto f (Filter.cocompact (E n)) (nhds 0)

/-- Martinetti's spectral distance (2.7) on `ℝⁿ`. -/
noncomputable def specDist (ρ : CliffordRep n V) (p q : E n) : ℝ :=
  sSup {r | ∃ f, SmoothC0 f ∧ CommLe1 ρ f ∧ r = |f p - f q|}

/-- **`‖[D, f]‖ ≤ 1` is `‖∇f‖ ≤ 1`.** -/
theorem commLe1_iff {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : CommLe1 ρ f ↔ ∀ x, ‖gradient f x‖ ≤ 1 := by
  sorry

/-- **Connes' distance on `ℝⁿ` with the commutator norm** (Martinetti (2.7), (2.10)-(2.11)): the spectral
distance of the flat Dirac operator on `L²(ℝⁿ, V)` with the algebra `C₀^∞(ℝⁿ)` is the Euclidean distance. -/
theorem specDist_eq_norm {ρ : CliffordRep n V} (hρ : IsSkewRep ρ) [Nontrivial V] [MeasurableSpace V]
    [BorelSpace V] (p q : E n) : specDist ρ p q = ‖p - q‖ := by
  sorry

end Lightlike.Dirac
