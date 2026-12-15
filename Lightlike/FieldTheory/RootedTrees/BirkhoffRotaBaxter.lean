import Lightlike.FieldTheory.RootedTrees.Birkhoff
import Lightlike.FieldTheory.RootedTrees.BPHZ

/-!
# The algebraic Birkhoff decomposition for an arbitrary Rota–Baxter map

For a commutative `ℚ`-algebra `A` and a linear map `T : A → A` satisfying the Rota–Baxter identity of weight `θ = 1`
in the convention of Ebrahimi-Fard–Guo–Kreimer (weight `λ = −1` in Guo's),
`T(x) T(y) + T(xy) = T(T(x) y + x T(y))` (`RotaBaxterMap`), and a character `φ` of the Hopf algebra of rooted forests,
the twisted antipode `φ₋` (`counterChar`) and the renormalized character `φ₊ = φ₋ * φ` (`renormChar`) satisfy, on all of
`ker ε`,
`φ₋ = −T(φ̄)` and `φ₊ = (1 − T)(φ̄)`, where `φ̄ = φ₊ − φ₋` is the Bogoliubov preparation
(`counterChar_eq_neg_T_prep_of_rb`), and `φ = φ₋^{⋆−1} ⋆ φ₊` (`birkhoff_decomposition_of_rb`).

No idempotence `T ∘ T = T` is assumed: the Rota–Baxter identity alone makes the defect
`x ↦ φ₋(x) + T(φ̄(x))` vanish on `ker ε` (`counterDefect_eq_counit`). On the trees the defect vanishes by the
definition of `φ₋`. If it vanishes on `y` and `z`, then with `a = φ₋(y)`, `p = φ₊(y)`, `b = φ₋(z)`, `q = φ₊(z)` one has
`a = T(a − p)` and `b = T(b − q)`, the Rota–Baxter identity for `a − p` and `b − q` gives `ab = T(ab − pq)`, and
`φ₋(yz) + T(φ̄(yz)) = ab + T(pq − ab) = 0` (`counterDefect_mul`). Induction on the polynomial structure of the
forests then extends the vanishing from the trees to `ker ε`.

The case of an idempotent Rota–Baxter projection (`RotaBaxterProj.toRotaBaxterMap`) is the BPHZ construction of
`Lightlike/FieldTheory/RootedTrees/BPHZ.lean`, imported here: the counterterm
`Lightlike.FieldTheory.RootedTrees.counterterm` with `Lightlike.FieldTheory.RootedTrees.counterterm_X_mk` and
`Lightlike.FieldTheory.RootedTrees.counterterm_eq_neg_T`, and the renormalized map
`Lightlike.FieldTheory.RootedTrees.renormalized` with `Lightlike.FieldTheory.RootedTrees.renormalized_X_mk` and
`Lightlike.FieldTheory.RootedTrees.renormalized_eq_convMul`.

## References

* K. Ebrahimi-Fard, L. Guo, D. Kreimer, *Spitzer's identity and the algebraic Birkhoff decomposition in pQFT*,
  J. Phys. A 37 (2004) 11037, arXiv:hep-th/0407082, eqs. (25)–(26).
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

/-- **A Rota–Baxter map** `T(x) T(y) + T(xy) = T(T(x) y + x T(y))`: weight `θ = 1` in the convention of
Ebrahimi-Fard–Guo–Kreimer, weight `λ = −1` in Guo's. -/
structure RotaBaxterMap (A : Type*) [CommRing A] [Algebra ℚ A] where
  /-- The linear operator. -/
  T : A →ₗ[ℚ] A
  /-- The Rota–Baxter identity (weight `θ = 1`, Ebrahimi-Fard–Guo–Kreimer). -/
  rb : ∀ x y, T (x * y) + T x * T y = T (T x * y + x * T y)

/-- A Rota–Baxter projection is a Rota–Baxter map. -/
def RotaBaxterProj.toRotaBaxterMap {A : Type*} [CommRing A] [Algebra ℚ A] (R : RotaBaxterProj A) :
    RotaBaxterMap A where
  T := R.T
  rb := R.rb

namespace RotaBaxterMap

variable {A : Type*} [CommRing A] [Algebra ℚ A] (R : RotaBaxterMap A)

/-- The image of a Rota–Baxter map is closed under multiplication. -/
theorem mul_mem_range {a b : A} (ha : a ∈ LinearMap.range R.T) (hb : b ∈ LinearMap.range R.T) :
    a * b ∈ LinearMap.range R.T := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨R.T x * y + x * R.T y - x * y, ?_⟩
  rw [map_sub, ← R.rb x y]
  ring

/-- The image of `1 − T` is closed under multiplication for a Rota–Baxter map `T`. -/
theorem mul_mem_range_compl {a b : A} (ha : a ∈ LinearMap.range (LinearMap.id - R.T))
    (hb : b ∈ LinearMap.range (LinearMap.id - R.T)) : a * b ∈ LinearMap.range (LinearMap.id - R.T) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x * y - R.T x * y - x * R.T y, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have := R.rb x y
  rw [map_add] at this
  linear_combination (-1 : A) * this

end RotaBaxterMap

variable {A : Type*} [CommRing A] [Algebra ℚ A]

section Defect

variable (T : A →ₗ[ℚ] A) (φ : Forests →ₐ[ℚ] A)

/-- The preparation is the difference of the two characters, `φ̄(x) = φ₊(x) − φ₋(x)`. -/
theorem prepMap_eq_sub (x : Forests) : prepMap T φ x = renormChar T φ x - counterChar T φ x := rfl

/-- **The defect** `x ↦ φ₋(x) + T(φ̄(x))` of the recursion `φ₋ = −T(φ̄)`, a linear map on the forests. -/
noncomputable def counterDefect : Forests →ₗ[ℚ] A :=
  (counterChar T φ).toLinearMap + T ∘ₗ prepMap T φ

theorem counterDefect_apply (x : Forests) :
    counterDefect T φ x = counterChar T φ x + T (prepMap T φ x) := rfl

/-- The defect vanishes on every tree. -/
theorem counterDefect_X_mk (t : PTree) : counterDefect T φ (X (mk t)) = 0 := by
  rw [counterDefect_apply, counterChar_X_mk_eq]
  exact neg_add_cancel _

/-- The defect of a constant `a` is `a`. -/
theorem counterDefect_C (a : ℚ) : counterDefect T φ (C a) = algebraMap ℚ A a := by
  have h : (C a : Forests) = algebraMap ℚ Forests a := rfl
  rw [counterDefect_apply, prepMap_eq_sub, h, AlgHom.commutes, AlgHom.commutes, sub_self, map_zero, add_zero]

/-- **The product step**: for a Rota–Baxter map `T`, the defect vanishes on `yz` once it vanishes on `y` and on `z`. -/
theorem counterDefect_mul (hrb : ∀ x y : A, T (x * y) + T x * T y = T (T x * y + x * T y)) {y z : Forests}
    (hy : counterDefect T φ y = 0) (hz : counterDefect T φ z = 0) : counterDefect T φ (y * z) = 0 := by
  simp only [counterDefect_apply, prepMap_eq_sub, map_mul] at hy hz ⊢
  generalize counterChar T φ y = a at hy ⊢
  generalize renormChar T φ y = p at hy ⊢
  generalize counterChar T φ z = b at hz ⊢
  generalize renormChar T φ z = q at hz ⊢
  have ha : T (a - p) = a := by
    have : T (a - p) = -T (p - a) := by rw [← map_neg, neg_sub]
    rw [this]
    linear_combination (-1 : A) * hy
  have hb : T (b - q) = b := by
    have : T (b - q) = -T (q - b) := by rw [← map_neg, neg_sub]
    rw [this]
    linear_combination (-1 : A) * hz
  have h := hrb (a - p) (b - q)
  rw [ha, hb] at h
  have e : p * q - a * b = (a - p) * (b - q) - (a * (b - q) + (a - p) * b) := by ring
  rw [e, map_sub]
  linear_combination h

/-- **The defect on all forests**: for a Rota–Baxter map `T`, `φ₋(x) + T(φ̄(x)) = ε(x)`. -/
theorem counterDefect_eq_counit (hrb : ∀ x y : A, T (x * y) + T x * T y = T (T x * y + x * T y)) (x : Forests) :
    counterDefect T φ x = algebraMap ℚ A (counit x) := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [counterDefect_C]; simp [counit]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p τ hp =>
    have hτ : counterDefect T φ (X τ) = 0 := by rw [← mk_out τ]; exact counterDefect_X_mk T φ _
    have h0 : counterDefect T φ (p - C (counit p)) = 0 := by
      rw [map_sub, hp, counterDefect_C, sub_self]
    have e : p * X τ = (p - C (counit p)) * X τ + counit p • X τ := by
      rw [sub_mul, smul_eq_C_mul]; ring
    conv_lhs => rw [e]
    rw [map_add, counterDefect_mul T φ hrb h0 hτ, map_smul, hτ, smul_zero, add_zero, map_mul, counit_X, mul_zero,
      map_zero]

/-- **The counterterm and the renormalized character on all of `ker ε`** for an arbitrary Rota–Baxter map `T`,
without idempotence: `φ₋(x) = −T(φ̄(x))` and `φ₊(x) = φ̄(x) − T(φ̄(x))`
(Ebrahimi-Fard–Guo–Kreimer, arXiv:hep-th/0407082, (25)–(26)). -/
theorem counterChar_eq_neg_T_prep_of_rb (hrb : ∀ x y : A, T (x * y) + T x * T y = T (T x * y + x * T y))
    {x : Forests} (hx : counit x = 0) :
    counterChar T φ x = -T (prepMap T φ x) ∧ renormChar T φ x = prepMap T φ x - T (prepMap T φ x) := by
  have h := counterDefect_eq_counit T φ hrb x
  rw [hx, map_zero, counterDefect_apply] at h
  have h1 : counterChar T φ x = -T (prepMap T φ x) := eq_neg_of_add_eq_zero_left h
  have e : renormChar T φ x = prepMap T φ x + counterChar T φ x := by rw [prepMap_eq_sub]; ring
  exact ⟨h1, by rw [e, h1]; ring⟩

end Defect

section Birkhoff

open WithConv

variable (R : RotaBaxterMap A) (φ : Forests →ₐ[ℚ] A)

/-- **`φ₋` takes values in `ε(x) + T(A)`** for a Rota–Baxter map `T`: `φ₋(x) − ε(x) ∈ T(A)`. -/
theorem counterChar_sub_mem_of_rb (x : Forests) :
    counterChar R.T φ x - algebraMap ℚ A (counit x) ∈ LinearMap.range R.T := by
  have h := counterDefect_eq_counit R.T φ R.rb x
  rw [counterDefect_apply] at h
  exact ⟨-prepMap R.T φ x, by rw [map_neg]; linear_combination (-1 : A) * h⟩

/-- **`φ₊` takes values in `ε(x) + (1 − T)(A)`** for a Rota–Baxter map `T`: `φ₊(x) − ε(x) ∈ (1 − T)(A)`. -/
theorem renormChar_sub_mem_of_rb (x : Forests) :
    renormChar R.T φ x - algebraMap ℚ A (counit x) ∈ LinearMap.range (LinearMap.id - R.T) := by
  have h := counterDefect_eq_counit R.T φ R.rb x
  rw [counterDefect_apply, prepMap_eq_sub] at h
  exact ⟨prepMap R.T φ x, by
    rw [LinearMap.sub_apply, LinearMap.id_apply, prepMap_eq_sub]
    linear_combination (-1 : A) * h⟩

/-- **The counterterm on `ker ε`**: `φ₋(x) = −T(φ̄(x))` for a Rota–Baxter map `T` (without idempotence). -/
theorem counterterm_eq_neg_T_of_rb {x : Forests} (hx : counit x = 0) :
    counterChar R.T φ x = -R.T (prepMap R.T φ x) :=
  (counterChar_eq_neg_T_prep_of_rb R.T φ R.rb hx).1

/-- **The renormalized character on `ker ε`**: `φ₊(x) = φ̄(x) − T(φ̄(x))` for a Rota–Baxter map `T`. -/
theorem renormChar_eq_sub_T_of_rb {x : Forests} (hx : counit x = 0) :
    renormChar R.T φ x = prepMap R.T φ x - R.T (prepMap R.T φ x) :=
  (counterChar_eq_neg_T_prep_of_rb R.T φ R.rb hx).2

/-- `φ₊ = φ₋ * φ` in the convolution monoid of algebra maps; this holds for every linear `T`. -/
theorem renormChar_eq_convMul_of_rb :
    toConv (renormChar R.T φ) = toConv (counterChar R.T φ) * toConv φ := by
  rw [AlgHom.convMul_def]
  congr 1
  refine AlgHom.ext fun x => ?_
  simp only [renormChar, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
  change _ = Algebra.TensorProduct.lmul' ℚ (Algebra.TensorProduct.map (counterChar R.T φ) φ (comul x))
  induction comul x using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The algebraic Birkhoff decomposition for a Rota–Baxter map** (Connes–Kreimer; Ebrahimi-Fard–Guo–Kreimer,
arXiv:hep-th/0407082, (25)–(26)): for a Rota–Baxter map `T` of weight `θ = 1` (EFGK; `λ = −1` in Guo's convention) on
a commutative `ℚ`-algebra `A`, with no idempotence, and every character `φ`, `φ = φ₋^{*−1} * φ₊`, where `φ₋ = −T(φ̄)`
on `ker ε`, `φ₋^{*−1} = φ₋ ∘ S`, and `φ₊ = (1 − T)(φ̄)` on `ker ε`; `φ₋` takes values in `T(A)` and `φ₊` in
`(1 − T)(A)` on `ker ε`. -/
theorem birkhoff_decomposition_of_rb :
    toConv φ = toConv ((counterChar R.T φ).comp antipode) * toConv (renormChar R.T φ) ∧
      toConv ((counterChar R.T φ).comp antipode) * toConv (counterChar R.T φ) = 1 ∧
      toConv (counterChar R.T φ) * toConv ((counterChar R.T φ).comp antipode) = 1 ∧
      (∀ x, counit x = 0 → counterChar R.T φ x = -R.T (prepMap R.T φ x) ∧
        renormChar R.T φ x = prepMap R.T φ x - R.T (prepMap R.T φ x)) ∧
      (∀ x, counit x = 0 → counterChar R.T φ x ∈ LinearMap.range R.T ∧
        renormChar R.T φ x ∈ LinearMap.range (LinearMap.id - R.T)) := by
  obtain ⟨hl, hr⟩ := comp_antipode_convMul (counterChar R.T φ)
  refine ⟨?_, hl, hr, fun x hx => counterChar_eq_neg_T_prep_of_rb R.T φ R.rb hx, fun x hx => ?_⟩
  · rw [renormChar_eq_convMul_of_rb, ← mul_assoc, hl, one_mul]
  · have hm := counterChar_sub_mem_of_rb R φ x
    have hp := renormChar_sub_mem_of_rb R φ x
    rw [hx, map_zero, sub_zero] at hm hp
    exact ⟨hm, hp⟩

end Birkhoff

end Lightlike.FieldTheory.RootedTrees
