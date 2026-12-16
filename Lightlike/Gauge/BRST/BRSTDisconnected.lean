import Lightlike.Gauge.BRST.BRSTDegreeZero
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Degree-zero BRST cohomology for a disconnected group: the G-invariant form fails

The FT5 done-when asks for an algebra isomorphism between the classical BRST cohomology in degree `0` and the
`G`-invariant smooth functions on `µ⁻¹(0)`, for a compact Lie group `G` acting freely. The BRST complex sees only the
Lie algebra `𝔤`: its degree-`0` cohomology is the functions on `µ⁻¹(0)` killed by the Hamiltonian vector fields of
the constraints (`brst_degree_zero`), that is the functions invariant under the identity component `G₀`. For a
disconnected `G` this is more than the `G`-invariant functions, and the two algebras need not be isomorphic at all.

The example: `G = ℤ/2` acting on `M = ℝ² ⊔ ℝ²` by exchanging the two sheets (`Sum.swap`). The action is free, `𝔤 = 0`,
so `µ = 0`, `µ⁻¹(0) = M` and `0` is a regular value (the target `ℝ⁰` is a point); any bracket will do, in particular the
Poisson bracket of the standard symplectic form on each sheet, under which the swap is symplectic. With no constraints
the BRST complex has `D = 0` in degree `0`: every smooth function is the `(∅, ∅)` component of a degree-`0` cocycle and
there are no degree-`-1` coboundaries to divide by, so `H⁰ = C^∞(M) ≅ C^∞(ℝ²) × C^∞(ℝ²)` (`brst_degree_zero_twoSheets`).
The `G`-invariant functions are `C^∞(ℝ²)`. The first algebra has the idempotent `1` on one sheet and `0` on the other;
in the second every idempotent is `0` or `1`, since `ℝ²` is connected. So there is no algebra isomorphism
(`isEmpty_algEquiv_swapInvariant`).

The strongest true form of the done-when is the identity-component one (the functions killed by the Hamiltonian vector
fields of the constraints, `brst_degree_zero`), which is the `G`-invariant form for connected `G`.
-/

namespace Lightlike.Gauge.BRST

open scoped Manifold

/-- The model plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two copies of the plane. -/
abbrev TwoSheets := Plane ⊕ Plane

/-- **The `ℤ/2`-invariant smooth functions** on the two sheets: those unchanged by exchanging the sheets. -/
def swapInvariant : Subalgebra ℝ (SmoothFn Plane TwoSheets) where
  carrier := {f | ∀ x, f (Sum.swap x) = f x}
  mul_mem' := by
    intro f g hf hg x
    simp only [Set.mem_setOf_eq] at hf hg
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, hf x, hg x]
  add_mem' := by
    intro f g hf hg x
    simp only [Set.mem_setOf_eq] at hf hg
    show f (Sum.swap x) + g (Sum.swap x) = f x + g x
    rw [hf x, hg x]
  algebraMap_mem' := fun _ _ => rfl

/-- The exchange of the sheets is free: no point is fixed. -/
lemma swap_ne (x : TwoSheets) : Sum.swap x ≠ x := by
  cases x <;> simp

/-- The function `1` on the first sheet and `0` on the second. -/
noncomputable def sheetOne : SmoothFn Plane TwoSheets :=
  ⟨Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0), contMDiff_const.sumElim contMDiff_const⟩

lemma sheetOne_apply (x : TwoSheets) : sheetOne x = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) x := rfl

lemma sheetOne_mul_self : sheetOne * sheetOne = sheetOne := by
  ext x
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, sheetOne_apply]
  cases x <;> simp

lemma sheetOne_ne_zero : sheetOne ≠ 0 := by
  intro h
  have := congrArg (fun f : SmoothFn Plane TwoSheets => f (Sum.inl 0)) h
  simp only [sheetOne_apply, Sum.elim_inl] at this
  exact one_ne_zero this

lemma sheetOne_ne_one : sheetOne ≠ 1 := by
  intro h
  have := congrArg (fun f : SmoothFn Plane TwoSheets => f (Sum.inr 0)) h
  simp only [sheetOne_apply, Sum.elim_inr] at this
  exact zero_ne_one this

/-- A real number equal to its square is `0` or `1`. -/
lemma eq_zero_or_one_of_mul_self {a : ℝ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have h' : a * (a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- A continuous function on the plane with values in `{0, 1}` is constant (the plane is connected). -/
lemma eq_of_sq_eq_self {g : Plane → ℝ} (hg : Continuous g) (h01 : ∀ y, g y * g y = g y) (y y' : Plane) :
    g y = g y' := by
  have hv : ∀ y, g y = 0 ∨ g y = 1 := fun y => eq_zero_or_one_of_mul_self (h01 y)
  by_contra hne
  have hpre : IsPreconnected (Set.univ : Set Plane) := isPreconnected_univ
  rcases hv y with h0 | h1 <;> rcases hv y' with h0' | h1'
  · exact hne (h0.trans h0'.symm)
  · obtain ⟨z, -, hz⟩ := hpre.intermediate_value (Set.mem_univ y) (Set.mem_univ y') hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (g y) (g y') by rw [h0, h1']; norm_num)
    rcases hv z with h | h <;> rw [h] at hz <;> norm_num at hz
  · obtain ⟨z, -, hz⟩ := hpre.intermediate_value (Set.mem_univ y') (Set.mem_univ y) hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (g y') (g y) by rw [h0', h1]; norm_num)
    rcases hv z with h | h <;> rw [h] at hz <;> norm_num at hz
  · exact hne (h1.trans h1'.symm)

/-- **Every idempotent of the `ℤ/2`-invariant functions is `0` or `1`.** -/
lemma swapInvariant_idempotent (f : swapInvariant) (hf : f * f = f) : f = 0 ∨ f = 1 := by
  have hpt : ∀ x, (f : SmoothFn Plane TwoSheets) x * (f : SmoothFn Plane TwoSheets) x =
      (f : SmoothFn Plane TwoSheets) x := fun x => by
    have := congrArg (fun g : swapInvariant => (g : SmoothFn Plane TwoSheets) x) hf
    simpa using this
  have hinv : ∀ x, (f : SmoothFn Plane TwoSheets) (Sum.swap x) = (f : SmoothFn Plane TwoSheets) x := f.2
  have hc : Continuous fun y : Plane => (f : SmoothFn Plane TwoSheets) (Sum.inl y) :=
    (map_continuous (f : SmoothFn Plane TwoSheets)).comp continuous_inl
  have hconst : ∀ x, (f : SmoothFn Plane TwoSheets) x = (f : SmoothFn Plane TwoSheets) (Sum.inl 0) := by
    intro x
    cases x with
    | inl y => exact eq_of_sq_eq_self hc (fun y => hpt _) y 0
    | inr y =>
      rw [← hinv (Sum.inr y)]
      exact eq_of_sq_eq_self hc (fun y => hpt _) y 0
  rcases eq_zero_or_one_of_mul_self (hpt (Sum.inl 0)) with h | h
  · left
    ext x
    simp [hconst x, h]
  · right
    ext x
    simp [hconst x, h]

/-- **No algebra isomorphism**: the smooth functions on the two sheets and the `ℤ/2`-invariant ones are not
isomorphic as `ℝ`-algebras. -/
theorem isEmpty_algEquiv_swapInvariant : IsEmpty (SmoothFn Plane TwoSheets ≃ₐ[ℝ] swapInvariant) := by
  refine ⟨fun φ => ?_⟩
  have hid : φ sheetOne * φ sheetOne = φ sheetOne := by rw [← map_mul, sheetOne_mul_self]
  rcases swapInvariant_idempotent _ hid with h | h
  · exact sheetOne_ne_zero (φ.injective (h.trans (map_zero φ).symm))
  · exact sheetOne_ne_one (φ.injective (h.trans (map_one φ).symm))

/-- **The degree-zero BRST cohomology of the two sheets with no constraints is all of `C^∞(M)`**: for a Lie algebra
of dimension `0` (the Lie algebra of `ℤ/2`), any bracket satisfying the Leibniz rule and the Jacobi identity and any moment map,
every smooth function is the `(∅, ∅)` component of a degree-`0` cocycle, a degree-`0` cocycle whose component vanishes
is a coboundary, and the products and the unit of cocycles restrict to those of their components
(`brst_degree_zero`, whose regularity hypothesis holds since the target `ℝ⁰` is a point). So `H⁰ ≅ C^∞(M)` as
algebras, which is not isomorphic to the `ℤ/2`-invariant functions (`isEmpty_algEquiv_swapInvariant`). -/
theorem brst_degree_zero_twoSheets {L : Type*} [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin 0) ℝ L)
    (br : SmoothFn Plane TwoSheets →ₗ[ℝ] SmoothFn Plane TwoSheets →ₗ[ℝ] SmoothFn Plane TwoSheets)
    (hleib : ∀ f g h, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h, br f (br g h) = br (br f g) h + br g (br f h))
    (μ : L →ₗ[ℝ] SmoothFn Plane TwoSheets) (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆) :
    (∀ f : SmoothFn Plane TwoSheets,
      ∃ ω, brstDegree 0 ω ∧ brstD b br μ ω = 0 ∧ ω ∅ ∅ = f) ∧
    (∀ ω : Finset (Fin 0) → Finset (Fin 0) → SmoothFn Plane TwoSheets, brstDegree 0 ω →
      brstD b br μ ω = 0 → ω ∅ ∅ = 0 →
        ∃ η, brstDegree (-1) η ∧ brstD b br μ η = ω) ∧
    IsEmpty (SmoothFn Plane TwoSheets ≃ₐ[ℝ] swapInvariant) := by
  have h := brst_degree_zero (E := Plane) (M := TwoSheets) b br hleib hjac μ hμ
    (fun _ _ y => ⟨0, funext fun i => i.elim0⟩)
  refine ⟨fun f => h.2.1 f (fun i => i.elim0), fun ω hω hD h0 => h.2.2.1 ω hω hD fun x _ => ?_,
    isEmpty_algEquiv_swapInvariant⟩
  rw [h0]
  rfl

end Lightlike.Gauge.BRST
