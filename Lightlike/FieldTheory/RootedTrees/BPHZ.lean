import Lightlike.FieldTheory.RootedTrees.MinimalSubtraction

/-!
# The BPHZ counterterm as the twisted antipode

For a Rota–Baxter projection `T` (the renormalization scheme) and a character `φ` of the Connes–Kreimer Hopf algebra
(the unrenormalized Feynman rules), the **counterterm** `S_R^φ` (`counterterm`) is the antipode twisted by `T`: the
antipode recursion `S(t) = −t − Σ' S(t') t''` with `φ` applied and `T` inserted at every step,
`S_R^φ(t) = −T(φ(t) + Σ' S_R^φ(t') φ(t''))` over the reduced coproduct `Σ' t' ⊗ t'' = Δ t − t ⊗ 1 − 1 ⊗ t`, which on a
tree is the sum over the proper admissible cuts (`counterterm_X_mk`, `counterterm_X_mk_cuts`). The **renormalized**
character is its convolution with the unrenormalized one, `φ_ren = S_R^φ ⋆ φ` (`renormalized_eq_convMul`), and
`φ_ren = R̄ − T(R̄)` for the Bogoliubov preparation `R̄` (`renormalized_X_mk`). At `T = id` the counterterm is the
plain antipode, `S_R^φ = φ ∘ S` (`counterterm_id`).

`S_R^φ` is defined as the character with the recursion's values on the trees; that this character satisfies the
recursion `S_R^φ = −T(R̄)` on every forest of `ker ε`, not only on trees (equivalently, that the recursion defines a
character), is where the Rota–Baxter property enters (`counterterm_eq_neg_T`, from `birkhoff_decomposition`).

In minimal subtraction on Laurent series the counterterms are pure pole parts and the renormalized values are regular at
`z = 0` (`bphz_minimalSubtraction`).

## Setting, compared with the sources

1. The Hopf algebra is that of rooted forests over `ℚ` (Connes–Kreimer arXiv:hep-th/9808042, Kreimer
   arXiv:q-alg/9707029), not the Hopf algebra of Feynman graphs of arXiv:hep-th/9912092; the recursions correspond
   under `γ ↔` the pruned part `P^C` and `Γ/γ ↔` the trunk `R^C`.
2. `φ` is an arbitrary character with values in a commutative `ℚ`-algebra, more general than the dimensionally
   regularized Feynman rules `U` of arXiv:hep-th/9912092, (24).
3. Minimal subtraction is taken on formal Laurent series `K((z))` at `0`, `T` the pole part; the analytic statements of
   the source (`γ₋` holomorphic on `C₋`, `γ₋(∞) = 1`, (50)) are not claimed.
4. The coproduct is the plain one, with `T` acting in the target, as in arXiv:hep-th/9912092, not Kreimer's
   `R`-dependent coproduct (arXiv:q-alg/9707029, (33)).

## References

* A. Connes, D. Kreimer, arXiv:hep-th/9912092: the BPHZ recursion (25)–(29) (`C(Γ) = −T(R̄(Γ))`,
  `R(Γ) = R̄(Γ) − T(R̄(Γ))`, `R̄(Γ) = U(Γ) + Σ_{γ⊂Γ} C(γ) U(Γ/γ)`), combined in (32), and (35) on all of `H̃`; the
  convolution identity `R = C ⋆ U` (43)–(44), with (49) its loop form; (48) defines `γ₋ = χ ∘ C`, `γ₊ = χ ∘ R`.
* A. Connes, D. Kreimer, arXiv:hep-th/9808042, eqs. (50)–(53) (the coproduct and the antipode of rooted trees).
* D. Kreimer, arXiv:q-alg/9707029 ("the antipode S[R[X]] coincides with the counterterm Z[X]").
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct WithConv

variable {A : Type*} [CommRing A] [Algebra ℚ A] (R : RotaBaxterProj A) (φ : Forests →ₐ[ℚ] A)

/-- **The BPHZ counterterm** `S_R^φ`, the antipode twisted by the renormalization scheme `T`. -/
noncomputable def counterterm : Forests →ₐ[ℚ] A := counterChar R.T φ

/-- **The renormalized character** `φ_ren = S_R^φ ⋆ φ`. -/
noncomputable def renormalized : Forests →ₐ[ℚ] A := renormChar R.T φ

/-- **The counterterm recursion** (Connes–Kreimer arXiv:hep-th/9912092, (32); (35) on all of `H̃`):
`S_R^φ(t) = −T(φ(t) + Σ' S_R^φ(t') φ(t''))` over the reduced coproduct. -/
theorem counterterm_X_mk (t : PTree) :
    counterterm R φ (X (mk t)) =
      -R.T (φ (X (mk t)) + Algebra.TensorProduct.productMap (counterterm R φ) φ
        (comul (X (mk t)) - X (mk t) ⊗ₜ[ℚ] (1 : Forests) - (1 : Forests) ⊗ₜ[ℚ] X (mk t))) := by
  rw [counterterm, counterChar_X_mk_eq]
  congr 2
  simp only [prepMap, LinearMap.sub_apply, AlgHom.toLinearMap_apply, renormChar, AlgHom.coe_comp,
    Function.comp_apply, map_sub, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul]
  abel

/-- The counterterm recursion over the admissible cuts (the empty cut gives `φ(t)`). -/
theorem counterterm_X_mk_cuts (cs : List PTree) :
    counterterm R φ (X (mk (node cs))) =
      -R.T (((cutsT (node cs)).tail.map fun p => counterterm R φ p.1 * φ (trunkVal p.2)).sum) := by
  rw [counterterm, counterChar_X_mk_eq, prepMap_X_mk_eq_cuts]

/-- **The counterterm on all of `ker ε`**: `S_R^φ(x) = −T(R̄(x))`; this uses the Rota–Baxter property. -/
theorem counterterm_eq_neg_T {x : Forests} (hx : counit x = 0) :
    counterterm R φ x = -R.T (prepMap R.T φ x) :=
  (counterChar_eq_neg_T_prep R φ hx).1

/-- **Renormalized = counterterm ⋆ unrenormalized** (Connes–Kreimer arXiv:hep-th/9912092, (43)–(44); (49) is its loop
form), a convolution identity. -/
theorem renormalized_eq_convMul : toConv (renormalized R φ) = toConv (counterterm R φ) * toConv φ :=
  toConv_renormChar R φ

/-- The renormalized value of a tree, `R(t) = R̄(t) − T(R̄(t))` (Connes–Kreimer arXiv:hep-th/9912092, (28)). -/
theorem renormalized_X_mk (t : PTree) :
    renormalized R φ (X (mk t)) = prepMap R.T φ (X (mk t)) - R.T (prepMap R.T φ (X (mk t))) :=
  renormChar_X_mk_eq R φ t

/-! ## `T = id`: the plain antipode -/

/-- The identity is a Rota–Baxter projection. -/
def idRB : RotaBaxterProj A where
  T := LinearMap.id
  idem := fun _ => rfl
  rb := fun x y => by simp

/-- **At `T = id` the counterterm is the plain antipode**: `S_R^φ = φ ∘ S`. -/
theorem counterterm_id : counterterm idRB φ = φ.comp antipode := by
  have hone : toConv (renormalized idRB φ) = (1 : WithConv (Forests →ₐ[ℚ] A)) := by
    rw [AlgHom.convOne_def]
    congr 1
    refine algHom_ext_trees (B := A) fun t => ?_
    rw [renormalized_X_mk]
    have hc : (Coalgebra.counit (X (mk t)) : ℚ) = 0 :=
      (congrArg (fun f => f (X (mk t))) coalgebra_counit_eq).trans (counit_X _)
    simp [idRB, Bialgebra.counitAlgHom_apply, hc]
  have h := renormalized_eq_convMul idRB φ
  rw [hone] at h
  obtain ⟨-, hr⟩ := comp_antipode_convMul φ
  have : toConv (counterterm idRB φ) = toConv (φ.comp antipode) := by
    calc toConv (counterterm idRB φ) = toConv (counterterm idRB φ) * (toConv φ * toConv (φ.comp antipode)) := by
          rw [hr, mul_one]
      _ = (toConv (counterterm idRB φ) * toConv φ) * toConv (φ.comp antipode) := by rw [mul_assoc]
      _ = toConv (φ.comp antipode) := by rw [← h, one_mul]
  exact toConv_injective this

/-! ## Minimal subtraction -/

section MS

variable {K : Type*} [Field K] [CharZero K]

attribute [local instance 2000] HahnSeries.instAlgebra

/-- **BPHZ in minimal subtraction**: for every character `φ` with values in Laurent series, the counterterm satisfies the
recursion with `T` the pole part, renormalized = counterterm ⋆ unrenormalized, and on `ker ε` the counterterms are pure
pole parts while the renormalized values are regular at `z = 0`. -/
theorem bphz_minimalSubtraction (φ : Forests →ₐ[ℚ] LaurentSeries K) :
    let R := minimalSubtractionRB (K := K)
    (∀ t : PTree, counterterm R φ (X (mk t)) =
      -minimalSubtraction (φ (X (mk t)) + Algebra.TensorProduct.productMap (counterterm R φ) φ
        (comul (X (mk t)) - X (mk t) ⊗ₜ[ℚ] (1 : Forests) - (1 : Forests) ⊗ₜ[ℚ] X (mk t)))) ∧
      toConv (renormalized R φ) = toConv (counterterm R φ) * toConv φ ∧
      (∀ x, counit x = 0 → (∀ n, 0 ≤ n → (counterterm R φ x).coeff n = 0) ∧
        (∀ n, n < 0 → (renormalized R φ x).coeff n = 0)) := by
  intro R
  obtain ⟨-, -, h3⟩ := birkhoff_minimalSubtraction φ
  exact ⟨fun t => counterterm_X_mk R φ t, renormalized_eq_convMul R φ, h3⟩

end MS

end Lightlike.FieldTheory.RootedTrees
