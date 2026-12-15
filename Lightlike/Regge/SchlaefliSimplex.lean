import Lightlike.Regge.Schlaefli
import Lightlike.Regge.D4.Schlaefli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Finset.Option

/-!
# The Schläfli identity for an `n`-simplex in every dimension

For an `n`-simplex with vertices `0, …, n`, write `V_ij` for the `(n-2)`-volume of the hinge
opposite the edge `ij` (the face spanned by the other `n - 1` vertices) and `θ_ij` for the interior
dihedral angle at that hinge, between the facets opposite `i` and opposite `j`. **Schläfli's
identity** says `Σ_{i<j} V_ij dθ_ij = 0` for every variation of the `n(n+1)/2` edge lengths
(Dittrich, Freidel and Speziale, eq. (8)). For `n = 3` the hinge volumes are the edge lengths
(`Lightlike.Regge.schlaefli`), for `n = 4` the triangle areas (`Lightlike.Regge4.schlaefli4`).

Everything is a function of the edge lengths through the Cayley–Menger matrix `Γ` (`cmMatrix`),
the matrix of squared lengths bordered by a row and a column of ones:

* the squared `k`-volume of a face `S` with `k + 1` vertices is `(-1)^{k+1} det Γ_S / (2^k (k!)²)`,
  `Γ_S` the Cayley–Menger matrix of `S` (`volSq`, `faceVolume`);
* the interior dihedral angle is `cos θ_ij = X_ij / √(X_ii X_jj)` with `X = Γ⁻¹` (`dihedral`).
  For a simplex in `ℝⁿ` the vertex block of `Γ⁻¹` is `-½ (w_i · w_j)`, `w_i` the gradient of the
  `i`-th barycentric coordinate, an inward normal of the facet opposite `i`; so this is the angle
  between the facets.

## Implementation notes

The rows of `X` sum to zero over the vertices (the border row of `Γ`), and Jacobi's complementary
minor identity gives `X_ii X_jj - X_ij² = det Γ_hinge / det Γ`. Hence
`V_ij dθ_ij = -√(c det Γ) (dX_ij - ½ X_ij (dX_ii / X_ii + dX_jj / X_jj))` with a constant `c`
depending only on `n`, and the sum over the hinges is `-½ √(c det Γ) d(Σ_ij X_ij) = 0`.
Jacobi's identity is proved by the Schur complement (`det_inv_submatrix_compl`). At random
simplices in `ℝⁿ`, `n = 2, …, 6`, the angle `dihedral` agrees numerically with the interior angle
between inward facet normals and the Cayley–Menger volume with `|det| / n!`; the derivative of
`Σ V_ij θ_ij` vanishes while that of the unweighted `Σ θ_ij` does not (for `n ≥ 3`).

## Main results

* `schlaefli_simplex`: Schläfli's identity for an `n`-simplex, every `n`.
* `cmInv_minor`: `X_ii X_jj - X_ij² = det Γ_hinge / det Γ`; `cmInv_row_sum`: the rows of `X` sum
  to zero.
* `nondeg_unit`, `dihedral_unit`: the regular simplex is non-degenerate, with dihedral angle
  `arccos (1/n)` (`π/3`, `arccos (1/3)`, `arccos (1/4)` for `n = 2, 3, 4`).

## References

* B. Dittrich, L. Freidel, S. Speziale, *Linearized dynamics from the 4-simplex Regge action*,
  arXiv:0707.4513, eq. (8).
-/

open Matrix Finset Real

namespace Lightlike.Regge.Simplex

variable {n : ℕ}

/-- The **Cayley–Menger matrix** of an `n`-simplex with vertices `Fin (n + 1)` and edge lengths
`ℓ {a, b}`: indexed by `Option (Fin (n + 1))`, with `0` at `(none, none)`, `1` on the rest of the
border, and the squared lengths `ℓ {a, b} ^ 2` (`0` on the diagonal) at the vertices. -/
noncomputable def cmMatrix (ℓ : Finset (Fin (n + 1)) → ℝ) :
    Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℝ :=
  Matrix.of fun x y => match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => if a = b then 0 else ℓ {a, b} ^ 2

/-- The Cayley–Menger determinant of the face with vertex set `S`: the determinant of the
Cayley–Menger matrix restricted to the border index and the vertices of `S`. -/
noncomputable def cmDet (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  ((cmMatrix ℓ).submatrix (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))
    (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))).det

/-- The squared volume of the face `S` with `k + 1 = #S` vertices, by the Cayley–Menger formula
`(-1)^{k+1} det Γ_S / (2^k (k!)²)`. -/
noncomputable def volSq (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  (-1) ^ S.card * cmDet ℓ S / (2 ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) ^ 2)

/-- The `(#S - 1)`-volume of the face with vertex set `S`. -/
noncomputable def faceVolume (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  √(volSq ℓ S)

/-- The `(n-2)`-volume `V_ij` of the hinge opposite the edge `ij`: the face spanned by the vertices
other than `i` and `j`. -/
noncomputable def hingeVolume (ℓ : Finset (Fin (n + 1)) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  faceVolume ℓ (univ \ {i, j})

/-- The interior dihedral angle `θ_ij` at the hinge opposite the edge `ij`, between the facets
opposite `i` and opposite `j`: `cos θ_ij = X_ij / √(X_ii X_jj)` with `X` the inverse of the
Cayley–Menger matrix. -/
noncomputable def dihedral (ℓ : Finset (Fin (n + 1)) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  arccos ((cmMatrix ℓ)⁻¹ (some i) (some j) /
    √((cmMatrix ℓ)⁻¹ (some i) (some i) * (cmMatrix ℓ)⁻¹ (some j) (some j)))

/-- A non-degenerate `n`-simplex: the simplex, its facets and its hinges (the faces with at least
`n - 1` vertices) have positive squared Cayley–Menger volume. Every non-degenerate Euclidean
`n`-simplex satisfies it; the regular simplex does for every `n ≥ 2` (`nondeg_unit`). The
non-vanishing of the Jacobian `∂V_ij/∂ℓ_kl` that Dittrich, Freidel and Speziale also assume is not
needed: it serves their change of variables from lengths to hinge volumes in the Regge action, not
the identity (8). -/
def Nondeg (ℓ : Finset (Fin (n + 1)) → ℝ) : Prop :=
  ∀ S : Finset (Fin (n + 1)), n - 1 ≤ S.card → 0 < volSq ℓ S


/-! ## Jacobi's complementary minor identity -/

/-- **Jacobi's complementary minor identity**: a principal minor of `A⁻¹` is the complementary
principal minor of `A` divided by `det A`. Proved by the Schur complement. -/
theorem det_inv_submatrix_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (p : ι → Prop) [DecidablePred p]
    (hD : (A.submatrix (fun x : {x // ¬p x} => x.1) (fun x : {x // ¬p x} => x.1)).det ≠ 0)
    (hA : A.det ≠ 0) :
    (A⁻¹.submatrix (fun x : {x // p x} => x.1) (fun x : {x // p x} => x.1)).det =
      (A.submatrix (fun x : {x // ¬p x} => x.1) (fun x : {x // ¬p x} => x.1)).det / A.det := by
  set e := Equiv.sumCompl p
  set A' := A.submatrix e e with hA'def
  set D := toBlocks₂₂ A'
  have hDdef : D = A.submatrix (fun x : {x // ¬p x} => x.1) (fun x => x.1) := rfl
  let : Invertible D := invertibleOfIsUnitDet D (by rw [hDdef]; exact isUnit_iff_ne_zero.2 hD)
  set S := toBlocks₁₁ A' - toBlocks₁₂ A' * ⅟D * toBlocks₂₁ A'
  have hblk : A' = fromBlocks (toBlocks₁₁ A') (toBlocks₁₂ A') (toBlocks₂₁ A') D :=
    (fromBlocks_toBlocks _).symm
  have hdet : A.det = D.det * S.det := by
    rw [← det_submatrix_equiv_self e A, ← hA'def, hblk, det_fromBlocks₂₂]
  have hS : S.det ≠ 0 := by intro h0; apply hA; rw [hdet, h0, mul_zero]
  let : Invertible S := invertibleOfIsUnitDet S (isUnit_iff_ne_zero.2 hS)
  let : Invertible (fromBlocks (toBlocks₁₁ A') (toBlocks₁₂ A') (toBlocks₂₁ A') D) :=
    fromBlocks₂₂Invertible _ _ _ _
  have hinv : A⁻¹.submatrix e e = ⅟(fromBlocks (toBlocks₁₁ A') (toBlocks₁₂ A') (toBlocks₂₁ A') D) := by
    rw [← inv_submatrix_equiv, ← hA'def]
    conv_lhs => rw [hblk]
    exact (invOf_eq_nonsing_inv _).symm
  have h11 : A⁻¹.submatrix (fun x : {x // p x} => x.1) (fun x => x.1) = ⅟S := by
    have := congrArg toBlocks₁₁ hinv
    rw [invOf_fromBlocks₂₂_eq, toBlocks_fromBlocks₁₁] at this
    exact this
  rw [h11, invOf_eq_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv', hdet]
  have hDd : D.det ≠ 0 := by rw [hDdef]; exact hD
  field_simp
  rfl

/-- Determinants of principal submatrices along equivalent predicates agree. -/
theorem det_submatrix_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (p q : ι → Prop) [Fintype {x // p x}] [Fintype {x // q x}] (h : ∀ x, p x ↔ q x) :
    (A.submatrix (fun x : {x // p x} => x.1) (fun x : {x // p x} => x.1)).det =
      (A.submatrix (fun x : {x // q x} => x.1) (fun x : {x // q x} => x.1)).det := by
  rw [← det_submatrix_equiv_self (Equiv.subtypeEquivRight h)
    (A.submatrix (fun x : {x // q x} => x.1) (fun x : {x // q x} => x.1))]
  rfl

/-! ## The Cayley–Menger matrix -/

section Algebra

variable (ℓ : Finset (Fin (n + 1)) → ℝ)

theorem cmMatrix_transpose : (cmMatrix ℓ)ᵀ = cmMatrix ℓ := by
  ext x y
  rcases x with _ | a <;> rcases y with _ | b <;> simp [cmMatrix, transpose_apply, eq_comm,
    Finset.pair_comm]

theorem cmInv_symm (x y : Option (Fin (n + 1))) :
    (cmMatrix ℓ)⁻¹ x y = (cmMatrix ℓ)⁻¹ y x := by
  conv_lhs => rw [← cmMatrix_transpose ℓ, ← transpose_nonsing_inv]
  rfl

/-- The rows of the inverse Cayley–Menger matrix sum to zero over the vertices. -/
theorem cmInv_row_sum (i : Fin (n + 1)) : ∑ k, (cmMatrix ℓ)⁻¹ (some i) (some k) = 0 := by
  by_cases h : IsUnit (cmMatrix ℓ).det
  · have := congrFun (congrFun (nonsing_inv_mul (cmMatrix ℓ) h) (some i)) none
    rw [mul_apply, Fintype.sum_option] at this
    simpa [cmMatrix] using this
  · rw [nonsing_inv_apply_not_isUnit _ h]
    simp

theorem cmDet_univ : cmDet ℓ univ = (cmMatrix ℓ).det := by
  have h : ∀ x : Option (Fin (n + 1)), x ∈ insertNone (univ : Finset (Fin (n + 1))) := by
    intro x; rw [mem_insertNone]; simp
  rw [cmDet]
  exact det_submatrix_equiv_self (Equiv.subtypeUnivEquiv h) _

theorem cmDet_hinge (i j : Fin (n + 1)) :
    cmDet ℓ (univ \ {i, j}) = ((cmMatrix ℓ).submatrix
      (fun x : {x // ¬(x = some i ∨ x = some j)} => x.1)
      (fun x : {x // ¬(x = some i ∨ x = some j)} => x.1)).det := by
  rw [cmDet]
  have hpq : ∀ x : Option (Fin (n + 1)),
      x ∈ insertNone (univ \ {i, j}) ↔ ¬(x = some i ∨ x = some j) := by
    intro x
    rcases x with _ | a
    · simp
    · rw [mem_insertNone]; simp
  rw [← det_submatrix_equiv_self (Equiv.subtypeEquivRight hpq)]
  rfl

/-- The `2 × 2` principal minor of the inverse at two distinct vertices. -/
theorem det_cmInv_pair {i j : Fin (n + 1)} (hij : i ≠ j) :
    ((cmMatrix ℓ)⁻¹.submatrix (fun x : {x // x = some i ∨ x = some j} => x.1)
      (fun x : {x // x = some i ∨ x = some j} => x.1)).det =
      (cmMatrix ℓ)⁻¹ (some i) (some i) * (cmMatrix ℓ)⁻¹ (some j) (some j) -
        (cmMatrix ℓ)⁻¹ (some i) (some j) ^ 2 := by
  let e : Fin 2 ≃ {x : Option (Fin (n + 1)) // x = some i ∨ x = some j} :=
    { toFun := fun k => if k = 0 then ⟨some i, Or.inl rfl⟩ else ⟨some j, Or.inr rfl⟩
      invFun := fun x => if x.1 = some i then 0 else 1
      left_inv := fun k => by fin_cases k <;> simp [hij.symm]
      right_inv := fun x => by
        rcases x with ⟨x, rfl | rfl⟩ <;> simp [hij.symm] }
  rw [← det_submatrix_equiv_self e, det_fin_two]
  simp [e, cmInv_symm ℓ (some j) (some i), sq]

/-- **The hinge identity**: `X_ii X_jj - X_ij² = det Γ_hinge / det Γ`, `X = Γ⁻¹`. -/
theorem cmInv_minor {i j : Fin (n + 1)} (hij : i ≠ j) (hΓ : (cmMatrix ℓ).det ≠ 0)
    (hH : cmDet ℓ (univ \ {i, j}) ≠ 0) :
    (cmMatrix ℓ)⁻¹ (some i) (some i) * (cmMatrix ℓ)⁻¹ (some j) (some j) -
        (cmMatrix ℓ)⁻¹ (some i) (some j) ^ 2 = cmDet ℓ (univ \ {i, j}) / (cmMatrix ℓ).det := by
  rw [← det_cmInv_pair ℓ hij, cmDet_hinge]
  rw [cmDet_hinge] at hH
  exact det_inv_submatrix_compl _ _ hH hΓ

end Algebra

theorem card_hinge {i j : Fin (n + 1)} (hij : i ≠ j) : (univ \ {i, j}).card = n - 1 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  omega

/-! ## Derivatives -/

theorem differentiableAt_det {m : Type*} [Fintype m] [DecidableEq m] {M : ℝ → Matrix m m ℝ}
    {t : ℝ} (hM : ∀ a b, DifferentiableAt ℝ (fun τ => M τ a b) t) :
    DifferentiableAt ℝ (fun τ => (M τ).det) t := by
  simp only [det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ => hM _ _)

theorem differentiableAt_inv_apply {m : Type*} [Fintype m] [DecidableEq m]
    {M : ℝ → Matrix m m ℝ} {t : ℝ} (hM : ∀ a b, DifferentiableAt ℝ (fun τ => M τ a b) t)
    (hdet : (M t).det ≠ 0) (a b : m) :
    DifferentiableAt ℝ (fun τ => (M τ)⁻¹ a b) t := by
  have : (fun τ => (M τ)⁻¹ a b) = fun τ => (M τ).det⁻¹ * (M τ).adjugate a b := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  refine ((differentiableAt_det hM).inv hdet).mul ?_
  simp only [adjugate_apply]
  refine differentiableAt_det fun c d => ?_
  by_cases hc : c = b
  · simp only [updateRow_apply, hc, ite_true]
    exact differentiableAt_const _
  · simp only [updateRow_apply, hc, ite_false]
    exact hM c d

theorem differentiable_cmMatrix_apply (ℓ v : Finset (Fin (n + 1)) → ℝ)
    (x y : Option (Fin (n + 1))) :
    Differentiable ℝ (fun τ : ℝ => cmMatrix (ℓ + τ • v) x y) := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · by_cases hab : a = b
    · simp only [cmMatrix, of_apply, hab, ite_true]
      exact differentiable_const _
    · simp only [cmMatrix, of_apply, hab, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop

/-- The derivative of `arccos (f / √(g h))`, the shape of a dihedral angle in the entries of the
inverse Cayley–Menger matrix, where `g h - f² > 0`. -/
theorem hasDerivAt_arccos_ratio {f g h : ℝ → ℝ} {f' g' h' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) (hQ : 0 < g 0 * h 0 - f 0 ^ 2) :
    HasDerivAt (fun τ => arccos (f τ / √(g τ * h τ)))
      (-(f' - f 0 * (g' / g 0 + h' / h 0) / 2) / √(g 0 * h 0 - f 0 ^ 2)) 0 := by
  have hP : 0 < g 0 * h 0 := by nlinarith [sq_nonneg (f 0)]
  have hb : g 0 ≠ 0 := by rintro hb; rw [hb, zero_mul] at hP; exact lt_irrefl _ hP
  have hc : h 0 ≠ 0 := by rintro hc; rw [hc, mul_zero] at hP; exact lt_irrefl _ hP
  have hs : 0 < √(g 0 * h 0) := Real.sqrt_pos.2 hP
  have hsq := (hg.mul hh).sqrt hP.ne'
  have hr := hf.div hsq hs.ne'
  have hr2 : (f 0 / √(g 0 * h 0)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hP.le, div_lt_one hP]
    linarith
  have h1 : f 0 / √(g 0 * h 0) ≠ -1 := by
    intro h1; rw [h1] at hr2; norm_num at hr2
  have h2 : f 0 / √(g 0 * h 0) ≠ 1 := by
    intro h2; rw [h2] at hr2; norm_num at hr2
  have harc := (Real.hasDerivAt_arccos h1 h2).comp 0 hr
  refine harc.congr_deriv ?_
  have hQP : 1 - (f 0 / √(g 0 * h 0)) ^ 2 = (g 0 * h 0 - f 0 ^ 2) / (g 0 * h 0) := by
    rw [div_pow, Real.sq_sqrt hP.le]
    field_simp
  have hq : 0 < √(g 0 * h 0 - f 0 ^ 2) := Real.sqrt_pos.2 hQ
  rw [hQP, Real.sqrt_div' _ hP.le]
  have hss : √(g 0 * h 0) ^ 2 = g 0 * h 0 := Real.sq_sqrt hP.le
  simp only [Pi.mul_apply]
  field_simp
  rw [hss]

/-- `Σ_{i<j} (g i j + g j i) = Σ_{i,j} g i j - Σ_i g i i`. -/
theorem sum_Ioi_add_swap {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (g i j + g j i) = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have h1 : ∑ i, ∑ j ∈ Ioi i, g j i = ∑ j, ∑ i ∈ Iio j, g j i :=
    Finset.sum_comm' fun i j => by simp
  have h2 : ∀ i, ∑ j, g i j = ∑ j ∈ Iio i, g i j + g i i + ∑ j ∈ Ioi i, g i j := by
    intro i
    have hu : (univ : Finset (Fin m)) = Iio i ∪ insert i (Ioi i) := by
      ext j; simp only [mem_univ, mem_union, mem_Iio, mem_insert, mem_Ioi, true_iff]
      rcases lt_trichotomy j i with h | h | h <;> simp [h]
    have hd : Disjoint (Iio i) (insert i (Ioi i)) := by
      rw [Finset.disjoint_left]; intro j hj hj'
      simp only [mem_Iio] at hj; simp only [mem_insert, mem_Ioi] at hj'
      rcases hj' with h | h
      · exact lt_irrefl _ (h ▸ hj)
      · exact lt_asymm hj h
    rw [hu, sum_union hd, sum_insert (by simp)]
    ring
  simp only [sum_add_distrib, h1]
  rw [Finset.sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_add_distrib]
  ring

/-- The algebra behind Schläfli's identity: for symmetric `X, Y` whose rows sum to zero, with
nonzero diagonal of `X`, `Σ_{i<j} (Y_ij - ½ X_ij (Y_ii / X_ii + Y_jj / X_jj)) = 0`. -/
theorem sum_schlaefli_terms {m : ℕ} (X Y : Fin m → Fin m → ℝ) (hXs : ∀ i j, X i j = X j i)
    (hYs : ∀ i j, Y i j = Y j i) (hX : ∀ i, ∑ k, X i k = 0) (hY : ∀ i, ∑ k, Y i k = 0)
    (hX0 : ∀ i, X i i ≠ 0) :
    ∑ i, ∑ j ∈ Ioi i, (Y i j - X i j * (Y i i / X i i + Y j j / X j j) / 2) = 0 := by
  have e1 := sum_Ioi_add_swap Y
  have e2 := sum_Ioi_add_swap (fun i j => X i j * (Y i i / X i i))
  simp only [← hYs _ _] at e1
  have hz : ∑ i, ∑ j, X i j * (Y i i / X i i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, hX i, zero_mul]
  have hd : ∑ i, X i i * (Y i i / X i i) = ∑ i, Y i i :=
    Finset.sum_congr rfl fun i _ => by field_simp [hX0 i]
  have hY0 : ∑ i, ∑ j, Y i j = 0 := Finset.sum_eq_zero fun i _ => hY i
  rw [hz, hd, zero_sub] at e2
  rw [hY0, zero_sub] at e1
  have e2' : ∑ i, ∑ j ∈ Ioi i, X i j * (Y i i / X i i + Y j j / X j j) = -∑ i, Y i i := by
    rw [← e2]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hXs j i]; ring
  have e1' : ∑ i, ∑ j ∈ Ioi i, Y i j = -(∑ i, Y i i) / 2 := by
    have : ∑ i, ∑ j ∈ Ioi i, (Y i j + Y i j) = 2 * ∑ i, ∑ j ∈ Ioi i, Y i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsplit : ∑ i, ∑ j ∈ Ioi i, (Y i j - X i j * (Y i i / X i i + Y j j / X j j) / 2) =
      ∑ i, ∑ j ∈ Ioi i, Y i j -
        (1 / 2) * ∑ i, ∑ j ∈ Ioi i, X i j * (Y i i / X i i + Y j j / X j j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, e1', e2']
  ring

/-- **Schläfli's identity for an `n`-simplex** (Dittrich–Freidel–Speziale, eq. (8)). At a
non-degenerate `n`-simplex, for every direction `v` of change of the edge lengths,
`Σ_{i<j} V_ij dθ_ij = 0`: the derivative at `τ = 0` of `Σ_{i<j} V_ij θ_ij(ℓ + τ v)` (hinge volumes
held fixed, angles varying) vanishes. -/
theorem schlaefli_simplex (ℓ v : Finset (Fin (n + 1)) → ℝ) (h : Nondeg ℓ) :
    HasDerivAt (fun τ : ℝ => ∑ i, ∑ j ∈ Ioi i, hingeVolume ℓ i j * dihedral (ℓ + τ • v) i j) 0 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hI : ∀ i : Fin 1, Ioi i = ∅ := by decide
    simp only [hI, sum_empty]
    exact hasDerivAt_const _ _
  -- the simplex: `det Γ ≠ 0`, with the sign of `(-1)^{n+1}`
  have hU := h univ (by rw [card_univ, Fintype.card_fin]; omega)
  rw [volSq, cmDet_univ, card_univ, Fintype.card_fin] at hU
  have hsgn : 0 < (-1) ^ (n + 1) * (cmMatrix ℓ).det :=
    (div_pos_iff_of_pos_right (by positivity)).1 hU
  have hdet : (cmMatrix ℓ).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsgn; exact lt_irrefl _ hsgn
  -- the constant `κ` with `V_ij² = κ (X_ii X_jj - X_ij²)`
  set c : ℝ := 2 ^ (n - 1 - 1) * ((n - 1 - 1).factorial : ℝ) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set κ : ℝ := (-1) ^ (n - 1) * (cmMatrix ℓ).det / c with hκ
  have hκpos : 0 < κ := by
    have : (-1 : ℝ) ^ (n - 1) = (-1) ^ (n + 1) := by
      rw [show n + 1 = n - 1 + 2 by omega, pow_add]; norm_num
    rw [hκ, this]; exact div_pos hsgn hcpos
  set X := (cmMatrix ℓ)⁻¹ with hX
  have hQ : ∀ i j : Fin (n + 1), i ≠ j →
      0 < X (some i) (some i) * X (some j) (some j) - X (some i) (some j) ^ 2 ∧
      hingeVolume ℓ i j =
        √κ * √(X (some i) (some i) * X (some j) (some j) - X (some i) (some j) ^ 2) := by
    intro i j hij
    have hH := h (univ \ {i, j}) (by rw [card_hinge hij])
    have hHd : cmDet ℓ (univ \ {i, j}) ≠ 0 := by
      intro h0; rw [volSq, h0] at hH; simp at hH
    have hm := cmInv_minor ℓ hij hdet hHd
    have hvol : volSq ℓ (univ \ {i, j}) =
        κ * (X (some i) (some i) * X (some j) (some j) - X (some i) (some j) ^ 2) := by
      rw [hX, hm, volSq, card_hinge hij, hκ, hc]
      field_simp
    have hQpos : 0 < X (some i) (some i) * X (some j) (some j) - X (some i) (some j) ^ 2 := by
      rw [hvol] at hH; exact (pos_iff_pos_of_mul_pos hH).1 hκpos
    refine ⟨hQpos, ?_⟩
    rw [hingeVolume, faceVolume, hvol, Real.sqrt_mul hκpos.le]
  -- the derivatives `Y` of the entries of `X` along the line
  have h0 : ℓ + (0 : ℝ) • v = ℓ := by simp
  have hM : ∀ a b, DifferentiableAt ℝ (fun τ : ℝ => cmMatrix (ℓ + τ • v) a b) 0 :=
    fun a b => differentiable_cmMatrix_apply ℓ v a b 0
  have hdet0 : (cmMatrix (ℓ + (0 : ℝ) • v)).det ≠ 0 := by rw [h0]; exact hdet
  set Y : Option (Fin (n + 1)) → Option (Fin (n + 1)) → ℝ :=
    fun a b => deriv (fun τ : ℝ => (cmMatrix (ℓ + τ • v))⁻¹ a b) 0 with hY
  have hXd : ∀ a b, HasDerivAt (fun τ : ℝ => (cmMatrix (ℓ + τ • v))⁻¹ a b) (Y a b) 0 :=
    fun a b => (differentiableAt_inv_apply hM hdet0 a b).hasDerivAt
  have hYrow : ∀ i, ∑ k, Y (some i) (some k) = 0 := by
    intro i
    have hs := HasDerivAt.fun_sum (u := univ) fun k _ => hXd (some i) (some k)
    have hcst : (fun τ : ℝ => ∑ k ∈ univ, (cmMatrix (ℓ + τ • v))⁻¹ (some i) (some k)) =
        fun _ => 0 := funext fun τ => cmInv_row_sum _ i
    rw [hcst] at hs
    exact hs.unique (hasDerivAt_const _ _)
  have hYsym : ∀ a b, Y a b = Y b a := by
    intro a b
    simp only [hY]
    congr 1
    funext τ
    exact cmInv_symm _ a b
  -- one hinge
  have hterm : ∀ i j : Fin (n + 1), i ≠ j →
      HasDerivAt (fun τ : ℝ => hingeVolume ℓ i j * dihedral (ℓ + τ • v) i j)
        (-√κ * (Y (some i) (some j) - X (some i) (some j) *
          (Y (some i) (some i) / X (some i) (some i) +
            Y (some j) (some j) / X (some j) (some j)) / 2)) 0 := by
    intro i j hij
    obtain ⟨hQp, hV⟩ := hQ i j hij
    have hd := hasDerivAt_arccos_ratio (hXd (some i) (some j)) (hXd (some i) (some i))
      (hXd (some j) (some j)) (by rw [h0]; exact hQp)
    have hd' := hd.const_mul (hingeVolume ℓ i j)
    refine hd'.congr_deriv ?_
    rw [h0, hV, ← hX]
    have hq : 0 < √(X (some i) (some i) * X (some j) (some j) - X (some i) (some j) ^ 2) :=
      Real.sqrt_pos.2 hQp
    field_simp
  have hsum := HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := Ioi i) fun j hj => hterm i j (ne_of_lt (mem_Ioi.1 hj))
  refine hsum.congr_deriv ?_
  simp only [← Finset.mul_sum]
  have hX0 : ∀ i : Fin (n + 1), X (some i) (some i) ≠ 0 := by
    intro i
    set j : Fin (n + 1) := if i = 0 then Fin.last n else 0
    have hij : i ≠ j := by
      by_cases hi : i = 0
      · simp only [j, hi, ite_true]
        intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      · simp only [j, hi, ite_false]; exact hi
    have hQp := (hQ i j hij).1
    intro h0'
    rw [h0', zero_mul, zero_sub] at hQp
    nlinarith [sq_nonneg (X (some i) (some j))]
  rw [sum_schlaefli_terms (fun i j => X (some i) (some j)) (fun i j => Y (some i) (some j))
    (fun i j => cmInv_symm ℓ _ _) (fun i j => hYsym _ _) (fun i => cmInv_row_sum ℓ i) hYrow hX0]
  ring

/-! ## The regular simplex: non-vacuity and known angles -/

/-- `det (J - I) = (-1)^m (1 - m)` for the `m × m` matrix with zero diagonal and ones elsewhere. -/
theorem det_ones_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (of fun x y : ι => if x = y then (0 : ℝ) else 1).det =
      (-1) ^ Fintype.card ι * (1 - Fintype.card ι) := by
  have : (of fun x y : ι => if x = y then (0 : ℝ) else 1) =
      -(1 + replicateCol Unit (fun _ : ι => (-1 : ℝ)) * replicateRow Unit (fun _ : ι => (1 : ℝ))) := by
    ext x y
    by_cases hxy : x = y <;> simp [one_apply, mul_apply, hxy]
  rw [this, det_neg, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  ring

/-- With all edge lengths `1`, the Cayley–Menger matrix is `J - I`. -/
theorem cmMatrix_unit :
    cmMatrix (n := n) (fun _ => 1) = of fun x y => if x = y then (0 : ℝ) else 1 := by
  ext x y
  rcases x with _ | a <;> rcases y with _ | b <;> simp [cmMatrix]

theorem cmDet_unit (S : Finset (Fin (n + 1))) :
    cmDet (fun _ => 1) S = (-1) ^ S.card * S.card := by
  rw [cmDet, cmMatrix_unit]
  have : ((of fun x y : Option (Fin (n + 1)) => if x = y then (0 : ℝ) else 1).submatrix
      (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))
      (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))) =
      of fun x y : (insertNone S : Finset (Option (Fin (n + 1)))) =>
        if x = y then (0 : ℝ) else 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [submatrix_apply, of_apply, Subtype.mk.injEq]
  rw [this, det_ones_sub_one, Fintype.card_coe, card_insertNone]
  push_cast
  ring

/-- **Non-vacuity**: the regular `n`-simplex with unit edges is non-degenerate, `n ≥ 2`. -/
theorem nondeg_unit (hn : 2 ≤ n) : Nondeg (n := n) (fun _ => 1) := by
  intro S hS
  have hk : 1 ≤ S.card := by omega
  rw [volSq, cmDet_unit, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  apply div_pos
  · exact_mod_cast hk
  · positivity

/-- **The dihedral angle of the regular `n`-simplex** is `arccos (1/n)`. -/
theorem dihedral_unit (hn : 1 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    dihedral (fun _ => 1) i j = arccos (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (cmMatrix (n := n) (fun _ => 1))⁻¹ =
      of fun x y => (1 / (n + 1) : ℝ) - if x = y then 1 else 0 := by
    apply inv_eq_left_inv
    rw [cmMatrix_unit]
    ext x z
    have hsplit : ∀ y : Option (Fin (n + 1)), ((1 / (n + 1) : ℝ) - if x = y then 1 else 0) *
        (if y = z then 0 else 1) = (1 / (n + 1) : ℝ) - (1 / (n + 1) : ℝ) * (if y = z then 1 else 0)
          - (if x = y then 1 else 0) + (if x = y then 1 else 0) * (if y = z then 1 else 0) := by
      intro y; split_ifs <;> ring
    simp only [mul_apply, of_apply, hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul,
      one_apply, mul_ite, mul_one, mul_zero]
    push_cast
    field_simp
    split_ifs <;> ring
  have hne : (some i : Option (Fin (n + 1))) ≠ some j := by simpa using hij
  rw [dihedral, hinv]
  simp only [of_apply, hne, ite_false, ite_true, sub_zero]
  congr 1
  have h1 : (1 / (n + 1 : ℝ) - 1) * (1 / (n + 1) - 1) = (n / (n + 1)) ^ 2 := by
    field_simp; ring
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

example : dihedral (n := 2) (fun _ => 1) 0 1 = π / 3 := by
  rw [dihedral_unit (by norm_num) (by decide)]
  rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = cos (π / 3) by rw [Real.cos_pi_div_three]; norm_num]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

example : dihedral (n := 3) (fun _ => 1) 0 1 = arccos (1 / 3) := by
  rw [dihedral_unit (by norm_num) (by decide)]
  norm_num

example : dihedral (n := 4) (fun _ => 1) 0 1 = arccos (1 / 4) := by
  rw [dihedral_unit (by norm_num) (by decide)]
  norm_num

example : Nondeg (n := 3) (fun _ => 1) := nondeg_unit (by norm_num)

example : Nondeg (n := 4) (fun _ => 1) := nondeg_unit (by norm_num)

end Lightlike.Regge.Simplex
