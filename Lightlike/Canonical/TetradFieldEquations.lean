import Lightlike.Canonical.Holst

/-!
# Lorentz connections, the connection equation and critical points of tetrad actions

On a chart `ℝ⁴`, for a frame field (tetrad) `e` (entries `e^I_μ`, row `I` internal, column `μ` spacetime) with inverse
`f = e⁻¹` (`f^μ_I = e^μ_I`), the internal metric `η = diag(−1, 1, 1, 1)` and a matrix-valued connection `ω` (entries
`ω_μ^I_J`), this file sets up the objects in which the field equations of the Palatini and Holst actions
(`palatiniDensity`, `holstDensity` of `Lightlike/Canonical/Holst.lean`) are stated:

* `IsLorentzMat M`: `M ∈ so(1, 3)`, i.e. `M_{IJ} = η_{IK} M^K_J` is antisymmetric; `IsLorentzConn ω U`: every `ω_μ` is,
  on `U`. In Holst, arXiv:gr-qc/9511026, eq. (1), p. 1, the connection `A_α^{IJ}` is antisymmetric in `IJ` by
  definition: it is a Lorentz connection.
* `tetradBivector e y α β I J = det e · (e^{αI} e^{βJ} − e^{αJ} e^{βI})`, `e^{αI} = e^α_K η^{KI}`: the densitized
  bivector of the tetrad, and `connEq e ω x β I J = Σ_α D_α (tetradBivector)^{αβIJ}` with
  `D_α V^{IJ} = ∂_α V^{IJ} + ω_α^I_K V^{KJ} + ω_α^J_K V^{IK}`: the **connection equation** of Holst (between eqs. (2)
  and (3), p. 2), `D_α (e e^{α[I} e^{βJ]}) = 0`, up to the factor `2` of the antisymmetrization. No Christoffel symbols
  appear: for a density antisymmetric in `αβ` the covariant divergence in `α` equals the coordinate one (torsion-free
  connection on spacetime indices).
* `IsActionCritical L e ω U`: `(e, ω)` is a **critical point of the action with density `L`** on the open set `U`: for
  every smooth variation `(δe, δω)` with `δω` Lorentz-valued and compact support in a compact `T ⊆ U`,
  `d/dt ∫_T L(e + t δe, ω + t δω) = 0` at `t = 0` (the same form as `Lightlike.IsEHCritical` of
  `Lightlike/Spacetime/VariationCritical.lean`). The field equations of an action are defined this way, not by
  hand-written Euler–Lagrange expressions.

Results: for a smooth tetrad with nonzero determinant on an open `U`, `g = eᵀ η e` is a coordinate metric on `U`
(`isCoordMetric_tetradMetric`); the tetrad (spin) connection `tetradConn e g` of `Lightlike/Canonical/Tetrad.lean` is a
Lorentz connection (`tetradConn_isLorentzConn`), from the metric compatibility of the Christoffel symbols in matrix form
(`pdMat_metric`). Trust checks: the rotation generator `rotL12` is in `so(1, 3)` and the identity is not; the
connection equation holds for the flat tetrad with `ω = 0` and fails for the flat tetrad with the constant rotation
connection (`connEq_flat_zero`, `connEq_flat_rotL12`).
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Lightlike.Canonical

/-- `M` lies in the **Lorentz algebra** `so(1, 3)`: `η M` is antisymmetric, i.e. `M_{IJ} = η_{IK} M^K_J = −M_{JI}`. -/
def IsLorentzMat (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (etaI * M)ᵀ = -(etaI * M)

/-- `ω` is a **Lorentz connection on `U`**: every component `ω_μ(y)`, `y ∈ U`, lies in `so(1, 3)`. -/
def IsLorentzConn (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ y ∈ U, ∀ μ, IsLorentzMat (om y μ)

/-- The **densitized bivector of a tetrad**, `det e · (e^{αI} e^{βJ} − e^{αJ} e^{βI})` with `e^{αI} = e^α_K η^{KI}`
(`(e⁻¹ η)_{αI}`). -/
def tetradBivector (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 4 → ℝ) (α β I J : Fin 4) : ℝ :=
  (e y).det * (((e y)⁻¹ * etaI) α I * ((e y)⁻¹ * etaI) β J - ((e y)⁻¹ * etaI) α J * ((e y)⁻¹ * etaI) β I)

/-- **The connection equation** (Holst, arXiv:gr-qc/9511026, p. 2, `D_α (e e^{α[I} e^{βJ]}) = 0`, here without the
factor `½` of the antisymmetrization): `Σ_α (∂_α X^{αβIJ} + ω_α^I_K X^{αβKJ} + ω_α^J_K X^{αβIK})` with
`X = tetradBivector e`. -/
def connEq (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (β I J : Fin 4) : ℝ :=
  ∑ α, (Lightlike.pd α (fun y => tetradBivector e y α β I J) x +
    ∑ K, (om x α I K * tetradBivector e x α β K J + om x α J K * tetradBivector e x α β I K))

/-- **`(e, ω)` is a critical point of the action with density `L` on `U`**: for every smooth variation `(δe, δω)`
with `δω` Lorentz-valued, and every compact `T ⊆ U` containing the supports of `δe` and `δω`, the derivative of
`t ↦ ∫_T L(e + t δe, ω + t δω)` at `t = 0` is `0`. -/
def IsActionCritical
    (L : ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) → ((Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) →
      (Fin 4 → ℝ) → ℝ)
    (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ (de : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (dom : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun y => de y i j)) → (∀ μ i j, ContDiff ℝ ∞ (fun y => dom y μ i j)) →
    (∀ y μ, IsLorentzMat (dom y μ)) →
    ∀ {T : Set (Fin 4 → ℝ)}, IsCompact T → T ⊆ U →
      (∀ i j, tsupport (fun y => de y i j) ⊆ T) → (∀ μ i j, tsupport (fun y => dom y μ i j) ⊆ T) →
      HasDerivAt (fun t : ℝ => ∫ x in T, L (fun y => e y + t • de y) (fun y μ => om y μ + t • dom y μ) x) 0 0

/-! ## The metric of a tetrad -/

/-- `det η = −1`. -/
lemma det_etaI : etaI.det = -1 := by
  simp [etaI, Lightlike.eta, Matrix.det_diagonal, Lightlike.etaDiag]

/-- `ηᵀ = η`. -/
lemma etaI_transpose : etaIᵀ = etaI := Lightlike.eta_transpose 4

variable {e g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ}

/-- **The metric `g = eᵀ η e` of a smooth tetrad with nonzero determinant on an open `U` is a coordinate metric on
`U`** (smooth, symmetric, `det g = −(det e)² ≠ 0`). -/
theorem isCoordMetric_tetradMetric (hU : IsOpen U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) : Lightlike.IsCoordMetric (fun y => (e y)ᵀ * etaI * e y) U where
  isOpen := hU
  symm y _ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, etaI_transpose, Matrix.mul_assoc]
  isUnit_det y hy := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_etaI]
    exact isUnit_iff_ne_zero.2 (by have := hdet y hy; simp [this])
  smooth i j := by
    have hf : (fun y => ((e y)ᵀ * etaI * e y) i j) = fun y => ∑ l, (∑ k, e y k i * etaI k l) * e y l j := by
      funext y; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hf]
    exact ContDiffOn.sum fun l _ =>
      (ContDiffOn.sum fun k _ => (he k i).mul contDiffOn_const).mul (he l j)

/-- `e` is a tetrad of its own metric `eᵀ η e`. -/
lemma isTetrad_tetradMetric : IsTetrad e (fun y => (e y)ᵀ * etaI * e y) U := fun _ _ => rfl

/-! ## Metric compatibility in matrix form and the Lorentz property of the tetrad connection -/

/-- **Metric compatibility in matrix form**: `∂_μ g = g Γ_μ + (g Γ_μ)ᵀ` on `U`, with `(Γ_μ)^ρ_σ = Γ^ρ_{μσ}`
(`chrMat`); entrywise `∂_μ g_{ρσ} = Γ_{ρμσ} + Γ_{σμρ}` (`IsCoordMetric.pd_eq_christoffelFirst`). -/
lemma pdMat_metric (hg : Lightlike.IsCoordMetric g U) (hx : x ∈ U) (μ : Fin 4) :
    pdMat μ g x = g x * chrMat g x μ + (g x * chrMat g x μ)ᵀ := by
  ext ρ σ
  simp only [pdMat, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, chrMat]
  rw [hg.lower_christoffel hx ρ μ σ, hg.lower_christoffel hx σ μ ρ]
  exact hg.pd_eq_christoffelFirst hx μ ρ σ

/-- `∂_μ` commutes with the transpose. -/
lemma pdMat_transpose (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    pdMat μ (fun y => (A y)ᵀ) x = (pdMat μ A x)ᵀ := by
  ext i j; rfl

/-- **The tetrad connection is a Lorentz connection**: for a smooth tetrad `e` with nonzero determinant of a
coordinate metric `g` on the open `U`, `η ω_μ` is antisymmetric for `ω = tetradConn e g`. Proof: with `f = e⁻¹`,
`η e = fᵀ g`, so `η ω_μ = fᵀ g (∂_μ f + Γ_μ f)`, and the sum with its transpose is `∂_μ (fᵀ g f) = ∂_μ η = 0` by
metric compatibility (`pdMat_metric`). -/
theorem tetradConn_isLorentzConn (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U) :
    IsLorentzConn (tetradConn e g) U := by
  intro x hx μ
  have hU := hg.isOpen
  have hfs : ∀ i j, ContDiffOn ℝ ∞ (fun y => (e y)⁻¹ i j) U := Lightlike.contDiffOn_inv_entry he hdet
  have dF : ∀ i j, DifferentiableAt ℝ (fun y => (e y)⁻¹ i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (hfs i j) hU hx
  have dFt : ∀ i j, DifferentiableAt ℝ (fun y => ((e y)⁻¹)ᵀ i j) x := fun i j => dF j i
  have dG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (hg.smooth i j) hU hx
  have dFtG : ∀ i j, DifferentiableAt ℝ (fun y => (((e y)⁻¹)ᵀ * g y) i j) x := fun i j => by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (dFt i k).mul (dG k j)
  set E := e x with hE
  set f := E⁻¹ with hf
  set G := g x with hG
  set P := pdMat μ (fun z => (e z)⁻¹) x with hP
  set Γ := chrMat g x μ with hΓ
  have hu : IsUnit E.det := isUnit_iff_ne_zero.2 (hdet x hx)
  have hEf : E * f = 1 := Matrix.mul_nonsing_inv _ hu
  have hfE : fᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul, hEf, Matrix.transpose_one]
  have hGx : G = Eᵀ * etaI * E := (hT x hx).symm
  have hGs : Gᵀ = G := hg.symm x hx
  have hηE : etaI * E = fᵀ * G := by
    rw [hGx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hfE, Matrix.one_mul]
  -- `fᵀ g f = η` near `x`, so its derivative vanishes
  have hconst : ∀ᶠ y in nhds x, ((e y)⁻¹)ᵀ * g y * (e y)⁻¹ = etaI := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have huy : IsUnit (e y).det := isUnit_iff_ne_zero.2 (hdet y hy)
    rw [← hT y hy]
    have h1 : ((e y)⁻¹)ᵀ * (e y)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ huy, Matrix.transpose_one]
    have h2 : e y * (e y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ huy
    calc ((e y)⁻¹)ᵀ * ((e y)ᵀ * etaI * e y) * (e y)⁻¹
        = (((e y)⁻¹)ᵀ * (e y)ᵀ) * etaI * (e y * (e y)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = etaI := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have h0 := pdMat_eventually_const hconst μ
  rw [pdMat_mul dFtG dF, pdMat_mul dFt dG, pdMat_transpose, pdMat_metric hg hx] at h0
  rw [← hP, ← hG, ← hΓ, ← hf] at h0
  -- `h0 : (Pᵀ G + fᵀ (G Γ + (G Γ)ᵀ)) f + fᵀ G P = 0`
  show (etaI * tetradConn e g x μ)ᵀ = -(etaI * tetradConn e g x μ)
  have hω : etaI * tetradConn e g x μ = fᵀ * G * (P + Γ * f) := by
    simp only [tetradConn]
    rw [← hE, ← hf, ← hP, ← hΓ, ← Matrix.mul_assoc, hηE]
  rw [hω]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs,
    Matrix.transpose_add, Matrix.transpose_mul]
  rw [Matrix.transpose_mul, hGs] at h0
  rw [eq_neg_iff_add_eq_zero]
  calc (Pᵀ + fᵀ * Γᵀ) * (G * f) + fᵀ * G * (P + Γ * f)
      = (Pᵀ * G + fᵀ * (G * Γ + Γᵀ * G)) * f + fᵀ * G * P := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 0 := h0

/-! ## Trust checks -/

/-- The rotation generator `L₁₂` lies in `so(1, 3)`. -/
theorem isLorentzMat_rotL12 : IsLorentzMat rotL12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotL12, etaI, Lightlike.eta, Lightlike.etaDiag, Matrix.mul_apply, Matrix.single_apply]

/-- The identity does not lie in `so(1, 3)` (`η` is not antisymmetric). -/
theorem not_isLorentzMat_one : ¬ IsLorentzMat 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [etaI, Lightlike.eta, Lightlike.etaDiag] at this
  norm_num at this

/-- The densitized bivector of the flat tetrad `e = 1`: `η^{αI} η^{βJ} − η^{αJ} η^{βI}`. -/
lemma tetradBivector_one (y : Fin 4 → ℝ) (α β I J : Fin 4) :
    tetradBivector (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) y α β I J =
      etaI α I * etaI β J - etaI α J * etaI β I := by
  simp [tetradBivector]

/-- **The connection equation holds for the flat tetrad with the zero connection.** -/
theorem connEq_flat_zero (x : Fin 4 → ℝ) (β I J : Fin 4) :
    connEq (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => 0) x β I J = 0 := by
  simp only [connEq, tetradBivector_one, Matrix.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]
  simp [Lightlike.pd_const]

/-- **The connection equation fails for the flat tetrad with the constant rotation connection** `ω_α = L₁₂`: its
`(β, I, J) = (2, 1, 0)` component is `1`. -/
theorem connEq_flat_rotL12 (x : Fin 4 → ℝ) :
    connEq (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ _ => rotL12) x 2 1 0 = 1 := by
  simp only [connEq, tetradBivector_one, Lightlike.pd_const, zero_add]
  simp [rotL12, etaI, Lightlike.eta, Lightlike.etaDiag, Fin.sum_univ_four, Matrix.single_apply]

end Lightlike.Canonical
