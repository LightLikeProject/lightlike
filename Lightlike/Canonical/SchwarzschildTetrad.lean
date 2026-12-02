import Lightlike.Canonical.HolstFieldEquations
import Lightlike.GR.Schwarzschild

/-!
# The Schwarzschild tetrad solves the Palatini and Holst field equations

On the exterior Schwarzschild domain `schU M` (`r > 2M`, `0 < θ < π`, `M > 0`), the diagonal tetrad
`e = diag(√f, 1/√f, r, r sin θ)` with `f = 1 − 2M/r` (`schTetrad`) is smooth with nonzero determinant and
satisfies
`eᵀ η e = g` for the Schwarzschild metric (`isTetrad_sch`). Its tetrad connection is smooth (`contDiffOn_tetradConn`,
for every smooth non-degenerate tetrad of a coordinate metric) and Lorentz-valued, so by `holst_critical_iff` and
`palatini_critical_iff`, with the vacuum equations `sch_isVacuumSolution`, the pair `(e, ω(e))` is a critical point
of the Holst action for every real `γ` (`sch_holst_critical`) and of the Palatini action (`sch_palatini_critical`).

**Wrong-input control.** The same tetrad with the zero connection is not a critical point of either action
(`not_sch_holst_critical_zero`, `not_sch_palatini_critical_zero`): the component `(ω_θ)^2_1` of the tetrad connection
is `√f ≠ 0` (`tetradConn_sch_θ21`).
-/

open Matrix Real
open scoped ContDiff

noncomputable section

namespace Lightlike.Canonical

/-! ## Smoothness of the tetrad connection -/

/-- **The tetrad connection of a smooth non-degenerate tetrad of a coordinate metric is smooth** on the domain. -/
theorem contDiffOn_tetradConn {e g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
    (hg : Lightlike.IsCoordMetric g U) (μ i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => tetradConn e g y μ i j) U := by
  have hf := Lightlike.contDiffOn_inv_entry he hdet
  simp only [tetradConn, Matrix.mul_apply, Matrix.add_apply, pdMat, chrMat, Matrix.of_apply]
  refine ContDiffOn.sum fun k _ => (he i k).mul ?_
  refine (Lightlike.contDiffOn_pd (hf k j) hg.isOpen μ).add (ContDiffOn.sum fun l _ => ?_)
  exact (Lightlike.contDiffOn_christoffel hg k μ l).mul (hf l j)

/-! ## The Schwarzschild tetrad -/

variable (M : ℝ)

/-- The **Schwarzschild tetrad** `diag(√f, 1/√f, r, r sin θ)`, `f = 1 − 2M/r`, in the coordinates
`(t, r, θ, φ) = (y 0, y 1, y 2, y 3)`. -/
def schTetrad : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
  diagonal ![√(1 - 2 * M / y 1), (√(1 - 2 * M / y 1))⁻¹, y 1, y 1 * sin (y 2)]

variable {M}

lemma sch_f_pos (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) : 0 < 1 - 2 * M / y 1 := by
  have hr : 0 < y 1 := by linarith [hy.1]
  rw [sub_pos, div_lt_one hr]; exact hy.1

lemma sch_r_pos (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) : 0 < y 1 := by
  linarith [hy.1]

lemma sch_sin_pos {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) : 0 < sin (y 2) :=
  sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2

/-- The diagonal entries of the Schwarzschild tetrad are nonzero on the exterior domain. -/
lemma schTetrad_diag_ne (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) (i : Fin 4) :
    (![√(1 - 2 * M / y 1), (√(1 - 2 * M / y 1))⁻¹, y 1, y 1 * sin (y 2)] : Fin 4 → ℝ) i ≠ 0 := by
  have hsq : 0 < √(1 - 2 * M / y 1) := Real.sqrt_pos.mpr (sch_f_pos hM hy)
  have hr := sch_r_pos hM hy
  have hs := sch_sin_pos hy
  fin_cases i
  · exact hsq.ne'
  · exact (inv_pos.mpr hsq).ne'
  · exact hr.ne'
  · exact (mul_pos hr hs).ne'

/-- The Schwarzschild tetrad has nonzero determinant on the exterior domain. -/
theorem schTetrad_det_ne (hM : 0 < M) : ∀ y ∈ Lightlike.schU M, (schTetrad M y).det ≠ 0 := fun y hy => by
  rw [schTetrad, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => schTetrad_diag_ne hM hy i

/-- **The Schwarzschild tetrad is a tetrad of the Schwarzschild metric**: `eᵀ η e = g` on the exterior domain. -/
theorem isTetrad_sch (hM : 0 < M) : IsTetrad (schTetrad M) (Lightlike.schMetric M) (Lightlike.schU M) := by
  intro y hy
  have hf := sch_f_pos hM hy
  have hmul : √(1 - 2 * M / y 1) * √(1 - 2 * M / y 1) = 1 - 2 * M / y 1 := Real.mul_self_sqrt hf.le
  rw [schTetrad, diagonal_transpose, etaI, Lightlike.eta, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [Lightlike.schMetric]
  congr 1
  ext i
  fin_cases i
  · simp only [Lightlike.schD, Lightlike.etaDiag]; simp [hmul]
  · simp only [Lightlike.schD, Lightlike.etaDiag]; simp [← mul_inv, hmul]
  · simp [Lightlike.schD, Lightlike.etaDiag]; ring
  · simp [Lightlike.schD, Lightlike.etaDiag]; ring

/-- The Schwarzschild tetrad is smooth on the exterior domain. -/
theorem contDiffOn_schTetrad (hM : 0 < M) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => schTetrad M y i j) (Lightlike.schU M) := by
  have hr : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => y 1) (Lightlike.schU M) :=
    (by fun_prop : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => y 1).contDiffOn
  have hθ : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 2) := by fun_prop
  have hr0 : ∀ y ∈ Lightlike.schU M, y 1 ≠ 0 := fun y hy => (sch_r_pos hM hy).ne'
  have hfs : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => 1 - 2 * M / y 1) (Lightlike.schU M) :=
    contDiffOn_const.sub (contDiffOn_const.div hr hr0)
  have hsq : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => √(1 - 2 * M / y 1)) (Lightlike.schU M) :=
    hfs.sqrt fun y hy => (sch_f_pos hM hy).ne'
  have hsq0 : ∀ y ∈ Lightlike.schU M, √(1 - 2 * M / y 1) ≠ 0 := fun y hy =>
    (Real.sqrt_pos.mpr (sch_f_pos hM hy)).ne'
  by_cases hij : i = j
  · subst hij
    simp only [schTetrad, diagonal_apply_eq]
    fin_cases i
    · exact hsq
    · exact hsq.inv hsq0
    · exact hr
    · exact hr.mul (Real.contDiff_sin.comp hθ).contDiffOn
  · simp only [schTetrad, diagonal_apply_ne _ hij]
    exact contDiffOn_const

/-! ## The field equations -/

/-- **The Schwarzschild tetrad with its tetrad connection is a critical point of the Holst action**, for every real
`γ`, on the exterior domain (`M > 0`). -/
theorem sch_holst_critical (hM : 0 < M) (γ : ℝ) :
    IsActionCritical (holstDensity γ) (schTetrad M) (tetradConn (schTetrad M) (Lightlike.schMetric M))
      (Lightlike.schU M) := by
  have hg := Lightlike.isCoordMetric_sch M hM
  have he := contDiffOn_schTetrad hM
  have hdet := schTetrad_det_ne hM
  have hT := isTetrad_sch hM
  refine (holst_critical_iff he hdet hg hT (contDiffOn_tetradConn he hdet hg)
    (tetradConn_isLorentzConn he hdet hg hT) γ).2 ⟨fun _ _ _ => rfl, ?_⟩
  exact (Lightlike.vacuum_iff_ricci_eq_zero (by norm_num) hg).1 (Lightlike.sch_isVacuumSolution M hM)

/-- **The Schwarzschild tetrad with its tetrad connection is a critical point of the Palatini action** on the
exterior domain (`M > 0`). -/
theorem sch_palatini_critical (hM : 0 < M) :
    IsActionCritical palatiniDensity (schTetrad M) (tetradConn (schTetrad M) (Lightlike.schMetric M))
      (Lightlike.schU M) := by
  have hg := Lightlike.isCoordMetric_sch M hM
  have he := contDiffOn_schTetrad hM
  have hdet := schTetrad_det_ne hM
  have hT := isTetrad_sch hM
  exact (palatini_critical_iff_holst_critical he hdet hg hT (contDiffOn_tetradConn he hdet hg)
    (tetradConn_isLorentzConn he hdet hg hT) 1).2 (sch_holst_critical hM 1)

/-! ## Wrong-input control: the zero connection -/

/-- **A component of the Schwarzschild tetrad connection**: `(ω_θ)^2_1 = √(1 − 2M/r)` on the exterior domain
(from `Γ^θ_{θr} = 1/r`). -/
theorem tetradConn_sch_θ21 (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) :
    tetradConn (schTetrad M) (Lightlike.schMetric M) y 2 2 1 = √(1 - 2 * M / y 1) := by
  have hd := schTetrad_diag_ne hM hy
  have hr := sch_r_pos hM hy
  have hinvy := Lightlike.inv_diagonal_of_ne hd
  have hoff : (fun z => (schTetrad M z)⁻¹ 2 1) = fun _ => 0 := by
    funext z; rw [schTetrad, Matrix.inv_diagonal]; simp
  have he2 : ∀ k, schTetrad M y 2 k = if k = 2 then y 1 else 0 := fun k => by
    fin_cases k <;> simp [schTetrad]
  have hi : ∀ l, (schTetrad M y)⁻¹ l 1 = if l = 1 then √(1 - 2 * M / y 1) else 0 := fun l => by
    rw [schTetrad, hinvy]; fin_cases l <;> simp
  simp only [tetradConn, Matrix.mul_apply, Matrix.add_apply, pdMat, chrMat, Matrix.of_apply, he2, hi, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq]
  rw [hoff, Lightlike.pd_const, Lightlike.christoffel_sch M (Lightlike.schU_subset M hM hy)]
  simp only [Lightlike.schΓ]
  norm_num
  field_simp

/-- **Wrong-input control**: the Schwarzschild tetrad with the zero connection is not a critical point of the
Holst action, for any `γ`. -/
theorem not_sch_holst_critical_zero (hM : 0 < M) (γ : ℝ) :
    ¬ IsActionCritical (holstDensity γ) (schTetrad M) (fun _ _ => 0) (Lightlike.schU M) := by
  intro h
  have hg := Lightlike.isCoordMetric_sch M hM
  have hL0 : IsLorentzConn (fun _ _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) (Lightlike.schU M) := fun _ _ _ => by
    simp [IsLorentzMat]
  have hω := ((holst_critical_iff (om := fun _ _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) (contDiffOn_schTetrad hM)
    (schTetrad_det_ne hM) hg (isTetrad_sch hM) (fun _ _ _ => contDiffOn_const) hL0 γ).1 h).1
  have hy : (![0, 3 * M, π / 2, 0] : Fin 4 → ℝ) ∈ Lightlike.schU M := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [pi_pos]
  have h0 := congrFun (congrFun (hω _ hy 2) 2) 1
  rw [tetradConn_sch_θ21 hM hy] at h0
  exact absurd h0.symm (Real.sqrt_pos.mpr (sch_f_pos hM hy)).ne'

/-- **Wrong-input control**: the Schwarzschild tetrad with the zero connection is not a critical point of the
Palatini action. -/
theorem not_sch_palatini_critical_zero (hM : 0 < M) :
    ¬ IsActionCritical palatiniDensity (schTetrad M) (fun _ _ => 0) (Lightlike.schU M) := by
  have hL0 : IsLorentzConn (fun _ _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) (Lightlike.schU M) := fun _ _ _ => by
    simp [IsLorentzMat]
  rw [palatini_critical_iff_holst_critical (om := fun _ _ => (0 : Matrix (Fin 4) (Fin 4) ℝ))
    (contDiffOn_schTetrad hM) (schTetrad_det_ne hM)
    (Lightlike.isCoordMetric_sch M hM) (isTetrad_sch hM) (fun _ _ _ => contDiffOn_const) hL0 1]
  exact not_sch_holst_critical_zero hM 1

end Lightlike.Canonical
