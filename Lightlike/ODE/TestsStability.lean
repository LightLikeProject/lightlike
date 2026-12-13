import Lightlike.ODE.Instability

/-!
# Trust checks for linearized stability

* `ẋ = −x` on `ℝ` is exponentially, hence asymptotically, stable (`neg_isAsymptoticallyStable`, by
  `isExponentiallyStable_of_re_neg`), and `ẋ = x` is not Lyapunov stable (`id_not_isLyapunovStable`, by
  `not_isLyapunovStable_of_re_pos`).
* The centre `ẋ = (−y, x)` has the eigenvalues `±i`: it satisfies neither the hypothesis of the stability theorem
  (`centre_not_re_neg`) nor that of the instability theorem (`centre_not_re_pos`).
* The Jordan block `A = [[−1, 100], [0, −1]]` is not normal and its symmetric part is not negative definite
  (`jordan_symm_not_negDef`: `vᵀ A v = 98 > 0` for `v = (1, 1)`), yet `ẋ = Ax` is exponentially, hence asymptotically,
  stable (`jordan_isAsymptoticallyStable`): the stability theorem does not need a symmetric linear part.
-/

open Matrix

namespace Lightlike.ODE

variable {n : ℕ}

lemma isComplexEigenvalue_iff (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  unfold IsComplexEigenvalue
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv), hv0⟩)

lemma toMatrix'_fderiv_matCLM (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    LinearMap.toMatrix' (fderiv ℝ (matCLM A) x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = A := by
  rw [(matCLM A).fderiv]
  exact LinearMap.toMatrix'_toLin' A

lemma contDiff_matCLM (A : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (matCLM A) := (matCLM A).contDiff

/-! ### `ẋ = −x` and `ẋ = x` -/

lemma matCLM_one_by_one (c : ℝ) : (matCLM !![c] : (Fin 1 → ℝ) → Fin 1 → ℝ) = fun x => c • x := by
  funext x
  ext i
  fin_cases i
  simp [matCLM, Matrix.mulVec, dotProduct]

lemma isComplexEigenvalue_one_by_one (c : ℝ) (μ : ℂ) : IsComplexEigenvalue !![c] μ ↔ μ = c := by
  rw [isComplexEigenvalue_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have h0 := congrFun hv 0
    simp [Matrix.mulVec, dotProduct] at h0
    have hv00 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by fin_cases i; exact h)
    exact (h0.resolve_right hv00).symm
  · rintro rfl
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]

/-- **Trust check: `ẋ = −x` is asymptotically stable**, with an exponential rate, by the stability theorem. -/
theorem neg_isAsymptoticallyStable :
    IsExponentiallyStable (fun x : Fin 1 → ℝ => -x) 0 ∧ IsAsymptoticallyStable (fun x : Fin 1 → ℝ => -x) 0 := by
  have e : (fun x : Fin 1 → ℝ => -x) = matCLM !![-1] := by rw [matCLM_one_by_one]; funext x; simp
  rw [e]
  refine isExponentiallyStable_of_re_neg (contDiff_matCLM _) (map_zero _) fun μ hμ => ?_
  rw [toMatrix'_fderiv_matCLM, isComplexEigenvalue_one_by_one] at hμ
  rw [hμ]; norm_num

/-- **Trust check: `ẋ = x` is not Lyapunov stable**, by the instability theorem. -/
theorem id_not_isLyapunovStable : ¬ IsLyapunovStable (fun x : Fin 1 → ℝ => x) 0 := by
  have e : (fun x : Fin 1 → ℝ => x) = matCLM !![1] := by rw [matCLM_one_by_one]; funext x; simp
  rw [e]
  refine not_isLyapunovStable_of_re_pos (contDiff_matCLM _) (map_zero _) ⟨1, ?_, by norm_num⟩
  rw [toMatrix'_fderiv_matCLM, isComplexEigenvalue_one_by_one]
  simp

/-- **Non-vacuity of the open-set form.** The field equal to `−x` on the open unit ball and to `0` outside it is not
continuous on the unit sphere, so the whole-space theorem does not apply to it; the open-set form
`isExponentiallyStable_of_re_neg_of_contDiffOn`, with `U` the unit ball, gives exponential stability of `0`. -/
theorem cutoffNeg_isExponentiallyStable :
    IsExponentiallyStable (fun x : Fin 1 → ℝ => if ‖x‖ < 1 then -x else 0) 0 := by
  have e : Set.EqOn (fun x : Fin 1 → ℝ => if ‖x‖ < 1 then -x else 0) (matCLM !![-1]) (Metric.ball 0 1) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    simp [hx, matCLM_one_by_one]
  have hev : (fun x : Fin 1 → ℝ => if ‖x‖ < 1 then -x else 0) =ᶠ[nhds 0] matCLM !![-1] :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) e
  refine (isExponentiallyStable_of_re_neg_of_contDiffOn Metric.isOpen_ball (Metric.mem_ball_self one_pos)
    ((contDiff_matCLM _).contDiffOn.congr e) (by simp) fun μ hμ => ?_).1
  rw [hev.fderiv_eq, toMatrix'_fderiv_matCLM, isComplexEigenvalue_one_by_one] at hμ
  rw [hμ]; norm_num

/-! ### The centre -/

/-- The matrix of the centre `ẋ = (−y, x)`. -/
def centreMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma matCLM_centreMat (v : Fin 2 → ℝ) : matCLM centreMat v = ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [matCLM, centreMat, Matrix.mulVec, dotProduct]

/-- The eigenvalues of the centre are `±i`; in particular they have real part `0`, and `i` is one. -/
lemma centreMat_eigenvalues :
    (∀ μ, IsComplexEigenvalue centreMat μ → μ.re = 0) ∧ IsComplexEigenvalue centreMat Complex.I := by
  constructor
  · intro μ hμ
    obtain ⟨v, hv0, hv⟩ := (isComplexEigenvalue_iff _ _).1 hμ
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [centreMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    -- `−v₁ = μ v₀`, `v₀ = μ v₁`, so `(μ² + 1) v₁ = 0`
    have hv1 : v 1 ≠ 0 := by
      intro h
      apply hv0
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]; rw [h1, h, mul_zero]
      · exact h
    have hsq : (μ ^ 2 + 1) * v 1 = 0 := by linear_combination -h0 - μ * h1
    have hμ2 : μ ^ 2 = -1 := by
      have := (mul_eq_zero.1 hsq).resolve_right hv1
      linear_combination this
    have hre := congrArg Complex.re hμ2
    have him := congrArg Complex.im hμ2
    simp [sq, Complex.mul_re, Complex.mul_im] at hre him
    have hab : μ.re * μ.im = 0 := by linarith
    rcases mul_eq_zero.1 hab with h | h
    · exact h
    · rw [h] at hre; nlinarith [sq_nonneg μ.re]
  · rw [isComplexEigenvalue_iff]
    refine ⟨![1, -Complex.I], fun h => one_ne_zero (congrFun h 0), ?_⟩
    ext i
    fin_cases i <;> simp [centreMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Trust check: the stability theorem does not apply to the centre** (its eigenvalue `i` has real part `0`). -/
theorem centre_not_re_neg :
    ¬ ∀ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ (matCLM centreMat) 0 :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) μ → μ.re < 0 := by
  rw [toMatrix'_fderiv_matCLM]
  intro h
  have := h _ centreMat_eigenvalues.2
  simp at this

/-- **Trust check: the instability theorem does not apply to the centre** (no eigenvalue has positive real part). -/
theorem centre_not_re_pos :
    ¬ ∃ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ (matCLM centreMat) 0 :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) μ ∧ 0 < μ.re := by
  rw [toMatrix'_fderiv_matCLM]
  rintro ⟨μ, hμ, hpos⟩
  rw [centreMat_eigenvalues.1 μ hμ] at hpos
  exact lt_irrefl _ hpos

/-! ### The Jordan block -/

/-- The non-normal Jordan block `[[−1, 100], [0, −1]]`. -/
def jordanMat : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 100; 0, -1]

/-- **Trust check: the symmetric part of the Jordan block is not negative definite**: `vᵀ A v = 98` for
`v = (1, 1)`. -/
theorem jordan_symm_not_negDef : 0 < (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (jordanMat *ᵥ ![1, 1]) := by
  simp [jordanMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

lemma jordanMat_eigenvalue (μ : ℂ) (hμ : IsComplexEigenvalue jordanMat μ) : μ = -1 := by
  obtain ⟨v, hv0, hv⟩ := (isComplexEigenvalue_iff _ _).1 hμ
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [jordanMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hv1 : v 1 = 0
  · have hv00 : v 0 ≠ 0 := by
      intro h
      apply hv0
      funext i
      fin_cases i
      · exact h
      · exact hv1
    rw [hv1] at h0
    have : (μ + 1) * v 0 = 0 := by linear_combination -h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hv00)
  · have : (μ + 1) * v 1 = 0 := by linear_combination -h1
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hv1)

/-- **Trust check: `ẋ = Ax` for the Jordan block is asymptotically stable**, with an exponential rate, by the
stability theorem: its only eigenvalue is `−1`, although its symmetric part is not negative definite. -/
theorem jordan_isAsymptoticallyStable :
    IsExponentiallyStable (matCLM jordanMat) 0 ∧ IsAsymptoticallyStable (matCLM jordanMat) 0 := by
  refine isExponentiallyStable_of_re_neg (contDiff_matCLM _) (map_zero _) fun μ hμ => ?_
  rw [toMatrix'_fderiv_matCLM] at hμ
  rw [jordanMat_eigenvalue μ hμ]
  norm_num

end Lightlike.ODE
